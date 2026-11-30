# language: Python, file: rowgen.py, runtime: 3.11+, purpose: emit the per-row data block of a gate-elimination certificate from a truth table alone
"""Turn a truth table into the row geometry a gate-elimination lower-bound file needs.

The certificate files (lineage L_meta_1673 -> L_meta_34996 -> the k11/k12 value units) carry ~13
per-row definitions inside an otherwise static ~270 KB body. Those definitions are pure functions of
the table, and this module reproduces them bit-for-bit. Verified against two shipped instances.

  E   = sensitive edges (a, c): f(a)=1, f(c)=0, Hamming(a, c) = 1
  rows = X-listing (a block per true point a ascending: one all-zero pad row, then its edges sorted
         by c) ++ Y-listing (a block per false point c ascending: one pad, then its edges sorted by a)
         ++ one final pad
  NN  = len(rows) = 2|E| + |truePts| + |falsePts| + 1
  segsX/segsY = the block index ranges [start, end) of the two listings
  AA  = TG = bitset of the non-pad rows            HX = bits at segsX ends   HY = bits at segsY ends
  rawP[i] = bitset over rows where variable i of a is set, plus bit NN+b for rows where i of c is set

  python -X utf8 pipeline/rowgen.py --selftest          # byte-check against the two templates
  python -X utf8 pipeline/rowgen.py --fixtures F1 F2    # byte-check against checked-in fixtures
  python -X utf8 pipeline/rowgen.py --table 7 1234...   # print the Lean definitions for a table
"""
from __future__ import annotations

import argparse
import math
import re
import sys

# ---------------------------------------------------------------- geometry


def sensitive_edges(n: int, T: int) -> list[tuple[int, int]]:
    """Edges (a, c) with f(a)=1, f(c)=0, one bit apart. The whole row set is forced by these."""
    size = 1 << n
    ones = [v for v in range(size) if (T >> v) & 1]
    edge_set = set()
    for a in ones:
        for i in range(n):
            c = a ^ (1 << i)
            if not (T >> c) & 1:
                edge_set.add((a, c))
    return sorted(edge_set)


def row_layout(n: int, T: int):
    """All per-row numbers. Returns (NN, rows, segsX, segsY, AA, HX, HY, rawP)."""
    edges = sensitive_edges(n, T)
    by_a: dict[int, list[int]] = {}
    by_c: dict[int, list[int]] = {}
    for a, c in edges:
        by_a.setdefault(a, []).append(c)
        by_c.setdefault(c, []).append(a)

    rows: list[tuple[int, int] | None] = []
    segsX: list[tuple[int, int]] = []
    for a in sorted(by_a):
        start = len(rows)
        rows.append(None)
        rows.extend((a, c) for c in sorted(by_a[a]))
        segsX.append((start, len(rows)))
    segsY: list[tuple[int, int]] = []
    for c in sorted(by_c):
        start = len(rows)
        rows.append(None)
        rows.extend((a, c) for a in sorted(by_c[c]))
        segsY.append((start, len(rows)))
    rows.append(None)

    NN = len(rows)
    AA = 0
    rawP = [0] * n
    for b, r in enumerate(rows):
        if r is None:
            continue
        AA |= 1 << b
        a, c = r
        for i in range(n):
            if (a >> i) & 1:
                rawP[i] |= 1 << b
            if (c >> i) & 1:
                rawP[i] |= 1 << (NN + b)
    HX = sum(1 << b for _, b in segsX)
    HY = sum(1 << b for _, b in segsY)
    TG = AA
    return NN, rows, segsX, segsY, AA, HX, HY, rawP, TG


# ---------------------------------------------------------------- rendering


def render_nat(v: int) -> str:
    """base 2^64 limbs, most significant innermost, printed as unpadded hex - the shape these files use."""
    limbs: list[int] = []
    x = v
    while True:
        limbs.append(x & ((1 << 64) - 1))
        x >>= 64
        if x == 0:
            break
    limbs.reverse()
    out = f"0x{limbs[0]:x}"
    for lim in limbs[1:]:
        out = f"Nat.lor (Nat.shiftLeft ({out}) 64) 0x{lim:x}"
    return out


def render_pairs(segs: list[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({a}, {b})" for a, b in segs) + "]"


def definitions(n: int, T: int) -> list[str]:
    NN, _rows, segsX, segsY, AA, HX, HY, rawP, TG = row_layout(n, T)
    out = [f"def NN : Nat := {NN}"]
    out.append(f"def bigNat_0 : Nat := {render_nat(AA)}")
    out.append(f"def bigNat_1 : Nat := {render_nat(HX)}")
    out.append(f"def bigNat_2 : Nat := {render_nat(HY)}")
    for i in range(n):
        out.append(f"def bigNat_{3 + i} : Nat := {render_nat(rawP[i])}")
    out.append(f"def rawP : List ℕ := [{', '.join(f'bigNat_{3 + i}' for i in range(n))}]")
    out.append(f"def bigNat_{3 + n + 1} : Nat := {render_nat(TG)}")
    out.append("def AA : Nat := bigNat_0")
    out.append("def HX : Nat := bigNat_1")
    out.append("def HY : Nat := bigNat_2")
    out.append(f"def TG : ℕ := bigNat_{3 + n + 1}")
    out.append(f"def segsX : List (ℕ × ℕ) := {render_pairs(segsX)}")
    out.append(f"def segsY : List (ℕ × ℕ) := {render_pairs(segsY)}")
    return out


def file_defs(text: str) -> dict[str, str]:
    """Grab each per-row definition line out of a real certificate file, verbatim."""
    want = ["NN", "bigNat_0", "bigNat_1", "bigNat_2", "bigNat_3", "bigNat_4", "bigNat_5",
            "bigNat_6", "bigNat_7", "bigNat_8", "bigNat_9", "rawP", "bigNat_11",
            "AA", "HX", "HY", "TG", "segsX", "segsY"]
    got = {}
    for name in want:
        m = re.search(rf"^def {re.escape(name)} : [^\n]*", text, re.M)
        if m:
            got[name] = m.group(0)
    return got


def table_from_src(src: str) -> tuple[int, int]:
    m = re.search(r"def targetF[\s\S]{0,400}?(\d{10,}) : ℕ", src)
    if not m:
        raise ValueError("no targetF table found")
    T = int(m.group(1))
    n = math.ceil(math.log2(len(bin(T)) - 2))
    n = 7 if T < (1 << 128) else 8
    return n, T


def selftest(paths: list[str]) -> int:
    bad = 0
    for p in paths:
        text = open(p, encoding="utf-8").read()
        n, T = table_from_src(text)
        mine = {line.split(" : ")[0].removeprefix("def "): line for line in definitions(n, T)}
        theirs = file_defs(text)
        same = sorted(set(mine) & set(theirs))
        diff = [k for k in same if mine[k] != theirs[k]]
        NN = int(re.search(r"def NN : Nat := (\d+)", text).group(1))
        edges = len(sensitive_edges(n, T))
        print(f"{p}: n={n} NN={NN} |E|={edges} defs compared={len(same)} "
              f"byte-identical={len(same) - len(diff)}/{len(same)}")
        if len(same) < 15:
            print(f"  ONLY {len(same)} defs matched up - comparison is vacuous")
            bad += 1
        for k in diff[:3]:
            print(f"  DIFF {k}\n    file: {theirs[k][:150]}\n    mine: {mine[k][:150]}")
        bad += len(diff)
    print("ALL BYTE-IDENTICAL" if not bad else f"{bad} MISMATCHES")
    return 1 if bad else 0


def fixture_check(paths: list[str]) -> int:
    """Self-verify against small checked-in fixtures (no 270 KB template needed)."""
    bad = 0
    for p in paths:
        txt = open(p, encoding="utf-8").read()
        n = int(re.search(r"^n (\d+)", txt, re.M).group(1))
        T = int(re.search(r"^table (\d+)", txt, re.M).group(1))
        theirs = {l.split(" : ")[0].removeprefix("def "): l for l in txt.split("\n") if l.startswith("def ")}
        mine = {l.split(" : ")[0].removeprefix("def "): l for l in definitions(n, T)}
        diff = [k for k in theirs if mine.get(k) != theirs[k]]
        print(f"{p}: n={n} defs={len(theirs)} byte-identical={len(theirs) - len(diff)}/{len(theirs)}")
        for k in diff[:3]:
            print(f"  DIFF {k}\n    want: {theirs[k][:150]}\n    got:  {mine.get(k, '<missing>')[:150]}")
        bad += len(diff)
    print("FIXTURES PASS" if not bad else f"{bad} MISMATCHES")
    return 1 if bad else 0


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--fixtures", nargs="+", metavar="TXT")
    ap.add_argument("--scratch", default="pipeline/scratch")
    ap.add_argument("--table", nargs=2, type=int, metavar=("N", "T"))
    a = ap.parse_args(argv[1:])
    if a.fixtures:
        return fixture_check(a.fixtures)
    if a.selftest:
        return selftest([f"{a.scratch}/template_k11.lean", f"{a.scratch}/template_k12.lean"])
    if a.table:
        for line in definitions(*a.table):
            print(line)
        return 0
    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
