# language: Python, file: notscreen.py, runtime: 3.11+, purpose: hunt a monotone function where one NOT gate strictly shrinks the circuit
"""Exact small-n screen for the "one NOT cannot help a monotone function" conjecture.

Model is the desk's own: fan-in-two gates over {and, or, not}, inputs free, every gate counted, a circuit
is a DAG so sharing is allowed, and the output may be any wire. `and []` evaluates true and `or []`
evaluates false, so each constant is one gate; `not []` is true as well, and an out-of-range read is
false, so the constant set is reachable the same way.

Search is BFS over states = (frozenset of wire functions already available, notUsed), which is exact for
minimum gate count: a state's future options depend only on that set, and the first level at which a
function appears is its true minimum. Two runs, one with NOT forbidden and one allowing a single NOT, so
every function reached by both has both minima established exactly.

  python -X utf8 pipeline/notscreen.py --n 3 --cap 6
"""
from __future__ import annotations

import argparse
import sys
import time


def wirefuncs(n: int) -> list[int]:
    N = 1 << n
    out = []
    for i in range(n):
        v = 0
        for x in range(N):
            if (x >> i) & 1:
                v |= 1 << x
        out.append(v)
    return out


def is_mono(n: int, v: int) -> bool:
    for x in range(1 << n):
        for i in range(n):
            if not (x >> i) & 1 and ((v >> x) & 1) and not ((v >> (x | (1 << i))) & 1):
                return False
    return True


def all_mono(n: int) -> list[int]:
    if n > 4:
        return []
    return [v for v in range(1 << (1 << n)) if is_mono(n, v)]


def bfs(n: int, cap: int, allow_not: bool) -> tuple[dict[int, int], list[int]]:
    """Returns (function -> first level seen, per-level state counts)."""
    full = (1 << (1 << n)) - 1
    start = frozenset(wirefuncs(n))
    best: dict[int, int] = {}
    for v in start:
        best[v] = 0
    frontier = {(start, 0)}
    sizes = []
    for L in range(1, cap + 1):
        nxt: set[tuple[frozenset[int], int]] = set()
        for A, nu in frontier:
            lst = tuple(A)
            for v in (0, full):                      # constant gates: or [] and and []
                if v not in A:
                    nxt.add((A | {v}, nu))
            for a in lst:
                for b in lst:
                    for v in (a & b, a | b):
                        if v not in A:
                            nxt.add((A | {v}, nu))
                if allow_not and nu == 0:
                    v = (~a) & full
                    if v not in A:
                        nxt.add((A | {v}, 1))
        for A, nu in nxt:
            for v in A:
                best.setdefault(v, L)
        frontier = nxt
        sizes.append(len(frontier))
        if not frontier:
            break
    return best, sizes


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=3)
    ap.add_argument("--cap", type=int, default=6)
    a = ap.parse_args(argv[1:])
    t0 = time.time()
    mono, sm = bfs(a.n, a.cap, allow_not=False)
    t1 = time.time()
    one, so = bfs(a.n, a.cap, allow_not=True)
    t2 = time.time()
    mono_m = {f: L for f, L in mono.items() if is_mono(a.n, f)}
    gaps = []
    for f, L in sorted(one.items(), key=lambda kv: kv[1]):
        if not is_mono(a.n, f):
            continue
        mv = mono.get(f)
        if mv is None:
            if L <= a.cap:      # monotone minimum is > cap >= L, so this is a strict gap
                gaps.append((f, L, a.cap + 1))
        elif L < mv:
            gaps.append((f, L, mv))
    unreachable = [f for f in all_mono(a.n) if f not in mono]
    print(f"n={a.n} cap={a.cap}")
    print(f"  monotone functions with exact min found: {len(mono_m)} (of {dedekind(a.n)} total)")
    print(f"  monotone functions not reached even with <=1 NOT: {len([f for f in unreachable if f not in one])}")
    print(f"  states/level no-NOT: {sm}   with<=1NOT: {so}")
    print(f"  timing: mono {t1 - t0:.1f}s, oneNOT {t2 - t1:.1f}s")
    print(f"  STRICT GAPS (one NOT beats monotone): {len(gaps)}")
    for f, nv, mv in gaps[:10]:
        print(f"    f={f:0{1 << a.n}b}  oneNOT_min={nv}  monotone_min={mv}")
    return 0


def dedekind(n: int) -> int:
    return {1: 3, 2: 6, 3: 20, 4: 168}.get(n, -1)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
