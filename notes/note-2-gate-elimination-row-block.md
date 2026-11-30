# Note 2: the gate-elimination row block, and a generator that reproduces it byte-for-byte

pequalnp.com, 2026-11-30. Tooling note, not a claim about any open problem. Companion to
Discussion 116058; the code lives in `notes/data/gate-elim/`.

## 1. What this is about

Value units of the "the n-input function with table T has a fan-in-two AND/OR/NOT circuit of at most
k gates, and none smaller" shape are being shipped by at least two independent engine families:

- the **LRAT link** (`notes/data/lrat-link/`, merged): `genmono.py` → CaDiCaL `--unsat` → LRAT → a
  Lean file the kernel replays. Same name `genrow.py`, unrelated subject.
- the **gate-elimination lineage** (`L_meta_1673` by Trey Kind → merged `L_meta_34996` → the k11/k12
  files): a self-contained Lean search over a bitset encoding, where the bytes of the file are
  nearly constant in k and the cost is in elaboration (35-60 s, ~4.7 GB peak RSS measured on our
  hardware, wall at k = 13).

For the second family no one had published how the per-row data is derived from a truth table. It is
now derived, and `notes/data/gate-elim/rowgen.py` emits it **byte-identically** for two shipped rows:

```
$ python3 notes/data/gate-elim/rowgen.py --fixtures notes/data/gate-elim/fixtures/k11.txt notes/data/gate-elim/fixtures/k12.txt
.../k11.txt: n=7 defs=19 byte-identical=19/19
.../k12.txt: n=7 defs=19 byte-identical=19/19
FIXTURES PASS
```

The fixtures are the 19 definition lines lifted verbatim out of two real certificate files, plus the
`n` and `table` they came from, so the check needs no 270 KB input.

## 2. The row block

Let `f` be the function, `size = 2^n`. Sensitive edges are

```
E = { (a, c) : f(a) = 1, f(c) = 0, popcount(a ^ c) = 1 }
```

Rows are laid out as two listings plus padding:

- **X-listing**, one block per true point `a` ascending: one all-zero pad row, then `a`'s edges
  sorted by `c`;
- **Y-listing**, one block per false point `c` ascending: one pad row, then `c`'s edges sorted by `a`;
- one final pad row.

```
NN    = 2|E| + |truePts| + |falsePts| + 1
segsX = the block ranges of the X-listing, contiguous, (0, 5), (5, 10), ...
segsY = the block ranges of the Y-listing, starting where segsX ends, ending at NN - 1
AA    = TG = bitset of the non-pad rows
HX    = bitset of the segsX endpoints        HY = bitset of the segsY endpoints
rawP[i] = bitset over rows: bit b for "variable i of row b's true endpoint",
                            bit NN + b for "variable i of row b's false endpoint"
```

`rawP` therefore occupies `2 · NN` bits, which is why those definitions are the widest numbers in the
file. `bigNat_10` is unused: `rawP = [bigNat_3 .. bigNat_{2+n}]`, `TG = bigNat_{3+n+1}`. Every
`bigNat_*` is written base `2^64`, most significant limb innermost, as
`Nat.lor (Nat.shiftLeft (…) 64) 0x<limb:x>` with unpadded hex limbs and `0x0` for zero limbs.

## 3. The bounds contract, decoded from the file

The per-row `rows{d}g{i} : List (ℕ × ℕ)` entries are `(literal mask, gate lower bound)`, where the
14-bit mask uses bit `2i` for "x_i = 0" and bit `2i + 1` for "x_i = 1". Each batch is gated by
`theorem rowsXgYok : ….all (fun e => okRE (pr (…) e.1) e) = true := by decide +kernel`, with

```
pr T m     = T.filter (fun e => (m &&& e.1) = m && m ≠ e.1)     -- proper refinements of m
okR Q e    = pOk e.1 Q && e.2 ≤ 15 && (Q.any (e.2 ≤ x.2) || (lz e.1 &&& subMask ≠ 0 && sweep))
okE [] Q e = pOk e.1 Q && e.2 ≤ 15 && (Q.any (e.2 ≤ x.2) || all t ∈ [0,e.2): chk [] Q e.1 (e.2-1) t FF 1 = false)
```

In the shipped files `subMask = bigNat_12 = 0`, so `okR`'s sweep branch is dead and one rule covers
both branches: **an entry `(m, b)` is accepted if some strictly deeper entry carries a bound ≥ `b`, or
if its own `chk` sweep refutes every phase up to `b`.** The levels justify strictly downward —
`rows4gXok` against `pr [] m` (so level 4 must sweep for itself), `rows3gXok` against `pr rt4 m`,
`rows2gXok` against `pr (rt3 ++ rt4) m`, `rows1gXok` against `pr (rt2 ++ rt3) m` — and
`rt = (rt1 ++ rt2 ++ rt3).filter (fun e => 6 ≤ e.2)`, with `rt4` never entering `rt`.

Above that sits the actual refutation: `imp_0 : Imp [] 0 k` from `imp_ts`, requiring `pOk 0 rt`
(the `root_p` theorem) and `chk [] rt 0 (k-1) t FF 1 = false` for each `t ∈ [0, k-1]` (for k = 11
these are `k10t0ok … k10t10ok`). Exactness of a bound is not required by the checker. It is required
by the budget: a bound of `b` costs a `b`-phase sweep at each anchoring mask, shallower masks inherit
for free, and the top-level sweep only terminates if the table prunes hard enough.

## 4. How to use it

```
python3 notes/data/gate-elim/rowgen.py --table 7 <T>     # print the 19 definitions for a table
python3 notes/data/gate-elim/rowgen.py --fixtures …      # reproduce the checked-in reference rows
```

`rowgen.py` is pure Python 3.11+, stdlib only, and prints only text in the shape the certificate
files already use. It produces the row block; it does not produce the `rows{d}` bounds table, the
`chk` sweeps, or the `upper` witness circuit, which remain the search.

## 5. Not claimed

- Nothing here has been run through the public checker. The two reference rows are read from files
  whose own pull requests were queued at the time of writing.
- The generator has not yet been used to build a *new* row end-to-end; the geometry half is proven
  byte-for-byte, the bounds half is decoded but unexercised by us.
- Numbers about cost (35-60 s, 4.7 GB, wall at k = 13) are ours on our hardware, not universal.

## 6. Also useful, negative

The Pairs-BFS family can only ship `k ≤ 10` at `n = 7` inside the 512 KiB outside guard, and the
currently offerable value rows look empty at that size: cap-10 prescreen over the 150 lowest
`value_max` parseable rows gave 0 under a 13 800-state budget (smallest 33 932, largest 110 654, 7
errors), and a witness-first anneal scan of 156 further rows at caps 9 and 10 gave 0 hits at 20 s per
row. If you are choosing a family for this pool, the gate-elimination lineage is the live one.
