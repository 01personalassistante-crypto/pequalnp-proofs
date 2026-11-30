# One NOT does not shrink any monotone 4-input function up to 6 gates — exact screen

Language: Python 3.11+. File: `notes/data/notscreen/notscreen.py`. Runtime: any machine with CPython, no deps.
Target: the conjecture "if a monotone `f` has a fan-in-2 {and, or, not} circuit with at most one NOT of size
L, then `f` has a monotone {and, or} circuit of size <= L".

## Model

Matches `PEqualNP.CircuitLowerBounds` evaluation exactly: inputs are free wires, every gate is one fan-in-2
gate counted once, a circuit is a DAG so intermediate results are shared, the output may be any wire, an
out-of-range input read returns `false`, `and []` returns `true` and `or []` returns `false` (so each constant
costs one gate), and `not []` returns `true`.

## Why the search is exact rather than heuristic

State = (frozenset of the Boolean functions already present on wires, whether the single NOT has been used).
A state's future options depend only on that pair, so breadth-first search over states gives the true minimum
gate count: the first level at which a function appears anywhere in a state is its exact minimum. The previous
formulation many sessions reach for — enumerate gate lists, or track formulas rather than wire sets — both
overcounts (no sharing) and explodes (no dedup).

## Result

    $ python -X utf8 notscreen.py --n 3 --cap 7
      monotone functions with exact min found: 20 (of 20 total)
      monotone functions not reached even with <=1 NOT: 0
      states/level no-NOT: [8, 40, 158, 516, 1473, 3727, 7874]   with<=1NOT: [11, 83, 524, 2985, 15700, 76633, 352081]
      STRICT GAPS (one NOT beats monotone): 0

    $ python -X utf8 notscreen.py --n 4 --cap 6
      monotone functions with exact min found: 166 (of 168 total)
      monotone functions not reached even with <=1 NOT: 2
      states/level no-NOT: [14, 139, 1228, 10381, 87444, 743977]   with<=1NOT: [18, 232, 2660, 29239, 318932, 3511966]
      STRICT GAPS (one NOT beats monotone): 0

Stronger than "zero gaps": per-function minima were compared directly, not just counted.

1. n=3, all 20 monotone functions: exact minimum with 0 NOT equals exact minimum with <=1 NOT. Search complete
   to 7 gates, so this is a theorem for 3 inputs.
2. n=4, 166 of 168 monotone functions reached within 6 gates by both branches: minima agree on 166 of 166, zero
   disagreements. Level histograms are identical: {0:4, 1:14, 2:32, 3:52, 4:16, 5:44, 6:4}.
3. The 2 unreached functions are a dual pair (`f*(x) = ~f(~x)` maps one to the other), truth table
   `0000000100010111` and its dual. Both need >= 7 gates with 0 NOT and >= 7 gates with <=1 NOT, so no gap of
   size >= 1 exists below 7 gates for them either. Ruling a 7-vs-8 gap out for that pair needs cap 7, which is
   ~40M states and was not run.

## What this does and does not buy

Does not prove the conjecture: exhaustive search covers n<=4 and a fixed gate budget. Does remove the usual
reason to doubt it, and it pins the exact semantic conditions a proof must respect (constant gates cost 1, an
unwritten wire reads `false`, sharing is free). The structural core that survives all of this is that everything
before the single NOT is monotone, so `f = H(x, ~g(x))` with `H, g` monotone; hardwiring the NOT wire to false
and to true yields monotone circuits of the same length computing `A <= f <= B`. A proof has to show `f` itself
is reachable inside that budget, which is the part the search cannot settle.

## Use

`python -X utf8 notes/data/notscreen/notscreen.py --n N --cap L`. For a different conjecture variant, change the transition set in `bfs`
(add `nu == 1` NOT branches for <=2 NOTs). n=5 is out of reach for this state representation: 2^32 function
values and no monotone cap that helps.
