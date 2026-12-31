# Gathering on rings under round robin: checks (12 Nov 2026)

Small exhaustive checks for the class of [Navarra2025Oblivious] Theorem V.1
(`verify/survey/gathering-oblivious-graphs.md`, §The start classes).  One core, seconds each.

* `gring.py n k [d]`: GATHERRING (Tables I–III of the paper, as read in the tracker) from every
  start of the class (up to symmetry), under every round-robin order, the adversary choosing
  every ambiguous direction; reports the starts that are not gathered and the worst number of
  rounds.  `d`: dispersed starts (DISTINCT GATHERING).  Checked: `n = 3..8`, `k ≤ 4` (and
  `k ≤ 6` for `n ≤ 5`); dispersed `n = 4..9`, `k ≤ 5`.  No failure on the amended class.
* `anyrule.py n "[start]"`: is there **any** rule (a function of the occupancy view in the
  robot's frame) gathering the start under every order and every orientation?  Lazy
  backtracking over the rule's values.  Agrees with the paper on `(0,0,1)` / 5 (unsolvable),
  `(0,1,2)` / 6 (unsolvable), `(0,1,2,3)` / 4 (unsolvable), `(0,2,4)` / 6 (solvable),
  `(0,1,3,3)` / 5 (solvable), `(0,0,0,1,3)` / 5 (unsolvable); finds `(0,0,1,3)` / 5
  **unsolvable** although Theorem III.3 is stated for `k ≥ 5` only.
* `trace.py`: the cycle of GATHERRING from `(0,0,1,3)` on the 5-ring, order `0, 2, 1, 3`.
* `wit.py`: the witness of `RingRRDistinct.ring_rr_distinct_met` (`(0,2,4)` on the 6-ring).
