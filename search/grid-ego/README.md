# [Nagahama2022Grid] Algorithm 1 on the egocentric grid engine (12 Nov 2026)

`nagahama1.py`: the rules R1–R10 of Algorithm 1 (FSYNC, φ = 2, ℓ = 2, k = 2, common chirality),
read off the pictures of the IJNC version (p. 82; guards: grey = no robot, white = empty node,
black = outside), with the paper's semantics (a rule is enabled when its guard matches one of the
four rotations of the view; the scheduler picks among enabled combinations; FSYNC), from the
paper's start `{(v0,0, {G}), (v0,1, {W})}`.  Every branch of the scheduler's choices is followed.

* **In the paper's range** (`2 ≤ m ≤ 16`, `3 ≤ n ≤ 16`): **no failure** — every node visited,
  a terminal configuration reached; the scheduler never has a choice (one enabled combination
  per robot); terminal after about `mn − 9` rounds (16 × 16: 247).
* **Outside it** (the generated model admits every grid, `a, b ≥ 1`; `smallgrids.py`): with a
  designated start chosen per grid (the program's `initPos` receives the sides) the same rules
  work on `1 × n`, `m × 1`, `m × 2` (`m ≥ 3`); on `2 × 2` **no start works** (every placement and
  colouring of two robots tried).  `ext.py` adds two rules for the 2 × 2 grid only (R11, R12:
  their guards' walls occur only there; both robots step "down" from the start, which leaves a
  configuration of the other rotation class, where no rule is enabled) and checks **every grid
  1 ≤ a, b ≤ 16: no failure**.

Starts (`ext.start`): 1 × 1: both robots on the node; `b ≥ 3`, or `b = 2` and `a ≤ 2`: `G (0,0)`,
`W (0,1)` (the paper's); `b = 2`, `a ≥ 3`: `G (0,1)`, `W (1,1)`; `b = 1`: `G (0,0)`, `W (1,0)`.
