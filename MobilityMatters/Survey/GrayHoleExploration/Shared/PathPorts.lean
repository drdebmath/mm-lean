module

public import MobilityMatters.Assemble.GrayHole

@[expose] public section

/-!
# Numbers, places and the small path of the home-start rows (hub task #6503)

The rows `Rows/GraphHomeUpper` and `Rows/TreeUpper` of `gray-hole-exploration` repeated these
declarations.  Here they are stated once; none of them depends on the protocol of a row.

| Source | Lean name | Status |
|---|---|---|
| a number in binary with an end mark, written before another number | `put`, `put_zero`, `put_pos`, `two_le_put` | DEFINED, PROVED |
| the place after `j` steps along a path and back | `Y`, `Y_near`, `Y_ne` | DEFINED, PROVED |
| the pattern of four agents, after `Translate_Pattern` of [Bhattacharya2025Perpetual] (Sect. 3.2) | `off`, `off_le` | DEFINED, PROVED |
| the path with three nodes, the home and the hole at its ends | `pathInst` | DEFINED |

No survey row is stated here.

[Bhattacharya2025Perpetual]: Bhattacharya et al., Perpetual exploration in anonymous synchronous networks
with a Byzantine black hole.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Shared.PathPorts

open MobilityMatters.Assemble.GrayHole

/-! ## Numbers -/

/-- Write `x` in binary, with an end mark, before `r`. -/
def put (x r : ℕ) : ℕ := if h : x = 0 then 4 * r + 2 else 4 * put (x / 2) r + x % 2
termination_by x
decreasing_by omega

/-- The zero case of `put`: writing `0` before `r` gives the end-marked code `4 * r + 2`. -/
theorem put_zero (r : ℕ) : put 0 r = 4 * r + 2 := by rw [put]; simp

/-- For `x ≠ 0`, writing `x` before `r` recurses on `x / 2` and appends the last binary digit `x % 2`. -/
theorem put_pos {x : ℕ} (h : x ≠ 0) (r : ℕ) : put x r = 4 * put (x / 2) r + x % 2 := by
  rw [put]; simp [h]

/-- Every code produced by `put` is at least `2`, whether `x` is zero or not. -/
theorem two_le_put (x r : ℕ) : 2 ≤ put x r := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : x = 0
    · subst h; rw [put_zero]; omega
    · rw [put_pos h]; have := ih (x / 2) (by omega); omega

/-! ## Places on a path -/

/-- The place on a path of length `M` after `j` steps along it and back. -/
def Y (M j : ℕ) : ℕ := if j ≤ M then j else 2 * M - j

/-- Step counts that differ by at most one give places that differ by at most one. -/
theorem Y_near {M a b : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) : Y M a ≤ Y M b + 1 := by
  unfold Y; split_ifs <;> omega

/-- Until the walk along the path and back ends, each step changes the place. -/
theorem Y_ne {M j : ℕ} (h : j + 1 ≤ 2 * M) : Y M j ≠ Y M (j + 1) := by
  unfold Y; split_ifs <;> omega

/-- The place of agent `i` in the pattern in round `t` of five. -/
def off (i t : ℕ) : ℕ :=
  if i = 0 then (if t = 4 then 1 else 0)
  else if i = 1 then (if t = 2 ∨ t = 4 then 1 else 0)
  else if i = 2 then 1
  else (if t = 1 ∨ t = 3 ∨ t = 4 then 2 else 1)

/-- Every place in the pattern is at most `2`. -/
theorem off_le (i t : ℕ) : off i t ≤ 2 := by unfold off; split_ifs <;> omega

/-! ## The instance -/

/-- The path with three nodes, the home at one end and the hole at the other, with `k` agents. -/
def pathInst (k : ℕ) : GHInst where
  n := 3
  D := 2
  G := path3
  noLoops := path3_noLoops
  connected := path3_connected
  h := 0
  g := 2
  hole_ne_home := by decide
  k := k
  f := 0
  start _ := 0
  start_safe _ := by decide

end MobilityMatters.Survey.GrayHoleExploration.Shared.PathPorts
