module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.LinearSearch.Proofs
public import MobilityMatters.Formalization.Claims.LinearSearch.TwoSpeeds

@[expose] public section

/-!
# Two speeds: the mimicry strategy, ratio `9` for `v ≥ 1/3` (not a survey row)

The mimicry strategy of `Proofs.lean`: robot `0` walks the doubling path at speed `1`, and robot
`1` walks the same path at its own speed `v`. Both reach a target at distance `|x|` within time
`9|x|/v`. The assembled model scores this as the ratio `9`: the deadline is `T · |x| / min(1, v)`
(`taskDeadline`) and the measured cost is the claimed ratio `T = 9`. Every well-formed instance
has `0 < v ≤ 1`, so the subdomain `v ≥ 1/3` is included.

Until hub task 279 this was the proof of the row [Chrobak2015GroupSearch] Theorem 4, read as the
ratio `9`. Chrobak's bound is the absolute time `9d` (the slow robot moves at speed `1/3` and is
fetched by the fast one), which is the ratio `9v` in this model (the ratio is the time over
`d/v`, [Bampas2019Speeds] p. 5); the row is restated to `9v` and proved by `A*` in
`TwoSpeedsBampas.lean`. This file keeps the mimicry proof of the former statement as
`mimicry_ratio_nine_two_speeds`.

| source | Lean name | status |
|---|---|---|
| former row (ratio `9`, i.e. time `9d/v`) | `mimicry_ratio_nine_two_speeds` | PROVED (not a survey row) |
| [Chrobak2015GroupSearch] Theorem 4 (ratio `9v`) | `TwoSpeedsBampas.obligation_Chrobak2015GroupSearch_two_speeds_0` | see that file |
-/

namespace MobilityMatters.Survey.LinearSearch.TwoSpeeds

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Survey.LinearSearch.Models
open MobilityMatters.Survey.LinearSearch.Proofs

/-- The unit-speed instance the assembler builds for two robots on the line has
slow speed `1`, which lies in the survey's domain `v ≥ 1/3`. -/
theorem twoSpeeds_witness_speed :
    (1 : ℝ) / 3 ≤
      (instanceOf .line .one 2).speeds 1 := by
  have : (instanceOf .line .one 2).speeds 1 = 1 := rfl
  rw [this]
  norm_num

/-- **The mimicry strategy: ratio `9` for `v ≥ 1/3`** (the former generated row of
[Chrobak2015GroupSearch] Theorem 4, inlined). On every admitted instance with slow speed at least
`1/3`, both robots reach the target and the claimed ratio is `9`.

Since hub task 279 (coordinator rulings of 23 and 25 Nov 2026) this is **not the survey row**:
Theorem 4 bounds the raw time by `9d`, which in this model's normalisation (time over `d/v`) is
the ratio `9v`, while the ratio `9` allows the time `9d/v` (up to `27d` at `v = 1/3`). The row
`Claims.linear_search.obligation_Chrobak2015GroupSearch_two_speeds_0` is restated to `9v` and
proved by `A*` (`TwoSpeedsBampas.obligation_Chrobak2015GroupSearch_two_speeds_0`); this theorem
keeps the former statement (named after the #278 precedent `visit_ratio_nine_line_byzantine`). -/
theorem mimicry_ratio_nine_two_speeds :
    RClaimAt Models.model_two_speeds (Bound.finite) (Bound.finite) (Bound.finite)
      (fun w => (Models.model_two_speeds.realParam (.speedOf 1) w) ≥ ((1 : ℝ) / (3 : ℝ)))
      (fun _ => (9 : ℝ)) := by
  refine ⟨mimicryAlgorithm, trivial, trivial, trivial, ?_, ?_⟩
  · have hw : WellFormed parts_two_speeds (instanceOf .line .one 2) :=
      wellFormed_instanceOf _ .line .one 2 rfl (by norm_num) (exitsOne_ok_instanceOf _ _ _)
        (line_ok_instanceOf _ _)
        (show (∀ _ : ℕ, (0 : ℝ) < 1) ∧ ((1 : ℝ) = 1 ∧ (1 : ℝ) ≤ 1 ∧ ∀ i : ℕ, 2 ≤ i → (1 : ℝ) = 1) from
          ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
        (fun h => nomatch h)
    refine ⟨⟨instanceOf .line .one 2, hw⟩, rfl, ?_⟩
    show (1 : ℝ) / 3 ≤
      Models.model_two_speeds.realParam (.speedOf 1) ⟨instanceOf .line .one 2, hw⟩
    have hparam :
        Models.model_two_speeds.realParam (.speedOf 1) ⟨instanceOf .line .one 2, hw⟩ =
          (instanceOf .line .one 2).speeds 1 := rfl
    rw [hparam]
    exact twoSpeeds_witness_speed
  · intro w _ _
    refine ⟨mimicrySearchStrategy_solves w, ?_⟩
    show Models.model_two_speeds.cost mimicryAlgorithm w ≤ 9
    have hcost : Models.model_two_speeds.cost mimicryAlgorithm w = 9 := by
      show mimicrySearchStrategy.dist.expect (fun _ => mimicrySearchStrategy.T) = 9
      rw [SearchDistribution.expect_const]
      rfl
    linarith

#print axioms mimicry_ratio_nine_two_speeds

end MobilityMatters.Survey.LinearSearch.TwoSpeeds
