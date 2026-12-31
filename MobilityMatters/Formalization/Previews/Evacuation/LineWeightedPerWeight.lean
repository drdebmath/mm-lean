module

public import MobilityMatters.Formalization.Framework.RealPerValue
public import MobilityMatters.Formalization.Claims.Evacuation.LineWeightedWireless
public import MobilityMatters.Survey.Evacuation.Models.LineWeightedWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LineWeightedWireless
public import MobilityMatters.Survey.EvacuationRows.LineRows

@[expose] public section

/-!
# Statement preview: the per-weight lower bound of [Georgiou2023WeightedLine] Theorem 3.6 on `line-weighted-wireless` (task #93, step 2a, 25 Nov 2026)

NOT GENERATED. The exact definition `scripts/formalize.py` is to emit (step 2b, coordinator) into
the claims file `Formalization/Claims/Evacuation/LineWeightedWireless.lean`, namespace
`Claims.evacuation`, **beside** the existing row
`obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0`, which stays identical (it is a
valid, weaker reading: one algorithm for every weight, a supremum over the weight; it is PROVED in
`Survey/EvacuationRows/WeightedLower.lean`). It is written here in the namespace
`Previews.evacuation.lineWeightedPerWeight` so that it clashes neither with the generated name nor with the other previews. It is a statement only:
no proof of the row is given (status STATED ONLY).

The shape is `RNeedsOn` of `Formalization/Framework/RealPerValue.lean` (task #61). No model,
`Assemble/` or `Survey/` file changes. The `*_at_model` definition pins the row at the variant's
model, and the `*_at_model_iff` lemma unfolds it by `Iff.rfl`. The slice lemmas below show that the
hypothesis of `RNeedsOn` is not vacuous on any slice `w = W` with `W ≥ 1`.

| entry | source | Lean | status |
|---|---|---|---|
| line-weighted-wireless, lower bound 0, per weight | [Georgiou2023WeightedLine] Theorem 3.6, p.7 (with Theorem 3.1, p.5) | `obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight` | STATED ONLY |
| (slice non-vacuity) | the model; [Georgiou2023WeightedLine] Theorem 3.2 via `LineRows.weighted_wireless_per_weight` | `tuned_solves_slice`, `doubling_solves_slice`, `slice_nonvacuous` | PROVED |
-/

namespace Previews

open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation.Models

namespace evacuation.lineWeightedPerWeight

/-! ### `line_weighted_wireless` -/

/-- **Survey lower bound [Georgiou2023WeightedLine]** on the measure `time`, on the variant "Line,
weighted evacuation of two wireless robots", **one weight at a time**: at least
$1 + \sqrt{2w/(1+w)}$ (precondition: identities and $w$ known; Theorem 3.6).

Source: [Georgiou2023WeightedLine] (TCS 939 (2023)), Section 3, p.7: "Theorem 3.6. Every
algorithm for $GS_w^{wireless}$ has competitive ratio at least $\sqrt{2w/(1+w)} + 1$." With
Theorem 3.1, p.5 ("The optimal competitive ratio for $GS_w^{wireless}$ is $\sqrt{2w/(1+w)} + 1$")
and the matching algorithm of Theorem 3.2. The weight $w \ge 1$ of the heavy robot is a parameter
of the problem $GS_w$: one problem, and one bound, for each $w$; the robots know $w$ and their
identities (robot `0` light, robot `1` heavy); the exit is at distance at least `1` from the
origin (p.5).

Reading. `w` is the weight of the heavy robot, `M.realParam .weight w`. Since it is known, the
bound is stated for the algorithms that solve the slice `w = W` (`RNeedsOn`, a supremum), for each
`W ≥ 1`. On the line the model's measure is the strategy's constant `alg.T` (the competitive
ratio: `weightedTime ≤ alg.T · dist`), so for each `W` the row says `alg.T ≥ 1 + √(2W/(1+W))`
for every algorithm that evacuates every instance of weight `W`. Under the existing `RNeedsAt` row
one algorithm has to solve every weight, which bounds only the supremum over the weight. -/
def obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_weighted_wireless) : Prop :=
  ∀ W : ℝ, 1 ≤ W →
    RNeedsOn M (fun w => M.realParam .weight w = W)
      (fun _ => 1 + Real.sqrt (2 * W / (1 + W)))

/-- The row at the variant's model. -/
def obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight_at_model : Prop :=
  obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight
    model_line_weighted_wireless model_line_weighted_wireless_assumptions

theorem obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight_at_model_iff :
    obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight_at_model ↔
      ∀ W : ℝ, 1 ≤ W →
        RNeedsOn model_line_weighted_wireless
          (fun w => model_line_weighted_wireless.realParam .weight w = W)
          (fun _ => 1 + Real.sqrt (2 * W / (1 + W))) :=
  Iff.rfl

/-! ### The slices `w = W` are not vacuous -/

open MobilityMatters.Survey.EvacuationRows.LineRows

/-- **The algorithm of [Georgiou2023WeightedLine] Theorem 3.2 tuned to `W` solves the slice
`w = W`, and the slice has an instance it admits** (`LineRows.weighted_wireless_per_weight`). -/
theorem tuned_solves_slice {W : ℝ} (hW : 1 ≤ W) :
    ∃ alg : model_line_weighted_wireless.Algo,
      (∀ w, model_line_weighted_wireless.admits alg w →
        model_line_weighted_wireless.realParam .weight w = W →
          model_line_weighted_wireless.Solves alg w) ∧
      ∃ w, model_line_weighted_wireless.admits alg w ∧
        model_line_weighted_wireless.realParam .weight w = W := by
  obtain ⟨A, -, -, ⟨w, hw, hwW⟩, hsol⟩ := weighted_wireless_per_weight W hW
  exact ⟨A, fun v hv hvW => hsol v hv hvW, w, hw, hwW⟩

/-- **The stopped doubling plan solves every instance of every slice** (indeed every instance). -/
theorem doubling_solves_slice (W : ℝ) (w : model_line_weighted_wireless.World)
    (_ : model_line_weighted_wireless.admits stoppedDoublingWireless w)
    (_ : model_line_weighted_wireless.realParam .weight w = W) :
    model_line_weighted_wireless.Solves stoppedDoublingWireless w :=
  stoppedDoublingWireless_solves w

/-- **The hypothesis of `RNeedsOn` is met on every slice `w = W`, `W ≥ 1`**: some algorithm solves
every admitted instance of the slice, and the slice has an instance that algorithm admits. So the
per-weight row is not vacuous for any `W ≥ 1`. -/
theorem slice_nonvacuous {W : ℝ} (hW : 1 ≤ W) :
    ∃ alg : model_line_weighted_wireless.Algo,
      (∀ w, model_line_weighted_wireless.admits alg w →
        model_line_weighted_wireless.realParam .weight w = W →
          model_line_weighted_wireless.Solves alg w) ∧
      ∃ w, model_line_weighted_wireless.admits alg w ∧
        model_line_weighted_wireless.realParam .weight w = W :=
  tuned_solves_slice hW

end evacuation.lineWeightedPerWeight

end Previews
