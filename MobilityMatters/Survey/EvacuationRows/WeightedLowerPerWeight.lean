module

public import MobilityMatters.Survey.EvacuationRows.WeightedLower
public import MobilityMatters.Formalization.Bound.Evacuation.LineWeightedWireless

@[expose] public section

/-!
# Weighted evacuation of two wireless robots on the line: the lower bound, one weight at a time

[Georgiou2023WeightedLine] Theorem 3.6, p.7 ("Every algorithm for `GS_w^wireless` has competitive
ratio at least `√(2w/(1+w)) + 1`"), with Theorem 3.1, p.5.  The weight `w ≥ 1` is a parameter of
the problem and is known to the robots, so the bound is one statement for each weight.

Exact quantifiers of the bound statement (`RNeedsOn` on the slice): **for every real `W ≥ 1`**,
for every algorithm `alg` of the generated model `model_line_weighted_wireless` that solves every
instance it admits **of weight `W`** (nothing is asked at the other weights), for every admitted
instance `w₀` of weight `W` and every `ε > 0`, there is an admitted instance `w` of weight `W`
with `1 + √(2W/(1+W)) - ε ≤ cost alg w`.  The cost of the model is the strategy's constant
`alg.T` (the competitive ratio), so the witness is `w₀` itself and the statement is
`alg.T ≥ 1 + √(2W/(1+W))`.

Proof: `WeightedLower.lower` reads of the algorithm only the facts `Hyp A W` on the instances
`inst W x` (`|x| ≥ 1`) of weight `W`; `WeightedLower.hyp_of` gives them from admissibility and the
slice solver, since `inst W x` has weight `W` by definition.  This is stronger than the `RNeedsAt`
row `lb_Georgiou2023WeightedLine_line_weighted_wireless_0` of `WeightedLower.lean`, whose
hypothesis asks one algorithm to solve every weight.

The slice hypothesis is not vacuous: `Previews.evacuation.lineWeightedPerWeight.slice_nonvacuous`
(`Formalization/Previews/Evacuation/LineWeightedPerWeight.lean`; the algorithm of Theorem 3.2
tuned to `W`).

| entry | source | Lean | status |
|---|---|---|---|
| line-weighted-wireless, lower bound 0, per weight (tracker row 97b) | [Georgiou2023WeightedLine] Theorem 3.6, p.7 (Theorem 3.1, p.5) | `lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight` : `Claims.evacuation.obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight_at_model` | PROVED |
| the facts of the lower bound from a slice solver | the model | `wireless_hyp_slice` | PROVED |
-/

namespace MobilityMatters.Survey.EvacuationRows.WeightedLowerPerWeight

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationRows.WeightedLower

/-- The facts of the lower bound at the weight `W`, for an algorithm of the weighted wireless line
model that solves the admitted instances **of weight `W`** only. -/
theorem wireless_hyp_slice (A : Models.model_line_weighted_wireless.Algo) {W : ℝ} (hW : 1 ≤ W)
    (hsol : ∀ w, Models.model_line_weighted_wireless.admits A w →
      Models.model_line_weighted_wireless.realParam .weight w = W →
        Models.model_line_weighted_wireless.Solves A w) : Hyp A.1 W := by
  have hk : A.1.k = 2 := A.2.1
  refine hyp_of (P := Models.parts_line_weighted_wireless) rfl rfl rfl rfl rfl trivial
    (fun w h => (Family.Evacuation.Goal.Weighted.weightOk_iff w).2 h) rfl A.2 hW ?_
  intro x hx
  exact hsol ⟨inst W x, inst_wf (P := Models.parts_line_weighted_wireless) rfl rfl rfl trivial
    (fun w h => (Family.Evacuation.Goal.Weighted.weightOk_iff w).2 h) hW hx⟩ hk.symm rfl

/-- **`obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight`**
([Georgiou2023WeightedLine] Theorem 3.6, p.7), at the generated model: for every weight `W ≥ 1`,
every algorithm that solves the admitted instances of weight `W` has cost at least
`1 + √(2W/(1+W))` (attained on the instance itself). -/
theorem lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight :
    Claims.evacuation.obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight_at_model := by
  intro W hW A hsol w₀ hadm hw₀ ε hε
  refine ⟨w₀, hadm, hw₀, ?_⟩
  have hT := lower (wireless_hyp_slice A hW hsol) hW
  change _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  change 1 + Real.sqrt (2 * W / (1 + W)) - ε ≤ A.1.T
  linarith

end MobilityMatters.Survey.EvacuationRows.WeightedLowerPerWeight
