module

public import MobilityMatters.Formalization.Framework.RealPerValue
public import MobilityMatters.Formalization.Claims.Evacuation.LineWeightedF2f
public import MobilityMatters.Survey.Evacuation.Models.LineWeightedF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.LineWeightedF2f
public import MobilityMatters.Survey.EvacuationRows.LineRows

@[expose] public section

/-!
# Statement preview: the per-weight lower bound of [Georgiou2023WeightedLine] Theorem 3.6 on `line-weighted-f2f` (task #387, step 2a, 4 Dec 2026)

NOT GENERATED. The exact definition `scripts/formalize.py` is to emit (step 2b, coordinator) into
the claims file `Formalization/Claims/Evacuation/LineWeightedF2f.lean`, namespace
`Claims.evacuation`, **beside** the existing row
`obligation_lb_Georgiou2023WeightedLine_line_weighted_f2f_0`, which stays identical (a valid,
weaker reading: one algorithm for every weight, a supremum over the weight). Contract: notes of
task #387 (3 Dec 2026), approved by the coordinator on 4 Dec 2026. Written here in the namespace
`Previews.evacuation.lineWeightedF2fPerWeight` so that it clashes neither with the generated name
nor with the other previews (in particular #93's `lineWeightedPerWeight`). A statement only: no
proof of the row is given (status STATED ONLY).

The shape is `RNeedsOn` of `Formalization/Framework/RealPerValue.lean` (task #61), as in the
accepted preview of task #93 (`Previews/Evacuation/LineWeightedPerWeight.lean`). No model,
`Assemble/` or `Survey/` file changes. The `*_at_model` definition pins the row at the variant's
model, and the `*_at_model_iff` lemma unfolds it by `Iff.rfl`. The slice lemmas below show that
the hypothesis of `RNeedsOn` is not vacuous on any slice `w = W` with `W ≥ 1`.

| entry | source | Lean | status |
|---|---|---|---|
| line-weighted-f2f, lower bound 0, per weight | [Georgiou2023WeightedLine] Theorem 3.6, p.7 (wireless bound, transferred to face-to-face) | `obligation_lb_Georgiou2023WeightedLine_line_weighted_f2f_0_per_weight` | STATED ONLY |
| (slice non-vacuity) | the model; the stopped doubling plan of `LineRows` | `weightWorld_admits`, `doubling_solves_slice`, `slice_nonvacuous` | PROVED |
-/

namespace Previews

-- The rows keep the generator's binder `hassumptions`, which a row does not use.
set_option linter.unusedVariables false

open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation.Models

namespace evacuation.lineWeightedF2fPerWeight

/-! ### `line_weighted_f2f` -/

/-- **Survey lower bound [Georgiou2023WeightedLine]** on the measure `time`, on the variant "Line,
weighted evacuation of two face-to-face robots", **one weight at a time**: at least
$1 + \sqrt{2w/(1+w)}$ (precondition: identities and $w$ known; Theorem 3.6, a wireless bound).

Source: [Georgiou2023WeightedLine] (TCS 939 (2023)), Section 3, p.7: "Theorem 3.6. Every
algorithm for $GS_w^{wireless}$ has competitive ratio at least $\sqrt{2w/(1+w)} + 1$." The weight
$w \ge 1$ of the heavy robot is a parameter of the problem $GS_w$, known to the robots, which also
know their identities (pp.3-5). The bound transfers to face-to-face: a face-to-face algorithm runs
unchanged with wireless communication, exchanging messages only at meetings.

Reading. `w` is the weight of the heavy robot, `M.realParam .weight w`. Since it is known, the
bound is stated for the algorithms that solve the slice `w = W` (`RNeedsOn`, a supremum), for each
`W ≥ 1`. On the line the model's measure is the strategy's constant `alg.T` (the competitive
ratio), so for each `W` the row says `alg.T ≥ 1 + √(2W/(1+W))` for every algorithm that evacuates
every instance of weight `W`. Under the existing `RNeedsAt` row one algorithm has to solve every
weight, which bounds only the supremum over the weight. -/
def obligation_lb_Georgiou2023WeightedLine_line_weighted_f2f_0_per_weight (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_line_weighted_f2f) : Prop :=
  ∀ W : ℝ, 1 ≤ W →
    RNeedsOn M (fun w => M.realParam .weight w = W)
      (fun _ => 1 + Real.sqrt (2 * W / (1 + W)))

/-- The row at the variant's model. -/
def obligation_lb_Georgiou2023WeightedLine_line_weighted_f2f_0_per_weight_at_model : Prop :=
  obligation_lb_Georgiou2023WeightedLine_line_weighted_f2f_0_per_weight
    model_line_weighted_f2f model_line_weighted_f2f_assumptions

theorem obligation_lb_Georgiou2023WeightedLine_line_weighted_f2f_0_per_weight_at_model_iff :
    obligation_lb_Georgiou2023WeightedLine_line_weighted_f2f_0_per_weight_at_model ↔
      ∀ W : ℝ, 1 ≤ W →
        RNeedsOn model_line_weighted_f2f
          (fun w => model_line_weighted_f2f.realParam .weight w = W)
          (fun _ => 1 + Real.sqrt (2 * W / (1 + W))) :=
  Iff.rfl

/-! ### The slices `w = W` are not vacuous -/

open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Survey.EvacuationRows.LinePlan
open MobilityMatters.Survey.EvacuationRows.LineRows

/-- **Every slice `w = W`, `W ≥ 1`, has a two-robot instance** (the canonical line instance with
weight `W`), admitted by the stopped doubling plan. -/
theorem weightWorld_admits {W : ℝ} (hW : 1 ≤ W) :
    ∃ w, model_line_weighted_f2f.admits stoppedDoublingF2F w ∧
      model_line_weighted_f2f.realParam .weight w = W := by
  have h := wellFormed_instanceOf parts_line_weighted_f2f .line .one 2
    (show (2 : ℕ) = 2 from rfl) (by norm_num) (exitsOne_ok_instanceOf _ _ _)
    (line_ok_instanceOf _ _) trivial (fun _ => le_rfl)
  exact ⟨⟨{ instanceOf .line .one 2 with weight := W },
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      fun _ => hW⟩⟩, rfl, rfl⟩

/-- **The stopped doubling plan solves every instance of every slice** (indeed every instance). -/
theorem doubling_solves_slice (W : ℝ) (w : model_line_weighted_f2f.World)
    (_ : model_line_weighted_f2f.admits stoppedDoublingF2F w)
    (_ : model_line_weighted_f2f.realParam .weight w = W) :
    model_line_weighted_f2f.Solves stoppedDoublingF2F w :=
  stoppedDoublingF2F_solves w

/-- **The hypothesis of `RNeedsOn` is met on every slice `w = W`, `W ≥ 1`**: some algorithm solves
every admitted instance of the slice, and the slice has an instance that algorithm admits. So the
per-weight row is not vacuous for any `W ≥ 1`. -/
theorem slice_nonvacuous {W : ℝ} (hW : 1 ≤ W) :
    ∃ alg : model_line_weighted_f2f.Algo,
      (∀ w, model_line_weighted_f2f.admits alg w →
        model_line_weighted_f2f.realParam .weight w = W →
          model_line_weighted_f2f.Solves alg w) ∧
      ∃ w, model_line_weighted_f2f.admits alg w ∧
        model_line_weighted_f2f.realParam .weight w = W :=
  ⟨stoppedDoublingF2F, fun w hw hwW => doubling_solves_slice W w hw hwW, weightWorld_admits hW⟩

end evacuation.lineWeightedF2fPerWeight

end Previews
