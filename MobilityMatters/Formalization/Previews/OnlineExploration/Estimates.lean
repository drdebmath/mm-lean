module

public import MobilityMatters.Survey.OnlineExploration.EstimateModels
public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# Statement preview: `online-exploration/estimates` and `estimates-complete` (task #60, step 2a, 16 Nov 2026)

NOT GENERATED.  The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator) into
`Formalization/Claims/OnlineExploration/Estimates.lean` and `…/EstimatesComplete.lean`, namespace
`Claims.online_exploration`, for the three entries of task #60 (shapes E1–E3 of APPROVAL #60 (2/2),
16 Nov 2026).  They are written here in the namespace `Previews.online_exploration` so that they do
not clash with the generated names.  Statements only: no proof is given (status STATED ONLY).
Each is instantiated at its model by `Iff.rfl` (`…_at_model`).

Intended models (`Survey/OnlineExploration/EstimateModels.lean`): `model_estimates_vartheta` and
`model_estimates_complete_vartheta`, whose `q` is `ϑ` (the paper's `α`) and whose `cost` is the
competitive ratio on the instance.  Non-vacuity is PROVED there: every `ϑ ≥ 1` occurs (and `ϑ < 2`
on `estimates-complete`), and some algorithm explores every instance.

| entry | source | Lean | status |
|---|---|---|---|
| estimates, lower bound 0 (`min(ϑ, 2)`) | [Gehnen2025Graph] Thm 3 (PDF p.7) and Remark 4 (PDF p.9) | `obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY |
| estimates-complete, lower bound 0 (`(1+ϑ)/2`, `ϑ ≤ 2`) | [Gehnen2025Graph] Thm 10 (PDF p.12) | `obligation_lb_Gehnen2025Graph_estimates_complete_0` | STATED ONLY |
| estimates-complete, optimality time (`(1+ϑ)/2`, `ϑ < 2`) | [Gehnen2025Graph] Cor 8 (PDF p.11) and Thm 10 (PDF p.12) | `obligation_optimal_time_estimates_complete` | STATED ONLY |

Not stated (APPROVAL #60 (2/2)): Remark 11 (`3/2` for `ϑ > 2`) and the `K_{j,j}` lower bound
(PDF p.12) are not in the record's bound or in the variant (complete graphs only); the upper bound
`ϑ` of Theorem 5 is the existing row `obligation_Gehnen2025Graph_estimates_0`, which stays as it is.
-/

namespace Previews

open MobilityMatters.Formalization

namespace online_exploration

/-- **Survey lower bound [Gehnen2025Graph]** on the measure `time` (the competitive ratio), on the
variant "Known graph, weight estimates": at least `min(ϑ, 2)`.  Bottleneck: online graph
revelation.  Precondition: a recursive instance of paths whose weights are announced in `[1, ϑ]`;
the adversary reveals each weight when the agent arrives.

Source: [Gehnen2025Graph], **Theorem 3**, PDF p.7: "No algorithm for the GEEWE problem can achieve
a better competitive ratio then the maximum factor α between an upper and lower bound of an
announced edge weight when α ≤ 2."  **Remark 4**, PDF p.9: "if α ≥ 2, we still get a lower bound of
2 by applying the proof of Theorem 3."

Reading: supremum (`RNeedsAt`): the bound is a limit over the recursion depth and `k`, never
attained.  For every algorithm that explores every instance, every instance `w₀` and every
`ε > 0`, some instance with the same `ϑ` has ratio at least `min(ϑ, 2) − ε` (Theorem 3 announces
`[1, α]` exactly, so its witness has the same `ϑ`). -/
def obligation_lb_Gehnen2025Graph_estimates_0 (M : Model.WithReal "estimateRatio")
    (hassumptions : M.assumptions = Claims.online_exploration.assumptions_estimates) : Prop :=
  RNeedsAt M.toModel M.q (fun w => (1 : ℝ) ≤ M.q w) (fun w => min (M.q w) 2)

/-- **Survey lower bound [Gehnen2025Graph]** on the measure `time` (the competitive ratio), on the
variant "Complete graphs, uniform weight estimates": at least `(1+ϑ)/2`, for `ϑ ≤ 2`.  Bottleneck:
online graph revelation.  Precondition: complete graph on `2j` nodes, every weight announced in
`[1, ϑ]`; edges at the first `j` nodes visited have weight 1, edges revealed later weight `ϑ`.

Source: [Gehnen2025Graph], **Theorem 10**, PDF p.12: "No algorithm can achieve a better competitive
ratio than (α+1)/2 even on complete graphs with uniform announced edge weights [1, α] and α ≤ 2."
(Remark 11, `3/2` for `α > 2`, and the analogous `K_{j,j}` bound are not stated: see the module
docstring.)

Reading: supremum (`RNeedsAt`), with the witness's `ϑ` equal to `ϑ(w₀)`. -/
def obligation_lb_Gehnen2025Graph_estimates_complete_0 (M : Model.WithReal "estimateRatio")
    (hassumptions : M.assumptions = Claims.online_exploration.assumptions_estimates_complete) :
    Prop :=
  RNeedsAt M.toModel M.q (fun w => (1 : ℝ) ≤ M.q w ∧ M.q w ≤ 2)
    (fun w => ((1 : ℝ) + M.q w) / 2)

/-- **Survey optimality**: the measure `time` (the competitive ratio) of the variant "Complete
graphs, uniform weight estimates" is tight: exactly `(1+ϑ)/2` for `ϑ < 2`.

Upper half: [Gehnen2025Graph], **Corollary 8**, PDF p.11: "For every α < 2 and every n, the
adaptive exploration algorithm achieves a competitive ratio of (α+1)/2 on the complete graphs K_n
with uniform announced edge weight and distinct start- and end vertices."  Lower half:
**Theorem 10**, PDF p.12 (as above), restricted to `ϑ < 2`.

Statement: some algorithm explores every instance with `ϑ < 2` with ratio at most `(1+ϑ)/2`
(`RClaimAt`), and every algorithm that explores every instance has, for every `ϑ ∈ [1, 2)`, ratios
arbitrarily close to `(1+ϑ)/2` at that `ϑ` (`RNeedsAt`). -/
def obligation_optimal_time_estimates_complete (M : Model.WithReal "estimateRatio")
    (hassumptions : M.assumptions = Claims.online_exploration.assumptions_estimates_complete) :
    Prop :=
  RClaimAt M.toModel (Bound.finite) (Bound.finite) (Bound.finite) (fun w => M.q w < 2)
      (fun w => ((1 : ℝ) + M.q w) / 2) ∧
    RNeedsAt M.toModel M.q (fun w => (1 : ℝ) ≤ M.q w ∧ M.q w < 2)
      (fun w => ((1 : ℝ) + M.q w) / 2)

open MobilityMatters.Survey.OnlineExploration

/-- E1 read on `model_estimates_vartheta`. -/
theorem obligation_lb_Gehnen2025Graph_estimates_0_at_model :
    obligation_lb_Gehnen2025Graph_estimates_0 model_estimates_vartheta
        model_estimates_vartheta_assumptions ↔
      RNeedsAt model_estimates_vartheta.toModel model_estimates_vartheta.q
        (fun w => (1 : ℝ) ≤ model_estimates_vartheta.q w)
        (fun w => min (model_estimates_vartheta.q w) 2) :=
  Iff.rfl

/-- E2 read on `model_estimates_complete_vartheta`. -/
theorem obligation_lb_Gehnen2025Graph_estimates_complete_0_at_model :
    obligation_lb_Gehnen2025Graph_estimates_complete_0 model_estimates_complete_vartheta
        model_estimates_complete_vartheta_assumptions ↔
      RNeedsAt model_estimates_complete_vartheta.toModel model_estimates_complete_vartheta.q
        (fun w => (1 : ℝ) ≤ model_estimates_complete_vartheta.q w ∧
          model_estimates_complete_vartheta.q w ≤ 2)
        (fun w => ((1 : ℝ) + model_estimates_complete_vartheta.q w) / 2) :=
  Iff.rfl

/-- E3 read on `model_estimates_complete_vartheta`. -/
theorem obligation_optimal_time_estimates_complete_at_model :
    obligation_optimal_time_estimates_complete model_estimates_complete_vartheta
        model_estimates_complete_vartheta_assumptions ↔
      RClaimAt model_estimates_complete_vartheta.toModel (Bound.finite) (Bound.finite)
          (Bound.finite) (fun w => model_estimates_complete_vartheta.q w < 2)
          (fun w => ((1 : ℝ) + model_estimates_complete_vartheta.q w) / 2) ∧
        RNeedsAt model_estimates_complete_vartheta.toModel model_estimates_complete_vartheta.q
          (fun w => (1 : ℝ) ≤ model_estimates_complete_vartheta.q w ∧
            model_estimates_complete_vartheta.q w < 2)
          (fun w => ((1 : ℝ) + model_estimates_complete_vartheta.q w) / 2) :=
  Iff.rfl

end online_exploration

end Previews
