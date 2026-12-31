module

public import MobilityMatters.Assemble.GraphAgents.TemporalBudget
public import MobilityMatters.Formalization.Claims.DynamicExploration.Temporal

@[expose] public section

/-!
# Statement preview: `dynamic-exploration/temporal`, the team bound `2η + 1` (task #63, step 2a)

NOT GENERATED (16 Nov 2026). The exact definitions `scripts/formalize.py` is to emit (step 2b,
coordinator) into `Formalization/Claims/DynamicExploration/Temporal.lean`, namespace
`Claims.dynamic_exploration`, for the two entries of task #63 (APPROVAL #63, notes of 16 Nov 2026,
D1-D7). They are written here in the namespace `Previews.dynamic_exploration` so that they do not
clash with the generated names. Each is a statement only: no proof is given (STATED ONLY).

**Model.** The rows are meant on `TemporalBudget.temporalBudgetModel`
(`Assemble/GraphAgents/TemporalBudget.lean`), the model on the writable-whiteboard engine
(`TemporalBudgetEngine.lean`; D1: on `dynAgentSystem` co-located anonymous agents move as one, so
the upper half would be false there and the lower bound would hold by that artefact).

**Quantities.** Both rows take an extra explicit argument `(Q : TemporalQuantities M)`
(`Formalization/Framework/TemporalQuantities.lean`, D4); the intended instantiation is
`TemporalBudget.temporalQuantities` (the budget `eta` of the instance), checked to typecheck at
the end of this file. A free `Q` could make E1 vacuous; the tracker rows pin it.

**The existing row** `obligation_Gotoh2021Dynamic_temporal_0` is restated by #101 (25 Nov 2026):
over the new model the every-team form was false (a team of one agent, `eta = 1`); it now takes
`(Q : TemporalQuantities M)` and is the upper half of E2 (`obligation_optimal_agents_temporal_iff_claims`).

**Pages.** [Gotoh2021Dynamic] (JCSS 122, 2021): the `paper()` page is the journal page.

| entry | source | Lean | status |
|---|---|---|---|
| temporal, lower bound 0 (agents `2η+1`) | [Gotoh2021Dynamic] Thm 3, p. 5 | `obligation_lb_Gotoh2021Dynamic_temporal_0` | STATED ONLY |
| temporal, optimality agents (`2η+1`, tight) | [Gotoh2021Dynamic] Thm 3 p. 5; Thms 5, 6 p. 7 | `obligation_optimal_agents_temporal` | STATED ONLY |
| the optimality row restates E1 and the upper half | -- | `obligation_optimal_agents_temporal_iff` | PROVED (`Iff.rfl`) |
| the upper half is the generated row (#101) | -- | `obligation_optimal_agents_temporal_iff_claims` | PROVED (`Iff.rfl`) |
| the model carries the variant's assumptions | -- | `model_temporal_assumptions` | PROVED (`rfl`) |
| the class of E1 is met, every `η ≥ 1` (D7) | -- | `TemporalBudget.questionOnT_met` | PROVED |
| `k < 2η` agents fail (Thm 6 "only if" below `2η`) | [Gotoh2021Dynamic] Thm 6, p. 7 | none | NOT STATED (D5) |
| Ssync with eventual transport; `O(log δ_v)`-bit whiteboards | [Gotoh2021Dynamic] Thm 5 p. 7; intro p. 3 | none | NOT STATED (D6) |
-/

namespace Previews

open MobilityMatters.Formalization

namespace dynamic_exploration

/-- **Survey lower bound [Gotoh2021Dynamic]** on the measure `agents`: at least 2\\eta+1.
Bottleneck: adversarial edge changes.
The precondition: $2\\eta$ agents fail even with identifiers, knowledge of $n$ and $k$, and
unbounded whiteboards.
Source: [Gotoh2021Dynamic] **Theorem 3, p. 5**: "There exist temporally connected time-varying
graphs G ∈ H(η) that cannot be explored by k = 2η agents. The result holds even if nodes and/or
agents have distinct IDs, the network is always connected, the agents know n, m and k, and the
scheduler is fully-synchronous." `H(η)` (§3.1, p. 5) is the class of temporally connected temporal
graphs with at most `η` transient edges (§2.1, p. 3); "unbounded whiteboards" is from the
introduction, p. 3.
For every `η ≥ 1`: no program explores perpetually every admitted instance with a team of exactly
`2η` agents and a budget of at most `η` transient edges (`QuestionOnT`, team from the instance).
The model's agents are anonymous, know nothing and run Fsync, special cases of the theorem's
(identifiers, knowledge of `n`, `m`, `k`), so the row is implied by Theorem 3; the instances of
the class include those with budget exactly `η`. NOT STATED: fewer than `2η` agents (Theorem 6,
p. 7, "only if"). -/
def obligation_lb_Gotoh2021Dynamic_temporal_0 (M : Model) (Q : TemporalQuantities M)
    (hassumptions : M.assumptions = Claims.dynamic_exploration.assumptions_temporal) : Prop :=
  ∀ eta : ℕ, 1 ≤ eta →
    QuestionOnT M (fun w => Q.evanescence w ≤ eta) (Bound.exact (2 * eta)) (Bound.finite)
      (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `agents` of the variant "Temporally connected graphs,
arbitrary topology" is tight. $2\\eta+1$.
Lower side: the row `obligation_lb_Gotoh2021Dynamic_temporal_0` (Theorem 3, p. 5).
Upper side: [Gotoh2021Dynamic] **Theorem 5, p. 7**: "Any G ∈ H can be explored by 2η(G) + 1
anonymous agents under the semi-synchronous scheduler" (Algorithm 1, p. 6, the rotor-router, with
no knowledge of the topology), and **Theorem 6, p. 7**: "Exploration of all temporal graphs in
H(η) by k agents is possible iff k ≥ 2η + 1". One program (it does not read `η`) explores
perpetually every admitted instance whose team is at least `2η + 1`, `η` the instance's budget:
a team `k ≥ 2η + 1 ≥ 2η(G) + 1` for every admitted temporal graph `G` (Lemma 4 and Theorem 5
hold for every larger team). The model is Fsync, a case of Ssync. NOT STATED: Ssync with
eventual transport, the `O(log δ_v)`-bit whiteboards (§2.3 p. 4; the model's whiteboards are
unbounded). -/
def obligation_optimal_agents_temporal (M : Model) (Q : TemporalQuantities M)
    (hassumptions : M.assumptions = Claims.dynamic_exploration.assumptions_temporal) : Prop :=
  (∀ eta : ℕ, 1 ≤ eta →
    QuestionOnT M (fun w => Q.evanescence w ≤ eta) (Bound.exact (2 * eta)) (Bound.finite)
      (Bound.finite) (Bound.finite)) ∧
    ClaimT M (Bound.atLeast (fun w => 2 * Q.evanescence w + 1)) (Bound.finite) (Bound.finite)
      (Bound.finite)

/-! ## Checks -/

/-- The optimality row is the lower-bound row and the upper half. -/
theorem obligation_optimal_agents_temporal_iff (M : Model) (Q : TemporalQuantities M)
    (h : M.assumptions = Claims.dynamic_exploration.assumptions_temporal) :
    obligation_optimal_agents_temporal M Q h ↔
      (obligation_lb_Gotoh2021Dynamic_temporal_0 M Q h ∧
        ClaimT M (Bound.atLeast (fun w => 2 * Q.evanescence w + 1)) (Bound.finite)
          (Bound.finite) (Bound.finite)) := Iff.rfl

/-- The upper half of the optimality row is the generated row `obligation_Gotoh2021Dynamic_temporal_0`,
restated by hub task 101. -/
theorem obligation_optimal_agents_temporal_iff_claims (M : Model) (Q : TemporalQuantities M)
    (h : M.assumptions = Claims.dynamic_exploration.assumptions_temporal) :
    obligation_optimal_agents_temporal M Q h ↔
      (obligation_lb_Gotoh2021Dynamic_temporal_0 M Q h ∧
        Claims.dynamic_exploration.obligation_Gotoh2021Dynamic_temporal_0 M Q h) := Iff.rfl

open MobilityMatters.Assemble.GraphAgents.TemporalBudget in
/-- **The model carries the assumptions of the variant** (by `rfl`; the dynamics `temporal` is
the family's default and is not written down). -/
theorem model_temporal_assumptions :
    temporalBudgetModel.assumptions = Claims.dynamic_exploration.assumptions_temporal := rfl

/-! ## The intended instantiation typechecks (D4) -/

section Intended

open MobilityMatters.Assemble.GraphAgents.TemporalBudget

example : Prop :=
  obligation_lb_Gotoh2021Dynamic_temporal_0 temporalBudgetModel temporalQuantities
    model_temporal_assumptions

example : Prop :=
  obligation_optimal_agents_temporal temporalBudgetModel temporalQuantities
    model_temporal_assumptions

/-- The row restated by hub task 101, over the new model, with the genuine budget. -/
example : Prop :=
  Claims.dynamic_exploration.obligation_Gotoh2021Dynamic_temporal_0 temporalBudgetModel
    temporalQuantities model_temporal_assumptions

end Intended

end dynamic_exploration

end Previews
