module

public import MobilityMatters.Formalization.Bound.DynamicExploration.V1Interval

@[expose] public section

/-!
# A rooted instance for the 1-interval exploration lower bound

| Source | Lean name | Status |
|---|---|---|
| Dobrev2020Exploration, §2 p. 148 and Thm 2 p. 150, rooted class | `obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model_inhabited_proof` | PROVED |
| Thm 2, p. 150, team restriction | `rooted_k4_within_team_bound` | PROVED (class witness) |
| Thm 2, p. 150, R10 lower bound | `obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model` | PROVED in `Rows/V1IntervalLowerSource.lean` |

Both theorems are class witnesses only. On the complete four-node footprint,
one agent at node zero satisfies the row's bound of six edges minus four nodes.
-/

namespace Claims.dynamic_exploration

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.DynamicExploration.Models

/-- Port `q` advances by `q + 1` modulo four. -/
def rootedK4 : GraphAgentInstance where
  n := 4
  D := 3
  G := {
    degree := fun _ => 3
    degree_le := fun _ => le_rfl
    nbr := fun v q => ⟨(v.val + q.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    nbr_inj := by decide
    rev := fun _ q => ⟨2 - q.val, by omega⟩
    rev_valid := by decide
    rev_spec := by decide }
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

private theorem rootedK4_ok : parts_v_1_interval.instanceOk axes_v_1_interval rootedK4 := by
  have connected : rootedK4.H.Connected :=
    (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin 4)).Connected)
  exact ⟨rootedK4.hteam, trivial, fun _ => (by decide : 0 < 1),
    ⟨rootedK4.hteam, le_rfl, fun _ => rfl⟩, trivial, connected, fun _ => connected,
    fun _ _ _ h => h.symm, rootedK4.hteam, (inferInstance : Countable (Fin 4)),
    rfl, LabelSpaceOk.of_zero _ _ rfl⟩

/-- The same rooted world satisfies R10's instance-dependent team inequality. -/
theorem rooted_k4_within_team_bound :
    ∃ alg : model_v_1_interval.Algo, ∃ w : model_v_1_interval.World,
      model_v_1_interval.admits alg w ∧ Assumptions.Model.Initial.Rooted.meaning.ok w.start ∧
      w.H = ⊤ ∧ model_v_1_interval.size w = 4 ∧ model_v_1_interval.edges w = 6 ∧
      model_v_1_interval.team w = 1 ∧
      model_v_1_interval.team w ≤ model_v_1_interval.edges w - model_v_1_interval.size w := by
  let alg : model_v_1_interval.Algo := ⟨idleDynUniform, fun _ _ _ _ _ => rfl⟩
  have edges : model_v_1_interval.edges rootedK4 = 6 := by
    change (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  refine ⟨alg, rootedK4, (composeUDynGoalC_admits _ _ _ _ _ _ _).2 rootedK4_ok,
    fun _ _ => rfl, rfl, rfl, edges, rfl, ?_⟩
  rw [edges]
  exact (by decide : 1 ≤ 6 - 4)

/-- The non-vacuity obligation generated for Dobrev's rooted lower-bound row. -/
theorem obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model_inhabited_proof :
    Claims.dynamic_exploration.obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model_inhabited := by
  obtain ⟨alg, w, ha, hr, _⟩ := rooted_k4_within_team_bound
  exact ⟨alg, w, ha, hr⟩

#print axioms rooted_k4_within_team_bound
#print axioms obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model_inhabited_proof

end Claims.dynamic_exploration
