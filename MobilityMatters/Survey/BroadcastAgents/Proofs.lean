module

public import MobilityMatters.Survey.BroadcastAgents.TeamShapes
public import MobilityMatters.Survey.BroadcastAgents.DiameterLower
public import MobilityMatters.Survey.BroadcastAgents.HypercubeLower
public import MobilityMatters.Survey.BroadcastAgents.WorstCase
public import MobilityMatters.Survey.BroadcastAgents.BipartiteLower
public import MobilityMatters.Survey.BroadcastAgents.GridLower
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicRing

@[expose] public section

/-! Discharge the booked survey rows over the generated input-team models. -/
namespace MobilityMatters.Survey.BroadcastAgents.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents
open MobilityMatters.Survey.BroadcastAgents.Models
open MobilityMatters.Survey.BroadcastAgents.Core
open MobilityMatters.Survey.BroadcastAgents.TeamShapes

/-- **[Das2026Broadcast], Observation 3.1**: two agents broadcast on every static connected graph
in time `O(D)` (6 Nov 2026: the generated row carries the time again, `D` being
`Model.diameter`). -/
theorem obligation_Das2026Broadcast_static_0 :
    Claims.broadcast_agents.obligation_Das2026Broadcast_static_0 model_static
      model_static_assumptions := static_two_time

/-- **The upper half of `obligation_optimal_time_static`** (6 Nov 2026): two agents, time `O(D)`
-- row 1.  The lower half is `obligation_lb_Moses2026Broadcasting_static_0` below. -/
theorem obligation_optimal_time_static_upper :
    ClaimT model_static (Bound.exact 2) (Bound.finite) (Bound.finite)
      (Bound.bigO (fun w => model_static.diameter w)) := static_two_time

/-- **[Moses2026Broadcasting], Lemma 22 / Theorem 23**, as generated (6 Nov 2026): every program
takes at least `⌈D/2⌉` rounds (or has no uniform time bound) on an admitted instance of every
large diameter, the path of `N + 2` nodes with the two agents on a diametral pair
(`DiameterLower.lb_static`).  Not vacuous: `walkProgram` (every agent walks towards the source
agent, [Das2026Broadcast] Observation 3.1) solves every admitted instance of every team
(`DiameterLower.lb_static_nonvacuous`). -/
theorem obligation_lb_Moses2026Broadcasting_static_0 :
    Claims.broadcast_agents.obligation_lb_Moses2026Broadcasting_static_0 model_static
      model_static_assumptions := DiameterLower.lb_static

/-- **`Θ(D)` for the static variant** (6 Nov 2026): the upper half (row 1) and the lower half
(row 21). -/
theorem obligation_optimal_time_static :
    Claims.broadcast_agents.obligation_optimal_time_static model_static
      model_static_assumptions :=
  ⟨static_two_time, DiameterLower.lb_static⟩

theorem obligation_optimal_agents_static :
    Claims.broadcast_agents.obligation_optimal_agents_static model_static
      model_static_assumptions := ⟨static_two, below_two axes_static⟩

theorem obligation_Das2026Broadcast_dynamic_ring_0 :
    Claims.broadcast_agents.obligation_Das2026Broadcast_dynamic_ring_0 model_dynamic_ring
      model_dynamic_ring_assumptions := ring_three

/-- The generated row, with its class of rings of at least five nodes (11 Nov 2026). -/
theorem obligation_lb_Das2026Broadcast_dynamic_ring_0 :
    Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_ring_0
      model_dynamic_ring model_dynamic_ring_assumptions := ring_below_three_ge_five

theorem obligation_lb_Das2026Broadcast_dynamic_ring_0_n_ge_5 :
    ∀ u w, model_dynamic_ring.admits u w → 5 ≤ w.n → w.team < 3 →
      ¬ model_dynamic_ring.Solves u w := ring_lower_n_ge_five

theorem obligation_optimal_agents_dynamic_ring :
    Claims.broadcast_agents.obligation_optimal_agents_dynamic_ring model_dynamic_ring
      model_dynamic_ring_assumptions := ⟨ring_three, ring_below_three⟩

theorem obligation_lb_Das2026Broadcast_dynamic_complete_0 :
    Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_complete_0
      model_dynamic_complete model_dynamic_complete_assumptions := complete_lower

/-- A smaller ring team is admitted and solves on the three-ring. -/
theorem dynamic_ring_two_met :
    ∃ u w, model_dynamic_ring.admits u w ∧ model_dynamic_ring.Solves u w ∧
      w.team = 2 := by
  refine ⟨uniformOf meetAlg, k3Instance, ?_, ?_, rfl⟩
  · apply (assembleT_admits _ _ _ _).2
    exact ⟨SimpleGraph.connected_top (V := Fin 3), K3_isRing, le_rfl, k3Instance_injective⟩
  · change BSolves axes_dynamic_ring ((uniformOf meetAlg).runAlgorithm 2) k3Instance
    rw [show 2 = meetAlg.agents from rfl, uniformOf_run]
    exact meet_solves_three axes_dynamic_ring k3Instance rfl
      ⟨rfl, SimpleGraph.connected_top (V := Fin 3), K3_isRing, le_rfl, k3Instance_injective⟩

/-- An admitted complete instance is solved at the threshold. -/
theorem dynamic_complete_met :
    ∃ u w, model_dynamic_complete.admits u w ∧ model_dynamic_complete.Solves u w ∧
      w.n = 3 ∧ w.team = 2 := by
  refine ⟨uniformOf meetAlg, k3Instance, ?_, ?_, rfl, rfl⟩
  · apply (assembleT_admits _ _ _ _).2
    exact ⟨SimpleGraph.connected_top (V := Fin 3), rfl, le_rfl, k3Instance_injective⟩
  · change BSolves axes_dynamic_complete ((uniformOf meetAlg).runAlgorithm 2) k3Instance
    rw [show 2 = meetAlg.agents from rfl, uniformOf_run]
    exact meet_solves_three axes_dynamic_complete k3Instance rfl
      ⟨rfl, SimpleGraph.connected_top (V := Fin 3), rfl, le_rfl, k3Instance_injective⟩

/-! ## The `n - 1` and `n - 3` upper bounds (6 Nov 2026): `HoleProgram.holeProgram` -/

/-- `K₃` with two agents: a well-formed instance with `n - 1` agents. -/
theorem k3_ok (ax : BroadcastAxes) (htop : ax.topology.holds (⊤ : SimpleGraph (Fin 3))) :
    InstanceOk ax k3Instance :=
  ⟨SimpleGraph.connected_top (V := Fin 3), htop, le_rfl, k3Instance_injective⟩

/-- **[Das2026Broadcast], Observation 3.4**, as generated: one program (`holeProgram`) solves
every admitted instance of the dynamic variant whose team is at least `n - 1`. -/
theorem obligation_Das2026Broadcast_dynamic_0 :
    Claims.broadcast_agents.obligation_Das2026Broadcast_dynamic_0 model_dynamic
      model_dynamic_assumptions :=
  HoleProgram.hole_claim axes_dynamic 1 ⟨k3Instance, k3_ok axes_dynamic trivial, by decide⟩
    (fun w _ h => Or.inl (by omega))

/-- **[Das2026Broadcast], Theorem 6.1, upper half** (Observation 3.4 on `K_n`), as generated. -/
theorem obligation_Das2026Broadcast_dynamic_complete_0 :
    Claims.broadcast_agents.obligation_Das2026Broadcast_dynamic_complete_0 model_dynamic_complete
      model_dynamic_complete_assumptions :=
  HoleProgram.hole_claim axes_dynamic_complete 1
    ⟨k3Instance, k3_ok axes_dynamic_complete rfl, by decide⟩ (fun w _ h => Or.inl (by omega))

/-- **[Das2026Broadcast], Lemma 6.2 with Observation 3.3**, as generated: `holeProgram` solves
every admitted instance on a connected bipartite graph whose team is at least `n - 3`. -/
theorem obligation_Das2026Broadcast_dynamic_bipartite_0 :
    Claims.broadcast_agents.obligation_Das2026Broadcast_dynamic_bipartite_0
      model_dynamic_bipartite model_dynamic_bipartite_assumptions :=
  HoleProgram.hole_claim axes_dynamic_bipartite 3
    ⟨HoleProgram.k2Instance, HoleProgram.k2_ok _ HoleProgram.k2_bipartite, by decide⟩
    (fun w hw h => Or.inr ⟨by omega, hw.2.1⟩)

/-- **[Das2026Broadcast], Theorem 6.5 / the bipartite bound on hypercubes**, as generated. -/
theorem obligation_Das2026Broadcast_dynamic_hypercube_0 :
    Claims.broadcast_agents.obligation_Das2026Broadcast_dynamic_hypercube_0
      model_dynamic_hypercube model_dynamic_hypercube_assumptions :=
  HoleProgram.hole_claim axes_dynamic_hypercube 3
    ⟨HoleProgram.k2Instance, HoleProgram.k2_ok _ HoleProgram.k2_hypercube, by decide⟩
    (fun w hw h => Or.inr ⟨by omega, HoleProgram.isHypercube_bipartite hw.2.1⟩)

/-- **The bipartite bound on grids**, as generated. -/
theorem obligation_Das2026Broadcast_dynamic_grid_0 :
    Claims.broadcast_agents.obligation_Das2026Broadcast_dynamic_grid_0
      model_dynamic_grid model_dynamic_grid_assumptions :=
  HoleProgram.hole_claim axes_dynamic_grid 3
    ⟨HoleProgram.k2Instance, HoleProgram.k2_ok _ HoleProgram.k2_grid, by decide⟩
    (fun w hw h => Or.inr ⟨by omega, HoleProgram.isGrid_bipartite hw.2.1⟩)

/-- **[Das2026Broadcast], Theorem 6.4, on its own start class** (row 16 as a sub-family): over
the generated model of `dynamic-hypercube`, when some coordinate separates the source agent from
every ignorant agent, fewer than `n/2` agents fail.  The generated row asks for every start. -/
theorem obligation_lb_Das2026Broadcast_dynamic_hypercube_0_halfStart :
    ∀ u w, HypercubeLower.HalfStart w →
      model_dynamic_hypercube.teamAt u w < model_dynamic_hypercube.size w / 2 →
      ¬ model_dynamic_hypercube.Solves u w :=
  HypercubeLower.hypercube_lower_halfStart

/-! ## The agent lower bounds as worst cases (6 Nov 2026, `NeedsAgentsWorst`) -/

/-- **[Das2026Broadcast], Theorem 6.1, row 4 as generated**: `n - 1` agents in the worst case
over the graphs with `n` nodes; the adversary picks `K_n` (`WorstCase.lb_dynamic_worst`). -/
theorem obligation_lb_Das2026Broadcast_dynamic_0 :
    Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_0 model_dynamic
      model_dynamic_assumptions := WorstCase.lb_dynamic_worst

/-- **[Das2026Broadcast], Theorem 6.4, row 16 as generated**: `n/2` agents in the worst case
over the hypercubes with `n` nodes; the adversary picks `Q_j` and a separated start
(`WorstCase.lb_hypercube_worst`, from `HypercubeLower.hypercube_lower_halfStart`). -/
theorem obligation_lb_Das2026Broadcast_dynamic_hypercube_0 :
    Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_hypercube_0
      model_dynamic_hypercube model_dynamic_hypercube_assumptions := WorstCase.lb_hypercube_worst

/-- **[Das2026Broadcast], Lemma 6.3, row 14 as generated**: `n - 3` agents in the worst case
over the bipartite graphs with `n` nodes; the adversary picks `K_{3,n-3}` and the start of the
lemma, and keeps the source agent and the ignorant agents in separate regions
(`BipartiteLower.lb_bipartite_worst`). -/
theorem obligation_lb_Das2026Broadcast_dynamic_bipartite_0 :
    Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_bipartite_0
      model_dynamic_bipartite model_dynamic_bipartite_assumptions :=
  BipartiteLower.lb_bipartite_worst

/-- **[Das2026Broadcast], Lemmas 5.4–5.5, row 19 as generated**: `(√n − 1)² + 1` agents in the
worst case over the grids with `n` nodes; the adversary picks the square grid, the source agent
on the top row, and opens every row and one rung between consecutive rows
(`GridLower.lb_grid_worst`). -/
theorem obligation_lb_Das2026Broadcast_dynamic_grid_0 :
    Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_grid_0
      model_dynamic_grid model_dynamic_grid_assumptions :=
  GridLower.lb_grid_worst

#print axioms obligation_lb_Das2026Broadcast_dynamic_bipartite_0
#print axioms BipartiteLower.lb_bipartite_worst_nonvacuous
#print axioms obligation_lb_Das2026Broadcast_dynamic_grid_0
#print axioms GridLower.lb_grid_worst_nonvacuous
#print axioms obligation_lb_Das2026Broadcast_dynamic_0
#print axioms WorstCase.lb_dynamic_worst_nonvacuous
#print axioms obligation_lb_Das2026Broadcast_dynamic_hypercube_0
#print axioms WorstCase.lb_hypercube_worst_nonvacuous
#print axioms obligation_lb_Das2026Broadcast_dynamic_hypercube_0_halfStart
#print axioms HypercubeLower.hypercube_lower_halfStart_nonvacuous
#print axioms obligation_Das2026Broadcast_dynamic_0
#print axioms obligation_Das2026Broadcast_dynamic_complete_0
#print axioms obligation_Das2026Broadcast_dynamic_bipartite_0
#print axioms obligation_Das2026Broadcast_dynamic_hypercube_0
#print axioms obligation_Das2026Broadcast_dynamic_grid_0
#print axioms obligation_Das2026Broadcast_static_0
#print axioms obligation_optimal_agents_static
#print axioms obligation_optimal_time_static_upper
#print axioms obligation_lb_Moses2026Broadcasting_static_0
#print axioms obligation_optimal_time_static
#print axioms DiameterLower.lb_static_nonvacuous
#print axioms obligation_Das2026Broadcast_dynamic_ring_0
#print axioms obligation_lb_Das2026Broadcast_dynamic_ring_0
#print axioms obligation_lb_Das2026Broadcast_dynamic_ring_0_n_ge_5
#print axioms obligation_optimal_agents_dynamic_ring
#print axioms obligation_lb_Das2026Broadcast_dynamic_complete_0
end MobilityMatters.Survey.BroadcastAgents.Proofs
