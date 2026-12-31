module

public import MobilityMatters.Assemble.GraphAgents.TemporalBudgetEngine
public import MobilityMatters.Formalization.Framework.TemporalQuantities

@[expose] public section

/-!
# The model of `dynamic-exploration/temporal` on the temporal-budget engine (task #63, step 2a)

NOT GENERATED (16 Nov 2026). New, additive module (APPROVAL #63, D1, D3, D4, D7). The model of the
variant "Temporally connected graphs, arbitrary topology" for the rows of [Gotoh2021Dynamic], on
the engine of `TemporalBudgetEngine.lean`: the world is an instance with the adversary's budget
`eta`, the algorithm is one program for the team of the instance (team from the instance:
`teamAt _ w = team w`), and the goal is perpetual exploration against every temporal graph of
`H(eta)` and every Look-Compute order.

**Axes** (`axes_temporal`, approved parts (c)): dynamics `temporal`, direction `undirected`,
timing `sync`, anonymous agents and nodes, whiteboards, arbitrary topology and initial
configuration, termination `perpetual`, no knowledge, simultaneous start, any team. The whiteboard
and the ports are the new engine's, not `NodeMemory.Whiteboard`'s. The model's assumptions are
`axesToAssumptions axes_temporal dynamicExplorationGoal`, which is the generated
`assumptions_temporal` by `rfl` (`Previews/DynamicExplorationTemporal.lean`).

**Measures.** `team`, `size`, `edges`, `degree`, `diameter` as in `Compose.modelOf`, read on
`w.inst`; `agents` and `colours` are `0` (team from the instance, as `Model.teamFromInstance`);
the survey records no memory, so `bits` is `0`; perpetual exploration has no time, so `time` is
`0` and `timeBounded` is `False` (no time bound can be claimed).

| source | Lean | status |
|---|---|---|
| the variant's axes | `axes_temporal` | DEFINED |
| the model | `temporalBudgetModel` | DEFINED |
| the team is the instance's | `temporalBudgetModel_teamAt` | PROVED |
| `η` of the instance, §3.1 p. 5 | `temporalQuantities` | DEFINED |
| non-vacuity of the class of Thm 3 (D7) | `questionOnT_met` | PROVED (a one-node instance) |
-/

namespace MobilityMatters.Assemble.GraphAgents.TemporalBudget

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound

/-- The **axes** of the variant "Temporally connected graphs, arbitrary topology" of the family
`dynamic-exploration` on the temporal-budget engine (APPROVAL #63, parts (c)). -/
def axes_temporal : GraphAgentAxes where
  dynamics := .temporal
  direction := .undirected
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .sync
  nodeMemory := .whiteboard
  nodeIds := .anonymous
  topology := .arbitrary
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .perpetual
  graphSize := .countable
  start := .simultaneous
  help := .none
  team := .any
  crashes := 0
  faultsConsistent := by decide

/-- **The model** of the variant `temporal` of `dynamic-exploration` on the temporal-budget
engine: a team of anonymous agents with writable whiteboards explores perpetually every temporal
graph of `H(eta)` on the footprint ([Gotoh2021Dynamic] §2-3, pp. 3-7). -/
noncomputable def temporalBudgetModel : Model where
  assumptions := axesToAssumptions axes_temporal dynamicExplorationGoal
  World := TemporalBudgetInstance
  Algo := TBProgram
  goal u w := TBSolves u w
  Solves u w := TBSolves u w
  team w := w.inst.team
  size w := instanceSize w.inst
  edges w := instanceEdges w.inst
  degree w := w.inst.D
  diameter w := graphDiameter w.inst.H
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  admits _ w := InstanceOk w
  timeBounded _ _ := False
  teamAt _ w := w.inst.team

/-- The team belongs to the instance. -/
theorem temporalBudgetModel_teamAt (u : temporalBudgetModel.Algo)
    (w : temporalBudgetModel.World) :
    temporalBudgetModel.teamAt u w = temporalBudgetModel.team w := rfl

/-- **The evanescence of an instance** (APPROVAL D4): the adversary's budget `eta`, at least
`η(G)` of every temporal graph the instance admits (`TemporalBudget.reading`). -/
def temporalQuantities : TemporalQuantities temporalBudgetModel where
  evanescence w := w.eta

/-! ## Non-vacuity (D7): the class of Theorem 3 has a solved instance -/

/-- The port graph with one node and no port. -/
def onePG : PortGraph (Fin 1) 0 where
  degree := fun _ => 0
  degree_le := by intro v; simp
  nbr := fun v _ => v
  nbr_inj := by intro v p q hp; exact absurd hp (by simp)
  rev := fun _ p => p
  rev_valid := by intro v p hp; exact absurd hp (by simp)
  rev_spec := by intro v p hp; exact absurd hp (by simp)

/-- The instance with one node, a team of `k` agents and the budget `eta`. -/
def oneNode (k eta : ℕ) (hk : 1 ≤ k) : TemporalBudgetInstance where
  inst :=
    { n := 1
      D := 0
      G := onePG
      H := ⊥
      hAdj := inferInstance
      compat := by intro v w; simp [onePG]
      team := k
      hteam := hk
      start := fun _ => 0
      labels := fun _ => 0
      blackHole := 0
      goodCount := k
      hgoodCount := le_rfl
      weights := fun _ => 0
      treasure := 0 }
  eta := eta

/-- For every team size `k ≥ 1` and budget `eta`, the one-node instance `oneNode k eta hk` satisfies `InstanceOk`: its footprint has a single node, so any two nodes coincide. -/
theorem oneNode_ok (k eta : ℕ) (hk : 1 ≤ k) : InstanceOk (oneNode k eta hk) := by
  have : Nonempty (Fin (oneNode k eta hk).inst.n) := ⟨(0 : Fin 1)⟩
  exact ⟨fun u v => by rw [Subsingleton.elim (α := Fin 1) u v]⟩

/-- Every program explores the one-node instance perpetually. -/
theorem solves_oneNode (u : TBProgram) (k eta : ℕ) (hk : 1 ≤ k) :
    TBSolves u (oneNode k eta hk) := by
  refine ⟨oneNode_ok k eta hk, fun G _ ord _ v T => ⟨T, le_rfl, ⟨0, hk⟩, ?_⟩⟩
  exact Subsingleton.elim (α := Fin 1) _ _

/-- **D7: the class of the impossibility is met** for every `eta ≥ 1`: Algorithm 1 explores an
instance with a team of `2 * eta` agents and the budget `eta` (one node). So the row
`obligation_lb_Gotoh2021Dynamic_temporal_0` is not true for want of a covered instance. -/
theorem questionOnT_met (eta : ℕ) (heta : 1 ≤ eta) :
    QuestionOnT.Met temporalBudgetModel (fun w => temporalQuantities.evanescence w ≤ eta)
      (Bound.exact (2 * eta)) :=
  ⟨algorithm1, 0, oneNode (2 * eta) eta (by omega), ⟨oneNode_ok _ _ _, rfl⟩, le_rfl,
    solves_oneNode _ _ _ _⟩

end MobilityMatters.Assemble.GraphAgents.TemporalBudget
