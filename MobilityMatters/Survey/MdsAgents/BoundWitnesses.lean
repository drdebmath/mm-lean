module

public import MobilityMatters.Formalization.Bound.MdsAgents.NoKnowledge
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
# Non-vacuity witness of a held `mds-agents` row (repair 3; hub task 971)

Repair 3 of the formalisation audit (Lean commit edd89f4e) credits a row on a class of
instances only with a proof that the class has a member in the variant's model: the generated
statement `Claims.mds_agents.<row>_at_model_inhabited`
(`MobilityMatters/Formalization/Bound/MdsAgents/NoKnowledge.lean`). Since Lean 64e4ee14 the
statement asks for an instance the model admits for some program
(`∃ alg w, model_no_knowledge.admits alg w ∧ class w`). For the row below the class is the
rooted starts, `MobilityMatters.Graphs.Rooted w.start`; the world type of `model_no_knowledge` is
`GraphAgentInstance` and its programs are `parts_no_knowledge.UniformAlgo`.

The witness: the idle uniform program `idleU` (one state, every agent stays; it reads nothing of
the other agents, so it is silent and admissible) and the instance `oneNodeInst` with one node
and one agent, a rooted start. `model_no_knowledge` admits it for every program
(`composeU_admits`: the instance is well formed, `oneNodeInst_ok`). The instance and its
well-formedness proof are those of `RowsNoKnowledge.oneInst` / `oneInst_ok`
(`Survey/MdsAgents/Rows/NoKnowledge.lean`), restated here so that this file does not import the
row's proof (`RootedBridge`), which would take the import closure over 60.

| Row (`Claims.mds_agents.`) | Lean name (this namespace) | Status |
|---|---|---|
| `obligation_Chand2023Cover_no_knowledge_0_at_model_inhabited` | same | PROVED |
-/

namespace MobilityMatters.Survey.MdsAgents.BoundWitnesses

open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.MdsAgents.Models

/-- The idle uniform program: one state, one data value; every agent keeps its light and stays. -/
noncomputable def idleProg : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ s v => (s, v.own, .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The idle program, a program of `model_no_knowledge` (it is silent). -/
noncomputable def idleU : parts_no_knowledge.UniformAlgo :=
  ⟨idleProg, fun _ _ _ _ => rfl⟩

/-- The port-labelled graph with one node and no port. -/
def onePG : PortGraph (Fin 1) 0 where
  degree := fun _ => 0
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v
  nbr_inj := fun _ p => p.elim0
  rev := fun _ p => p
  rev_valid := fun _ p => p.elim0
  rev_spec := fun _ p => p.elim0

/-- The instance with one node and one agent, labelled `0`. -/
def oneNodeInst : GraphAgentInstance where
  n := 1
  D := 0
  G := onePG
  H := ⊥
  hAdj := inferInstance
  compat := by
    intro v w
    simp only [SimpleGraph.bot_adj, false_iff, not_exists]
    exact fun p => p.elim0
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- The one-node instance is well formed in the variant. -/
theorem oneNodeInst_ok : parts_no_knowledge.instanceOk axes_no_knowledge oneNodeInst := by
  have hconn : (oneNodeInst.H).Connected := by
    -- needed: the instance argument `Nonempty` of `SimpleGraph.Connected.mk`
    have : Nonempty (Fin oneNodeInst.n) := ⟨(0 : Fin 1)⟩
    exact ⟨fun u v => by rw [Subsingleton.elim (α := Fin 1) u v]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [parts_no_knowledge, Assumptions.Model.Count.KLeN.meaning, oneNodeInst, Graphs.AtMostNodes]
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show (0 : ℕ) < 1 + _; omega
  · exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
  · trivial
  · exact hconn
  · exact fun _ => hconn
  · exact fun _ u v h => h.symm
  · show 1 ≤ 1; exact le_rfl
  · exact ComposeFacts.countable_ok oneNodeInst
  · rfl
  · exact LabelSpaceOk.of_zero _ _ rfl

/-- `model_no_knowledge` admits the one-node instance for the idle program. -/
theorem oneNodeInst_admitted : model_no_knowledge.admits idleU oneNodeInst :=
  (composeU_admits _ _ _ _ _ _).2 oneNodeInst_ok

/-- The one-node instance `oneNodeInst` has a rooted start: its single agent starts at node `0`
(all agents start at the same node). -/
theorem oneNodeInst_rooted : MobilityMatters.Graphs.Rooted oneNodeInst.start :=
  fun _ _ => rfl

/-- The rooted-instance class of `Claims.mds_agents.obligation_Chand2023Cover_no_knowledge_0_at_model` is inhabited: `model_no_knowledge` admits `oneNodeInst` for the idle uniform program `idleU` (`oneNodeInst_admitted`), and the instance is rooted (`oneNodeInst_rooted`). -/
theorem obligation_Chand2023Cover_no_knowledge_0_at_model_inhabited :
    Claims.mds_agents.obligation_Chand2023Cover_no_knowledge_0_at_model_inhabited :=
  ⟨idleU, oneNodeInst, oneNodeInst_admitted, oneNodeInst_rooted⟩

end MobilityMatters.Survey.MdsAgents.BoundWitnesses
