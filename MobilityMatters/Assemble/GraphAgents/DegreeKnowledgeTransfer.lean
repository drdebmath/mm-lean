module

public import MobilityMatters.Assemble.GraphAgents.DegreeKnowledgeTransfer.Natural
public import MobilityMatters.Assemble.GraphAgents.DegreeKnowledgeTransfer.TaskTime
public import MobilityMatters.Assemble.GraphAgents.DegreeKnowledgeTransfer.Families
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Perpetual
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync

@[expose] public section

/-!
# Degree knowledge, follow-up of #140: blind programs, the start of the run, the model transfer

Hub task #2985 (Step-1 contract approved by the coordinator ruling of 8 Dec 2026).  Additive leaf:
no engine file is edited, no generated model is imported, no survey row is booked.

The pieces are split into the files `DegreeKnowledgeTransfer/{Natural, Start, Runs, Bits, TaskTime,
Families}.lean` (subtasks 3122–3127); this file assembles them, states the model-level transfer of
`trueDegreeModel`, and gives the non-vacuous instances on a padded instance (`trueDelta < D`).

## Status table (item → Lean name → status)

| Item | Lean name | Status |
|---|---|---|
| 1 blind by a natural rule (program) | `degreeBlind_of_natural` (Natural) | PROVED in subtask 3122 |
| 1 blind by a natural rule (output) | `GraphAgentAlgorithm.degreeBlind_of_natural` (Natural) | PROVED in subtask 3122 |
| 1 examples re-derived | `stayProgram_degreeBlind_of_natural`, `backtrackProgram_degreeBlind_of_natural`, `stayAlgorithm_degreeBlind`, `backtrackAlgorithm_degreeBlind` | PROVED in subtask 3122 |
| 2 `instanceOk` under `shrink` (side condition: the guards) | `instanceOk_shrink_iff_of_guards`, `instanceOk_shrink_iff_guards` (Start) | PROVED in subtask 3123 |
| 2 visible labels | `visible_shrink_of_labels`, `initialConf_lift_iff_visible` (Start) | PROVED in subtask 3123 |
| 2 arbitrary `Readings.instanceOk` / `Ids.Meaning.visible` | `instanceOk_shrink_counterexample`, `visible_shrink_counterexample` (Start) | NOT FORMALISED unconditionally: false (a reading of `D` on the padded instance) |
| 3 transfer of `Solves`, `time`, `bits` (and `admits`) of `trueDegreeModel` | `trueDegreeModel_solves_shrink_iff`, `trueDegreeModel_time_shrink`, `trueDegreeModel_bits_shrink`, `trueDegreeModel_admits_shrink_iff` | PROVED (under `Readings.ShrinkInvariant`) |
| 3 the readings of the parts are shrink-invariant | `parts_readings_shrinkInvariant` (from `parts_task_shrink_iff`, `parts_time_shrink`, `parts_instanceBits_shrink`) | PROVED (CONDITIONAL: guards, visible labels, local communication, fault-free faults meaning, observational goal) |
| 3 exploration (`parts_perpetual` meanings, budget 0) | `exploration_readings_shrinkInvariant`, `explorationParts`, `exploration_padded_transfer` | PROVED |
| 3 gathering on graphs (`parts_labelled` meanings) | `gatheringGraphs_readings_shrinkInvariant`, `gatheringParts`, `gathering_padded_transfer` | PROVED |
| faulty runs (a Byzantine light may hold a port `≥ trueDelta w`) | — | NOT FORMALISED (out of scope; `FaultFree` is a hypothesis, discharged only at budget 0 or `Faults.None`) |
| global-view steps (`communication.glob = true`) | — | NOT FORMALISED (hypothesis `hlocal`) |

The model-level theorems use `Readings.ShrinkInvariant` (the well-formed instances, and the task,
time and bits of every blind algorithm agree on `w` and `shrink w`); `parts_readings_shrinkInvariant`
proves it for `Parts.readings` from the explicit side conditions, and the two family theorems
discharge every side condition for the named meanings (their projections hold by `rfl` for the
generated parts, see `explorationParts`, `gatheringParts`).  The uniform-program wrapper of
labelled gathering is a separate builder; this file covers the `Parts.readings` it uses.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms` on every theorem of
the table above; the `Natural` pieces use `propext` and `Quot.sound` only).
-/

namespace MobilityMatters.Assemble.GraphAgents.DegreeKnowledge

open MobilityMatters.Graphs.AgentsRound (AgentSnap AgentAct AgentLight AgentMemory AgentEnv)
open MobilityMatters.Assemble.GraphAgents.Compose (Readings Parts)
open MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel (trueDelta)

noncomputable section

/-! ## Item 3: the transfer of the model `trueDegreeModel` -/

section ModelTransfer

variable {axes : GraphAgentAxes} {goal : GraphAgentGoal} {R : Readings} {w : GraphAgentInstance}

/-- **`Solves` agrees on `w` and `shrink w`** for a blind algorithm. -/
theorem trueDegreeModel_solves_shrink_iff (H : R.ShrinkInvariant w)
    (a : (trueDegreeModel axes goal R).Algo) (ha : a.1.DegreeBlind) :
    (trueDegreeModel axes goal R).Solves a w ↔ (trueDegreeModel axes goal R).Solves a (shrink w) :=
  (H.2 a.1 ha).1

/-- **The time agrees on `w` and `shrink w`** for a blind algorithm. -/
theorem trueDegreeModel_time_shrink (H : R.ShrinkInvariant w)
    (a : (trueDegreeModel axes goal R).Algo) (ha : a.1.DegreeBlind) :
    (trueDegreeModel axes goal R).time a w = (trueDegreeModel axes goal R).time a (shrink w) :=
  (H.2 a.1 ha).2.1

/-- **The bits agree on `w` and `shrink w`** for a blind algorithm. -/
theorem trueDegreeModel_bits_shrink (H : R.ShrinkInvariant w)
    (a : (trueDegreeModel axes goal R).Algo) (ha : a.1.DegreeBlind) :
    (trueDegreeModel axes goal R).bits a w = (trueDegreeModel axes goal R).bits a (shrink w) :=
  (H.2 a.1 ha).2.2

/-- **The admission agrees on `w` and `shrink w`** (the same team, the well-formed instances). -/
theorem trueDegreeModel_admits_shrink_iff (H : R.ShrinkInvariant w)
    (a : (trueDegreeModel axes goal R).Algo) :
    (trueDegreeModel axes goal R).admits a w ↔ (trueDegreeModel axes goal R).admits a (shrink w) :=
  and_congr Iff.rfl H.1.symm

end ModelTransfer

/-! ## Item 3: the readings of the parts -/

/-- **The readings of the parts are shrink-invariant** under the explicit side conditions: the
guards, the visible labels, local communication, a fault-free faults meaning and an
observational goal. -/
theorem parts_readings_shrinkInvariant (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (epochs : Bool) (w : GraphAgentInstance)
    (hguards : InstanceGuards X (shrink w) ↔ InstanceGuards X w)
    (hv : ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i)
    (hlocal : X.communication.glob = false) (hf : FaultFree X axes)
    (hg : GoalObservational X w) :
    (X.readings axes goal epochs).ShrinkInvariant w :=
  ⟨instanceOk_shrink_iff_of_guards X axes goal epochs w hguards, fun a hb =>
    ⟨parts_task_shrink_iff X axes goal epochs a hb hv hlocal hf hg,
      parts_time_shrink X axes goal epochs a hb hv hlocal hf hg,
      (parts_instanceBits_shrink X axes a.program hb.prog hv hlocal hf).symm⟩⟩

/-- **Exploration** (the meanings of `Survey.Exploration.Models.parts_perpetual`): the readings are
shrink-invariant at the fault budget `0`. -/
theorem exploration_readings_shrinkInvariant (X : Parts) (axes : GraphAgentAxes)
    (goal : GraphAgentGoal) (epochs : Bool) (w : GraphAgentInstance)
    (hc : X.communication = Assumptions.Model.Communication.None.meaning)
    (hi : X.ids = Assumptions.Model.Ids.Anonymous.meaning)
    (hfa : X.faults = Assumptions.Model.Faults.StrongByzantine.meaning) (hcr : axes.crashes = 0)
    (ht : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (hs : X.graphSize = Assumptions.Family.GraphSize.Countable.meaning)
    (hn : X.nodeIds = Assumptions.Model.NodeIds.Anonymous.meaning)
    (hgoal : X.goal = Assumptions.Family.Exploration.Goal.meaning) :
    (X.readings axes goal epochs).ShrinkInvariant w :=
  parts_readings_shrinkInvariant X axes goal epochs w
    (instanceGuards_shrink_iff_of_arbitrary X w ht hs hn)
    (visible_shrink_of_labels X w (fun _ _ _ => none) (fun w' i => by rw [hi]; rfl))
    (by rw [hc]; rfl)
    (faultFree_of_strongByzantine_zero X axes hfa hcr)
    (goalObservational_exploration X w hgoal)

/-- **Gathering on graphs** (the meanings of `Survey.GatheringGraphs.Models.parts_labelled`): the
readings are shrink-invariant. -/
theorem gatheringGraphs_readings_shrinkInvariant (X : Parts) (axes : GraphAgentAxes)
    (goal : GraphAgentGoal) (epochs : Bool) (w : GraphAgentInstance)
    (hc : X.communication = Assumptions.Model.Communication.None.meaning)
    (hi : X.ids = Assumptions.Model.Ids.Unique.meaning)
    (hfa : X.faults = Assumptions.Model.Faults.None.meaning)
    (ht : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (hs : X.graphSize = Assumptions.Family.GraphSize.Countable.meaning)
    (hn : X.nodeIds = Assumptions.Model.NodeIds.Anonymous.meaning)
    (hgoal : X.goal = Assumptions.Family.GatheringGraphs.Goal.meaning) :
    (X.readings axes goal epochs).ShrinkInvariant w :=
  parts_readings_shrinkInvariant X axes goal epochs w
    (instanceGuards_shrink_iff_of_arbitrary X w ht hs hn)
    (visible_shrink_of_labels X w (fun _ l i => some (l i)) (fun w' i => by rw [hi]; rfl))
    (by rw [hc]; rfl)
    (faultFree_of_none X axes hfa)
    (goalObservational_gatheringGraphs X w hgoal)

/-! ## Non-vacuity: the parts of the two variants, a padded instance, blind algorithms -/

/-- The meanings of `Survey.Exploration.Models.parts_perpetual` (copied; the generated models are
not imported). -/
def explorationParts : Parts where
  communication := Assumptions.Model.Communication.None.meaning
  timing := Assumptions.Model.Timing.Async.meaning
  ids := Assumptions.Model.Ids.Anonymous.meaning
  faults := Assumptions.Model.Faults.StrongByzantine.meaning
  nodeMemory := Assumptions.Model.NodeMemory.None.meaning
  nodeIds := Assumptions.Model.NodeIds.Anonymous.meaning
  topology := Assumptions.Model.Topology.Arbitrary.meaning
  initial := Assumptions.Model.Initial.Arbitrary.meaning
  direction := Assumptions.Model.Direction.Undirected.meaning
  count := Assumptions.Model.Count.Any.meaning
  termination := Assumptions.Family.Termination.Perpetual.meaning
  knowledge := Assumptions.Family.Knowledge.None.meaning
  team := Assumptions.Family.Team.Any.meaning
  graphSize := Assumptions.Family.GraphSize.Countable.meaning
  start := Assumptions.Family.Start.Delay.meaning
  goal := Assumptions.Family.Exploration.Goal.meaning

/-- The meanings of `Survey.GatheringGraphs.Models.parts_labelled` (copied). -/
def gatheringParts : Parts where
  communication := Assumptions.Model.Communication.None.meaning
  timing := Assumptions.Model.Timing.Sync.meaning
  ids := Assumptions.Model.Ids.Unique.meaning
  faults := Assumptions.Model.Faults.None.meaning
  nodeMemory := Assumptions.Model.NodeMemory.None.meaning
  nodeIds := Assumptions.Model.NodeIds.Anonymous.meaning
  topology := Assumptions.Model.Topology.Arbitrary.meaning
  initial := Assumptions.Model.Initial.Dispersed.meaning
  direction := Assumptions.Model.Direction.Undirected.meaning
  count := Assumptions.Model.Count.Any.meaning
  termination := Assumptions.Family.Termination.Return.meaning
  knowledge := Assumptions.Family.Knowledge.None.meaning
  team := Assumptions.Family.Team.Any.meaning
  graphSize := Assumptions.Family.GraphSize.Countable.meaning
  start := Assumptions.Family.Start.Delay.meaning
  goal := Assumptions.Family.GatheringGraphs.Goal.meaning

/-- The stay program is `Silent`: for every `D`, state and snapshot, its `compute` gives the same result on the snapshot as on `forgetOthers snap`, so it ignores the memories of co-located agents (proved by `rfl`). Used to build `explorationStay`. -/
theorem stayProgram_silent : stayProgram.Silent := fun _ _ _ => rfl

/-- The backtrack program is `Silent` (same statement as `stayProgram_silent`, for `backtrackProgram`; proved by `rfl`). Used to build `gatheringBacktrack`. -/
theorem backtrackProgram_silent : backtrackProgram.Silent := fun _ _ _ => rfl

/-- The stay algorithm as an algorithm of the true-degree exploration model. -/
def explorationStay (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) :
    (trueDegreeModel axes goal (explorationParts.readings axes goal epochs)).Algo :=
  ⟨stayAlgorithm, fun _ => stayProgram_silent, stayProgram_degreeBlind_of_natural⟩

/-- The backtrack algorithm (view-dependent output) as an algorithm of the true-degree gathering
model. -/
def gatheringBacktrack (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) :
    (trueDegreeModel axes goal (gatheringParts.readings axes goal epochs)).Algo :=
  ⟨backtrackAlgorithm, fun _ => backtrackProgram_silent, backtrackProgram_degreeBlind_of_natural⟩

/-- **Instance of the exploration transfer on a padded instance** (`trueDelta < D`). -/
theorem exploration_padded_transfer (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (hcr : axes.crashes = 0) :
    trueDelta paddedInstance < paddedInstance.D ∧
    ((trueDegreeModel axes goal (explorationParts.readings axes goal epochs)).Solves
        (explorationStay axes goal epochs) paddedInstance ↔
      (trueDegreeModel axes goal (explorationParts.readings axes goal epochs)).Solves
        (explorationStay axes goal epochs) (shrink paddedInstance)) ∧
    (trueDegreeModel axes goal (explorationParts.readings axes goal epochs)).time
        (explorationStay axes goal epochs) paddedInstance =
      (trueDegreeModel axes goal (explorationParts.readings axes goal epochs)).time
        (explorationStay axes goal epochs) (shrink paddedInstance) ∧
    (trueDegreeModel axes goal (explorationParts.readings axes goal epochs)).bits
        (explorationStay axes goal epochs) paddedInstance =
      (trueDegreeModel axes goal (explorationParts.readings axes goal epochs)).bits
        (explorationStay axes goal epochs) (shrink paddedInstance) := by
  have H := exploration_readings_shrinkInvariant explorationParts axes goal epochs paddedInstance
    rfl rfl rfl hcr rfl rfl rfl rfl
  exact ⟨paddedInstance_trueDelta_lt,
    trueDegreeModel_solves_shrink_iff H _ stayAlgorithm_degreeBlind,
    trueDegreeModel_time_shrink H _ stayAlgorithm_degreeBlind,
    trueDegreeModel_bits_shrink H _ stayAlgorithm_degreeBlind⟩

/-- **Instance of the gathering transfer on a padded instance**, with a view-dependent output. -/
theorem gathering_padded_transfer (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) :
    trueDelta paddedInstance < paddedInstance.D ∧
    ((trueDegreeModel axes goal (gatheringParts.readings axes goal epochs)).Solves
        (gatheringBacktrack axes goal epochs) paddedInstance ↔
      (trueDegreeModel axes goal (gatheringParts.readings axes goal epochs)).Solves
        (gatheringBacktrack axes goal epochs) (shrink paddedInstance)) ∧
    (trueDegreeModel axes goal (gatheringParts.readings axes goal epochs)).time
        (gatheringBacktrack axes goal epochs) paddedInstance =
      (trueDegreeModel axes goal (gatheringParts.readings axes goal epochs)).time
        (gatheringBacktrack axes goal epochs) (shrink paddedInstance) ∧
    (trueDegreeModel axes goal (gatheringParts.readings axes goal epochs)).bits
        (gatheringBacktrack axes goal epochs) paddedInstance =
      (trueDegreeModel axes goal (gatheringParts.readings axes goal epochs)).bits
        (gatheringBacktrack axes goal epochs) (shrink paddedInstance) := by
  have H := gatheringGraphs_readings_shrinkInvariant gatheringParts axes goal epochs paddedInstance
    rfl rfl rfl rfl rfl rfl rfl
  exact ⟨paddedInstance_trueDelta_lt,
    trueDegreeModel_solves_shrink_iff H _ backtrackAlgorithm_degreeBlind,
    trueDegreeModel_time_shrink H _ backtrackAlgorithm_degreeBlind,
    trueDegreeModel_bits_shrink H _ backtrackAlgorithm_degreeBlind⟩

end

end MobilityMatters.Assemble.GraphAgents.DegreeKnowledge
