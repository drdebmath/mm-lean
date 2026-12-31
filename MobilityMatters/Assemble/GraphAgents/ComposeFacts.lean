module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGridOriented
public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Idle
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Homonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.WeakByzantine
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.Whiteboard
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Ring
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Grid
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Complete
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Hypercube
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Bipartite
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Directed
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Stop
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Perpetual
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.BoundN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Map
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Sod
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.NDelta
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Unknown
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Known
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.KEqN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Large
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.LocallyFinite
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Finite
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Simultaneous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.BlackHoleSearch.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.BfsAgents.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Decontamination.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.DynamicExploration.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GatheringGraphs.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.LeaderElectionAgents.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MdsAgents.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MisAgents.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MstAgents.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.SubgraphCountingAgents.Goal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.TreasureHunt.Goal
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

@[expose] public section

/-!
# Facts of the composed graph-agent engine over the parts (task 89, 15 Nov 2026)

The legacy-engine proof migration (task 89) moves proof files off the monolithic engine
`Assemble/GraphAgents.lean` (and `GraphAgentsTeam`, `GraphAgentsDelay`, `GraphAgentsDynCap`) onto
the composed engine (`Assemble/GraphAgents/Compose.lean`, `Core.lean`, `Assumptions/**`).  This
file holds the few facts and small definitions those files used from the legacy engine, restated
over the parts, so that they do not import the legacy engine:

* `twoPathPortGraph`, `ring3PortGraph`: the port graphs of the two-node path and of the ring
  `C_3`, **token-for-token copies** of the legacy engine's definitions of the same names
  (`Assemble/GraphAgents.lean`, the examples), in this namespace.  They are definitionally the
  legacy ones (each field is the same term), and they can replace them once the legacy engine is
  retired;
* `countable_ok`, `locallyFinite_ok`, `finite_ok`: every instance satisfies the meaning of each
  value of the `graph-size` axis (the legacy `graphSizeOk_of_finite`, value by value): the
  instance has a finite set of nodes.
* `partsOf axes goal` and the meaning of each value of each axis (`communicationOf`, …,
  `goalOf`), in the namespace `Compose` (task 90, 16 Nov 2026; moved verbatim from
  `SplitCheck.lean`, which keeps the equalities with the legacy readings): the parts of an axes
  record.  Proof files restate a lemma generic over the axes record at `partsOf axes goal`, so that
  its arguments are unchanged at every call site; the equivalence with the legacy statement is
  proved in `RestateCheck.lean`.  The facts about a value's meaning that name no legacy reading
  (`communicationOf_isNone`, `faultsOf_isNone`, …) moved with them.
-/

namespace MobilityMatters.Assemble.GraphAgents.ComposeFacts

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-! ## The graph-size meanings hold on every instance -/

/-- Every instance satisfies the meaning of `graph-size = countable` (its nodes are `Fin n`). -/
theorem countable_ok (w : GraphAgentInstance) : Family.GraphSize.Countable.meaning.ok w :=
  (inferInstance : Countable (Fin w.n))

/-- Every instance satisfies the meaning of `graph-size = locally-finite`. -/
theorem locallyFinite_ok (w : GraphAgentInstance) :
    Family.GraphSize.LocallyFinite.meaning.ok w :=
  (⟨inferInstance, fun _ => Set.toFinite _⟩ :
    Countable (Fin w.n) ∧ ∀ v, (w.H.neighborSet v).Finite)

/-- Every instance satisfies the meaning of `graph-size = finite`. -/
theorem finite_ok (w : GraphAgentInstance) : Family.GraphSize.Finite.meaning.ok w :=
  (inferInstance : Finite (Fin w.n))

/-! ## Two small port graphs (copies of the legacy engine's examples) -/

/-- The **two-node path** as a port graph: one port at each node, leading to the other node
(the legacy `GraphAgents.twoPathPortGraph`, token for token). -/
def twoPathPortGraph : PortGraph (Fin 2) 1 where
  degree := fun _ => 1
  degree_le := by intro v; simp
  nbr := fun v p => ⟨1 - v.val, by omega⟩
  nbr_inj := by
    intro v p q _ _ hpq
    have hpq' : p = q := Fin.ext (by omega)
    exact absurd hpq' hpq
  rev := fun _ p => ⟨0, by omega⟩
  rev_valid := by intro v p _; exact Fin.isLt _
  rev_spec := by
    intro v p _
    fin_cases v <;> decide

/-- The **ring `C_3`** as a port graph: port `0` leads to the next node, port `1` to the previous
one (the legacy `GraphAgents.ring3PortGraph`, token for token). -/
def ring3PortGraph : PortGraph (Fin 3) 2 where
  degree := fun _ => 2
  degree_le := by intro v; simp
  nbr := fun v p =>
    if p.val = 0 then ⟨(v.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    else ⟨(v.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  nbr_inj := by
    intro v p q _ _ hpq
    fin_cases p <;> fin_cases q
    · exact absurd hpq (by decide)
    · fin_cases v <;> decide
    · fin_cases v <;> decide
    · exact absurd hpq (by decide)
  rev := fun v p => ⟨1 - p.val, by omega⟩
  rev_valid := by
    intro v p _
    fin_cases p <;> fin_cases v <;> decide
  rev_spec := by
    intro v p _
    fin_cases p <;> fin_cases v <;> decide


/-- The **two-node path** as an instance: two agents with labels `0, 1` at the two nodes (the
legacy `GraphAgents.twoPathInstance`, token for token, on the copied port graph; task 90). -/
def twoPathInstance : GraphAgentInstance where
  n := 2
  D := 1
  G := twoPathPortGraph
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := 2
  hteam := by decide
  start := fun i => ⟨i.val, by omega⟩
  labels := fun i => i.val
  blackHole := 0
  goodCount := 2
  hgoodCount := by decide
  weights := fun _ => 0
  treasure := 0

/-- The two-node path is **connected** (the legacy `GraphAgents.twoPath_connected`). -/
theorem twoPath_connected : (twoPathInstance.H).Connected := by
  have : (⊤ : SimpleGraph (Fin 2)).Connected := by
    decide
  simpa [twoPathInstance] using this

end MobilityMatters.Assemble.GraphAgents.ComposeFacts

/-! ## The parts of an axes record (task 90: moved from `SplitCheck.lean`) -/

namespace MobilityMatters.Assemble.GraphAgents.Compose

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions

noncomputable section

/-! ## The meaning of each value -/

/-- The meaning of a value of the axis `communication`. -/
def communicationOf : Communication → Model.Communication.Meaning
  | .none => Model.Communication.None.meaning
  | .local => Model.Communication.Local.meaning
  | .hHop => Model.Communication.HHop.meaning
  | .global => Model.Communication.Global.meaning

/-- The meaning of a value of the axis `timing`. -/
def timingOf : Timing → Model.Timing.Meaning
  | .sync => Model.Timing.Sync.meaning
  | .async => Model.Timing.Async.meaning

/-- The meaning of a value of the axis `ids`. -/
def idsOf : Graphs.Ids → Model.Ids.Meaning
  | .anonymous => Model.Ids.Anonymous.meaning
  | .homonymous => Model.Ids.Homonymous.meaning
  | .unique => Model.Ids.Unique.meaning

/-- The meaning of a value of the axis `faults`. -/
def faultsOf : Common.Faults → Model.Faults.Meaning
  | .none => Model.Faults.None.meaning
  | .crash => Model.Faults.Crash.meaning
  | .weakByzantine => Model.Faults.WeakByzantine.meaning
  | .strongByzantine => Model.Faults.StrongByzantine.meaning

/-- The meaning of a value of the axis `nodeMemory`. -/
def nodeMemoryOf : NodeMemory → Model.NodeMemory.Meaning
  | .none => Model.NodeMemory.None.meaning
  | .whiteboard => Model.NodeMemory.Whiteboard.meaning

/-- The meaning of a value of the axis `nodeIds`. -/
def nodeIdsOf : NodeIds → Model.NodeIds.Meaning
  | .anonymous => Model.NodeIds.Anonymous.meaning
  | .labelled => Model.NodeIds.Labelled.meaning

/-- The meaning of a value of the axis `topology`. -/
def topologyOf : Topology → Model.Topology.Meaning
  | .arbitrary => Model.Topology.Arbitrary.meaning
  | .ring => Model.Topology.Ring.meaning
  | .tree => Model.Topology.Tree.meaning
  | .grid => Model.Topology.Grid.meaning
  | .complete => Model.Topology.Complete.meaning
  | .hypercube => Model.Topology.Hypercube.meaning
  | .bipartite => Model.Topology.Bipartite.meaning

/-- The meaning of a value of the axis `initial`. -/
def initialOf : Initial → Model.Initial.Meaning
  | .arbitrary => Model.Initial.Arbitrary.meaning
  | .rooted => Model.Initial.Rooted.meaning
  | .dispersed => Model.Initial.Dispersed.meaning

/-- The meaning of a value of the axis `direction`. -/
def directionOf : Direction → Model.Direction.Meaning
  | .directed => Model.Direction.Directed.meaning
  | .undirected => Model.Direction.Undirected.meaning

/-- The meaning of a value of the axis `count`. -/
def countOf : Count → Model.Count.Meaning
  | .any => Model.Count.Any.meaning
  | .kLeN => Model.Count.KLeN.meaning

/-- The meaning of a value of the axis `termination`. -/
def terminationOf : Problems.Termination → Family.Termination.Meaning
  | .return_ => Family.Termination.Return.meaning
  | .stop => Family.Termination.Stop.meaning
  | .perpetual => Family.Termination.Perpetual.meaning

/-- The meaning of a value of the axis `knowledge`. -/
def knowledgeOf : Knowledge → Family.Knowledge.Meaning
  | .none => Family.Knowledge.None.meaning
  | .boundN => Family.Knowledge.BoundN.meaning
  | .map => Family.Knowledge.Map.meaning
  | .sod => Family.Knowledge.Sod.meaning
  | .nDelta => Family.Knowledge.NDelta.meaning
  | .unknown => Family.Knowledge.Unknown.meaning
  | .known => Family.Knowledge.Known.meaning

/-- The meaning of a value of the axis `team`. -/
def teamOf : Team → Family.Team.Meaning
  | .any => Family.Team.Any.meaning
  | .kEqN => Family.Team.KEqN.meaning
  | .large => Family.Team.Large.meaning

/-- The meaning of a value of the axis `graphSize`. -/
def graphSizeOf : GraphSize → Family.GraphSize.Meaning
  | .countable => Family.GraphSize.Countable.meaning
  | .locallyFinite => Family.GraphSize.LocallyFinite.meaning
  | .finite => Family.GraphSize.Finite.meaning

/-- The meaning of a value of the axis `start`. -/
def startOf : Start → Family.Start.Meaning
  | .delay => Family.Start.Delay.meaning
  | .simultaneous => Family.Start.Simultaneous.meaning

/-- The goal of a goal record: the goal file of its family. -/
def goalOf (goal : GraphAgentGoal) : Family.Goal.Meaning :=
  match goal.family with
  | .dispersion => Family.Dispersion.Goal.meaning
  | .exploration => Family.Exploration.Goal.meaning
  | .blackHoleSearch => Family.BlackHoleSearch.Goal.meaning
  | .rendezvous => Family.Rendezvous.Goal.meaning
  | .bfsAgents => Family.BfsAgents.Goal.meaning
  | .collaborativeExploration => Family.CollaborativeExploration.Goal.meaning
  | .decontamination => Family.Decontamination.Goal.meaning
  | .dynamicExploration => Family.DynamicExploration.Goal.meaning
  | .gatheringGraphs => Family.GatheringGraphs.Goal.meaning
  | .leaderElectionAgents => Family.LeaderElectionAgents.Goal.meaning
  | .mdsAgents => Family.MdsAgents.Goal.meaning
  | .misAgents => Family.MisAgents.Goal.meaning
  | .mstAgents => Family.MstAgents.Goal.meaning
  | .subgraphCountingAgents => Family.SubgraphCountingAgents.Goal.meaning
  | .treasureHunt => Family.TreasureHunt.Goal.meaning

/-- Dispersion's grid variants use square grids; the oriented variants also
require a local straight-through rule. Other goals retain the topology axis. -/
def topologyOfAxes (shape : Topology) (family : GraphAgentFamily) (orientation : Orientation) :
    Model.Topology.Meaning :=
  let topology := topologyOf shape
  { topology with ok :=
      if family = .dispersion ∧ shape = .grid then
        match orientation with
        | .oriented => Model.Topology.SquareGridOriented.meaning.ok
        | .unoriented => Model.Topology.SquareGrid.meaning.ok
      else topology.ok }

/-- The **parts of an axes record and a goal**. -/
def partsOf (axes : GraphAgentAxes) (goal : GraphAgentGoal) : Parts where
  communication := communicationOf axes.communication
  timing := timingOf axes.timing
  ids := idsOf axes.ids
  faults := faultsOf axes.faults
  nodeMemory := nodeMemoryOf axes.nodeMemory
  nodeIds := nodeIdsOf axes.nodeIds
  topology := topologyOfAxes axes.topology goal.family axes.orientation
  initial := initialOf axes.initial
  direction := directionOf axes.direction
  count := countOf axes.count
  termination := terminationOf axes.termination
  knowledge := knowledgeOf axes.knowledge
  team := teamOf axes.team
  graphSize := graphSizeOf axes.graphSize
  start := startOf axes.start
  goal := goalOf goal

@[simp] theorem partsOf_communication (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).communication = communicationOf axes.communication := rfl
@[simp] theorem partsOf_timing (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).timing = timingOf axes.timing := rfl
@[simp] theorem partsOf_ids (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).ids = idsOf axes.ids := rfl
@[simp] theorem partsOf_faults (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).faults = faultsOf axes.faults := rfl
@[simp] theorem partsOf_nodeMemory (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).nodeMemory = nodeMemoryOf axes.nodeMemory := rfl
@[simp] theorem partsOf_nodeIds (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).nodeIds = nodeIdsOf axes.nodeIds := rfl
@[simp] theorem partsOf_topology (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).topology = topologyOfAxes axes.topology goal.family axes.orientation := rfl
@[simp] theorem partsOf_initial (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).initial = initialOf axes.initial := rfl
@[simp] theorem partsOf_direction (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).direction = directionOf axes.direction := rfl
@[simp] theorem partsOf_count (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).count = countOf axes.count := rfl
@[simp] theorem partsOf_termination (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).termination = terminationOf axes.termination := rfl
@[simp] theorem partsOf_knowledge (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).knowledge = knowledgeOf axes.knowledge := rfl
@[simp] theorem partsOf_team (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).team = teamOf axes.team := rfl
@[simp] theorem partsOf_graphSize (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).graphSize = graphSizeOf axes.graphSize := rfl
@[simp] theorem partsOf_start (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).start = startOf axes.start := rfl
@[simp] theorem partsOf_goal (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    (partsOf axes goal).goal = goalOf goal := rfl


/-! ## The facts of each value's meaning that name no legacy reading -/

theorem communicationOf_isNone (c : Communication) :
    (communicationOf c).isNone = (c = .none) := by cases c <;> rfl

/-- A `cond` on a flag known to be `false` is its second branch (hub task 362: the step a run of a
non-global variant follows in `Parts.usedRegs`). -/
theorem cond_of_false {b : Bool} (hb : b = false) {A B : Prop} (h : cond b A B) : B := by
  subst hb; exact h

/-- Its converse. -/
theorem cond_of_false' {b : Bool} (hb : b = false) {A B : Prop} (h : B) : cond b A B := by
  subst hb; exact h

/-- Only `global` reads the global view (hub task 362). -/
theorem communicationOf_glob (c : Communication) :
    (communicationOf c).glob = true ↔ c = .global := by
  cases c <;> simp [communicationOf, Model.Communication.None.meaning,
    Model.Communication.Local.meaning, Model.Communication.HHop.meaning,
    Model.Communication.Global.meaning]

/-- **Every non-global communication keeps the co-located view** (hub task 362). -/
theorem communicationOf_glob_false {c : Communication} (h : c ≠ .global) :
    (communicationOf c).glob = false := by
  cases c <;> first | rfl | exact absurd rfl h

/-- **The admitted runs of a non-global variant are the old ones** (hub task 362): with
`X.communication.glob = false` the faults constraint reads the co-located step. -/
theorem Parts.execOk_of_glob_false (X : Parts) (axes : GraphAgentAxes)
    (hX : X.communication.glob = false) {w : GraphAgentInstance} {p : GraphAgentProgram}
    {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)} :
    X.execOk axes w h e ↔
      X.faults.execOk axes.crashes X.ids.visible h e ∧
        (X.nodeMemory.isNone → ∀ t v, (e.adv t).board v = 0) ∧
        (X.start.isSimultaneous → e.sched 0 = Set.univ) ∧
        (X.goal.isBlackHole →
          ∀ t a, (e.conf t a).1.1 = w.blackHole →
            ∀ t' ≥ t, a ∉ e.sched t' ∧ e.conf t' a = e.conf t a) := by
  unfold Parts.execOk
  rw [hX]
  rfl

/-- **The admitted runs of a global variant follow the global step** (hub task 362). -/
theorem Parts.execOk_of_glob_true (X : Parts) (axes : GraphAgentAxes)
    (hX : X.communication.glob = true) {w : GraphAgentInstance} {p : GraphAgentProgram}
    {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)} :
    X.execOk axes w h e ↔
      X.faults.execOkG true axes.crashes X.ids.visible h e ∧
        (X.nodeMemory.isNone → ∀ t v, (e.adv t).board v = 0) ∧
        (X.start.isSimultaneous → e.sched 0 = Set.univ) ∧
        (X.goal.isBlackHole →
          ∀ t a, (e.conf t a).1.1 = w.blackHole →
            ∀ t' ≥ t, a ∉ e.sched t' ∧ e.conf t' a = e.conf t a) := by
  unfold Parts.execOk
  rw [hX]
  rfl

/-- The registers of a non-global variant are the old ones (hub task 362). -/
theorem Parts.usedRegs_of_glob_false (X : Parts) (axes : GraphAgentAxes)
    (hX : X.communication.glob = false) (w : GraphAgentInstance) (p : GraphAgentProgram) :
    X.usedRegs axes w p =
      {r | ∃ (h : p.agents = w.team)
          (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
          (t : ℕ) (i : Fin p.agents),
          X.timing.predicate (X.schedule e) ∧ e.conf 0 = X.initialConf w p h ∧
            X.execOk axes w h e ∧ (∀ s < t, e.FollowsStep s i) ∧
            X.memoryHorizon e t ∧ (e.conf t i).1.2.reg = r} := by
  unfold Parts.usedRegs
  rw [hX]
  rfl

theorem idsOf_admits (i : Graphs.Ids) {k : ℕ} (l : Fin k → ℕ) :
    (idsOf i).admits l = i.admits l := by cases i <;> rfl

theorem faultsOf_isNone (f : Common.Faults) : (faultsOf f).isNone = (f = .none) := by
  cases f <;> rfl

theorem nodeMemoryOf_isNone (m : NodeMemory) : (nodeMemoryOf m).isNone = (m = .none) := by
  cases m <;> rfl

theorem topologyOf_bipartite {α : Type} (t : Topology) (x y : α) :
    cond (topologyOf t).bipartite x y = if t = .bipartite then x else y := by cases t <;> rfl

theorem directionOf_isUndirected (d : Direction) :
    (directionOf d).isUndirected = (d = .undirected) := by cases d <;> rfl

theorem terminationOf_isPerpetual (t : Problems.Termination) :
    (terminationOf t).isPerpetual = (t = .perpetual) := by cases t <;> rfl

theorem terminationOf_goal (t : Problems.Termination) {V : Type} (w : ℕ → V) :
    (terminationOf t).goal w = t.goal w := by cases t <;> rfl

theorem knowledgeOf_isUnknown (k : Knowledge) : (knowledgeOf k).isUnknown = (k = .unknown) := by
  cases k <;> rfl

theorem startOf_isSimultaneous (s : Start) :
    (startOf s).isSimultaneous = (s = .simultaneous) := by cases s <;> rfl

theorem goalOf_live_false (goal : GraphAgentGoal) (h : goal.family ≠ .blackHoleSearch) :
    (goalOf goal).live = false := by
  obtain ⟨f, m⟩ := goal; cases f <;> first | rfl | exact absurd rfl h

theorem goalOf_isBlackHole (goal : GraphAgentGoal) :
    (goalOf goal).isBlackHole = (goal.family = .blackHoleSearch) := by
  obtain ⟨f, m⟩ := goal; cases f <;> rfl

theorem goalOf_isExploration (goal : GraphAgentGoal) :
    (goalOf goal).isExploration = (goal.family = .exploration) := by
  obtain ⟨f, m⟩ := goal; cases f <;> rfl

theorem goalOf_isRendezvous (goal : GraphAgentGoal) :
    (goalOf goal).isRendezvous = (goal.family = .rendezvous) := by
  obtain ⟨f, m⟩ := goal; cases f <;> rfl


/-! ## Facts over the parts used by the migrated proof files (task 90) -/

/-- The meaning of every value of the `graph-size` axis holds on every instance (the legacy
`graphSizeOk_of_finite`, over the parts). -/
theorem graphSizeOf_ok_all (s : GraphSize) (w : GraphAgentInstance) : (graphSizeOf s).ok w := by
  cases s <;>
    first
    | exact ComposeFacts.countable_ok w
    | exact ComposeFacts.locallyFinite_ok w
    | exact ComposeFacts.finite_ok w

/-- The graph-size meaning of the parts of an axes record holds on every instance (the legacy
`graphSizeOk_of_finite`, at the parts). -/
theorem partsOf_graphSize_ok (axes : GraphAgentAxes) (goal : GraphAgentGoal) (w : GraphAgentInstance) :
    (partsOf axes goal).graphSize.ok w :=
  graphSizeOf_ok_all axes.graphSize w

/-! ## The idle execution over the parts (the legacy `idleExecution` and its facts) -/

/-- **A fault-free run has no faulty agent** (the legacy `ExecOk_noFaults`, at the parts of the
axes). -/
theorem execOk_noFaults {axes : GraphAgentAxes} {goal : GraphAgentGoal}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (hf : axes.faults = .none) (hok : (partsOf axes goal).execOk axes w h e)
    (hc : (communicationOf axes.communication).glob = false := by decide) :
    Common.NoFaults e := by
  have h1 : (faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible h e :=
    ((Parts.execOk_of_glob_false (partsOf axes goal) axes hc).1 hok).1
  rw [hf] at h1
  exact h1

/-- **A fault-free run of a global variant follows the global step** (hub task 362). -/
theorem execOk_noFaults_global {axes : GraphAgentAxes} {goal : GraphAgentGoal}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (hf : axes.faults = .none) (hok : (partsOf axes goal).execOk axes w h e)
    (hc : (communicationOf axes.communication).glob = true) :
    Common.NoFaults (e.viewAs true) := by
  have h1 : (faultsOf axes.faults).execOkG true axes.crashes (idsOf axes.ids).visible h e :=
    ((Parts.execOk_of_glob_true (partsOf axes goal) axes hc).1 hok).1
  rw [hf] at h1
  exact h1

/-- **A silent program takes the same step in every view** (hub task 362): it does not read the
other agents, so the global view changes nothing for it. -/
theorem step_viewAs_of_silent {w : GraphAgentInstance} {p : GraphAgentProgram}
    (hp : p.Silent) (b : Bool) (A : Set (Fin p.agents)) (env : (graphAgentSystem w p).Adv)
    (c : Common.Configuration (graphAgentSystem w p) p.stateType) :
    Common.step (graphAgentSystemG b w p) (p.toAlgorithmG w b) A env c =
      Common.step (graphAgentSystem w p) (p.toAlgorithm w) A env c := by
  funext i
  by_cases hi : i ∈ A
  · unfold Common.step
    simp only [hi, ite_true]
    have h1 := hp w.D (c i).2 ((graphAgentSystemG b w p).look env (fun j => (c j).1) i)
    have h2 := hp w.D (c i).2 ((graphAgentSystem w p).look env (fun j => (c j).1) i)
    have hf : forgetOthers ((graphAgentSystemG b w p).look env (fun j => (c j).1) i) =
        forgetOthers ((graphAgentSystem w p).look env (fun j => (c j).1) i) := rfl
    have hc : (p.toAlgorithmG w b).compute (c i).2 ((graphAgentSystemG b w p).look env (fun j => (c j).1) i) =
        (p.toAlgorithm w).compute (c i).2 ((graphAgentSystem w p).look env (fun j => (c j).1) i) := by
      show p.computeFixed w.D _ _ = p.computeFixed w.D _ _
      simp only [GraphAgentProgram.computeFixed]
      rw [h1, h2, hf]
      rfl
    rw [hc]
    rfl
  · exact (Common.step_inactive _ _ _ _ _ hi).trans (Common.step_inactive _ _ _ _ _ hi).symm

/-- A run of a silent program follows the step of a view exactly when it follows the system's. -/
theorem viewAs_followsStep_of_silent {w : GraphAgentInstance} {p : GraphAgentProgram}
    (hp : p.Silent) (b : Bool)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) (t : ℕ)
    (i : Fin p.agents) : (e.viewAs b).FollowsStep t i ↔ e.FollowsStep t i := by
  unfold RelaxedExecution.FollowsStep
  rw [show (e.viewAs b).conf = e.conf from rfl]
  exact Iff.of_eq (congrArg (fun x => e.conf (t + 1) i = x i)
    (step_viewAs_of_silent hp b (e.sched t) (e.adv t) (e.conf t)))
/-- A run of a silent program is fault-free in a view exactly when it is fault-free. -/
theorem noFaults_viewAs_of_silent {w : GraphAgentInstance} {p : GraphAgentProgram}
    (hp : p.Silent) (b : Bool)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) :
    Common.NoFaults (e.viewAs b) ↔ Common.NoFaults e :=
  forall_congr' fun t => forall_congr' fun i => viewAs_followsStep_of_silent hp b e t i

/-- The **execution** of the idle program on the instance, from the initial configuration of the
parts (the legacy `idleExecution`, over the parts): the agents stand where the instance says for
ever, the rounds are fully synchronous, and the whiteboards are empty. -/
def Parts.idleExecution (X : Parts) (w : GraphAgentInstance) :
    Common.Execution (graphAgentSystem w (idleProgram w.team w.hteam))
      ((idleProgram w.team w.hteam).toAlgorithm w) :=
  let p := idleProgram w.team w.hteam
  let c : Common.Configuration (graphAgentSystem w p) p.stateType := X.initialConf w p rfl
  { conf := fun _ => c
    sched := fun _ => Set.univ
    adv := fun _ => ⟨fun _ => 0, ()⟩
    step_eq := by
      intro t
      funext i
      have hi : i ∈ (Set.univ : Set (Fin p.agents)) := Set.mem_univ i
      have hcomp : (p.toAlgorithm w).compute (c i).2
          ((graphAgentSystem w p).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i) =
          ((0 : Fin 1), (c i).1.2, (AgentAct.stay : AgentAct (Fin w.D))) := by
        simp only [GraphAgentProgram.toAlgorithm]
        rfl
      have hpos : (Common.step (graphAgentSystem w p) (p.toAlgorithm w) (Set.univ)
          ⟨fun _ => 0, ()⟩ c i).1.1 = (c i).1.1 := by
        refine (Common.step_active_position _ _ _ _ _ hi).trans ?_
        rw [hcomp]
        simp [graphAgentSystem, labelledAgentSystem]
      have hlight : (Common.step (graphAgentSystem w p) (p.toAlgorithm w) (Set.univ)
          ⟨fun _ => 0, ()⟩ c i).1.2 = (c i).1.2 := by
        refine (Common.step_active_light _ _ _ _ _ hi).trans ?_
        rw [hcomp]
      have hstate : (Common.step (graphAgentSystem w p) (p.toAlgorithm w) (Set.univ)
          ⟨fun _ => 0, ()⟩ c i).2 = (c i).2 := by
        refine (Common.step_active _ _ _ _ _ hi).trans ?_
        rw [hcomp]
        rfl
      have h : Common.step (graphAgentSystem w p) (p.toAlgorithm w) (Set.univ)
          ⟨fun _ => 0, ()⟩ c i = c i := by
        apply Prod.ext
        · apply Prod.ext
          · exact hpos
          · exact hlight
        · exact hstate
      exact h.symm }

/-- The agents of the idle execution never move (the legacy `idleExecution_trajectory`). -/
theorem Parts.idleExecution_trajectory (X : Parts) (w : GraphAgentInstance) (t : ℕ)
    (i : Fin w.team) : trajectory (X.idleExecution w).toRelaxed t i = w.start i := rfl

/-- The idle execution is **fully synchronous** (the legacy `idleExecution_isFSync`). -/
theorem Parts.idleExecution_isFSync (X : Parts) (w : GraphAgentInstance) :
    ExecUnder IsFSync (X.idleExecution w) := by
  intro t
  rfl

/-- The idle execution has **no faults** (the legacy `idleExecution_noFaults`). -/
theorem Parts.idleExecution_noFaults (X : Parts) (w : GraphAgentInstance) :
    MobilityMatters.Common.NoFaults (X.idleExecution w).toRelaxed := by
  intro t i
  exact congrFun ((X.idleExecution w).step_eq t) i

/-- The idle execution has no faults **in every view** (hub task 362): the idle program is silent,
so it also follows the step of the global view. -/
theorem Parts.idleExecution_noFaults_viewAs (X : Parts) (w : GraphAgentInstance) (b : Bool) :
    MobilityMatters.Common.NoFaults ((X.idleExecution w).toRelaxed.viewAs b) :=
  (noFaults_viewAs_of_silent (idleProgram_silent _ _) b _).2 (X.idleExecution_noFaults w)

/-- The **whiteboards** of the idle execution are empty (the legacy `idleExecution_boards`). -/
theorem Parts.idleExecution_boards (X : Parts) (w : GraphAgentInstance) (t : ℕ) (v : Fin w.n) :
    ((X.idleExecution w).adv t).board v = 0 := rfl

/-- **An idle agent never moves**, in every execution of the idle program (the legacy
`idle_position_const`, which reads no axis; restated here off the legacy engine). -/
theorem idle_position_const {w : GraphAgentInstance} {k : ℕ} {hk : 1 ≤ k}
    (e : Common.RelaxedExecution (graphAgentSystem w (idleProgram k hk))
      ((idleProgram k hk).toAlgorithm w)) (i : Fin k) (hf : ∀ t, e.FollowsStep t i)
    (t : ℕ) : (e.conf t i).1.1 = (e.conf 0 i).1.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    have hstep : e.conf (t + 1) i = _ := hf t
    rw [hstep]
    by_cases hi : i ∈ e.sched t
    · exact (Common.step_active_position _ _ _ _ _ hi).trans rfl
    · have h := Common.step_inactive (graphAgentSystem w (idleProgram k hk))
        ((idleProgram k hk).toAlgorithm w) (e.sched t) (e.adv t) (e.conf t) hi
      rw [h]


/-- **A program without a register has a bounded register** (the legacy
`regBoundedOn_of_not_usesReg`, over the parts). -/
theorem Parts.regBoundedOn_of_not_usesReg (X : Parts) (axes : GraphAgentAxes)
    (w : GraphAgentInstance) (p : GraphAgentProgram) (h : p.usesReg = false) :
    X.RegBoundedOn axes w p := by
  refine ⟨0, ?_⟩
  rintro _ ⟨r, -, rfl⟩
  exact (p.regBits_of_not_usesReg h r).le



/-! ## Parts-level counterparts of the legacy lemmas (task 90, round 2)

Each lemma below is the legacy lemma of `Assemble/GraphAgents.lean` or `Assemble/GraphAgentsTeam.lean`
named in its docstring, stated over the parts; the proofs are the legacy ones.  `RestateCheck.lean`
checks the readings against the legacy ones (`SplitCheck.*_eq`). -/

/-- The least time is at most every bound (the legacy `instanceTime_le`, `epochInstanceTime_le`,
for any bound). -/
theorem leastTime_le {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {B : a.program.agents = w.team → ℕ → Prop} (h : a.program.agents = w.team) (t : ℕ)
    (ht : B h t) : leastTime B ≤ t := by
  classical
  unfold leastTime
  rw [dite_eq_left h, dite_eq_left ⟨t, ht⟩]
  exact Nat.find_min' _ ht

/-- The least time is a bound when there is one (the legacy `instanceTime_spec`,
`epochInstanceTime_spec`, for any bound). -/
theorem leastTime_spec {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {B : a.program.agents = w.team → ℕ → Prop} (h : a.program.agents = w.team)
    (hex : ∃ t, B h t) : B h (leastTime B) := by
  classical
  unfold leastTime
  rw [dite_eq_left h, dite_eq_left hex]
  exact Nat.find_spec hex

/-- For tasks that do not use coverage-based memory, every round is measured (the legacy
`memoryHorizon_whole`). -/
theorem Parts.memoryHorizon_whole (X : Parts) {p : GraphAgentProgram} {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (h : ¬ X.coverage) (t : ℕ) : X.memoryHorizon e t :=
  fun hc => (h hc).elim

/-- **A program without a register uses no register bits** (the legacy `registerBits_eq_zero`;
`Parts.registerBits_of_not_usesReg`, `Parts.regBits_le_registerBits` and
`Parts.regBoundedOn_of_regBits_zero` are in `Assemble/GraphAgents/MemoryFacts.lean`). -/
theorem Parts.registerBits_eq_zero (X : Parts) (axes : GraphAgentAxes)
    (w : GraphAgentInstance) (p : GraphAgentProgram) (h : ∀ r, p.regBits r = 0) :
    X.registerBits axes w p = 0 := by
  unfold Parts.registerBits
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro _ ⟨r, -, rfl⟩
  exact (h r).le

/-- **With the label space `team` the labels are below the team** (the legacy
`InstanceOk.labels_lt_team`). -/
theorem Parts.instanceOk_labels_lt_team {X : Parts} {axes : GraphAgentAxes}
    {w : GraphAgentInstance} (h : X.instanceOk axes w) (hls : axes.labelSpace = .team) :
    ∀ i, w.labels i < w.team := by
  intro i
  have h3 := h.2.2.1 i
  have hb : LabelSpaceOk axes.labelSpace w := h.2.2.2.2.2.2.2.2.2.2.2
  rw [hls] at hb
  have : w.labelBound = 0 := Nat.le_zero.mp hb
  omega

/-! ### The team from the instance over the parts (the legacy `GraphAgentsTeam`) -/

/-- The **uniform algorithms** of the parts (the legacy `UniformGraphAlgorithm`): the index-free
programs that are silent under the communication meaning's guard. -/
abbrev Parts.UniformAlgo (X : Parts) := {u : GraphUniformProgram // X.uniformAdmissible u}

/-- The uniform program run by a team of `k` agents (the legacy `uniformRun`), as an algorithm of
the composed fixed-team model. -/
def Parts.uniformRun (X : Parts) {axes : GraphAgentAxes} {goal : GraphAgentGoal}
    {epochs : Bool} (u : X.UniformAlgo) (_ : Unit) (k : ℕ) :
    (compose axes goal epochs X).Algo :=
  ⟨u.1.runAlgorithm k, runProgram_silent u.1 u.2 k⟩

@[simp] theorem Parts.uniformRun_agents (X : Parts) {axes : GraphAgentAxes}
    {goal : GraphAgentGoal} {epochs : Bool} (u : X.UniformAlgo) (x : Unit) (k : ℕ) :
    (X.uniformRun (axes := axes) (goal := goal) (epochs := epochs) u x k).1.program.agents =
      max 1 k := rfl

/-- **The admitted instances of the composed uniform model** are the well-formed ones (the legacy
`assembleUniform_admits`). -/
@[simp] theorem composeU_admits (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) (u : X.UniformAlgo) (w : GraphAgentInstance) :
    (composeU axes goal epochs X).admits u w ↔ X.instanceOk axes w := by
  change (w.team = max 1 w.team ∧ X.instanceOk axes w) ↔ _
  rw [Nat.max_eq_right w.hteam]
  simp

/-- **The bits of a program in the counted model**, bounded by its bits in the uniform model plus
the bits of an identifier (the legacy `assembleTCounted_bits_le`). -/
theorem composeTCounted_bits_le (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) (u : (composeTCounted axes goal epochs X).Algo)
    (w : (composeTCounted axes goal epochs X).World) :
    (composeTCounted axes goal epochs X).bits u w ≤
      (composeU axes goal epochs X).bits u w + Nat.clog 2 (w : GraphAgentInstance).team :=
  Nat.add_le_add_left (labelCharge_le _ _) _

/-- The bits of an identifier are at most one more than `log₂ k` (the legacy
`clog_two_le_log2_succ`). -/
theorem clog_le_log2_succ (k : ℕ) : Nat.clog 2 k ≤ Nat.log2 k + 1 := by
  rw [Nat.log2_eq_log_two]
  apply Nat.clog_le_of_le_pow
  exact (Nat.lt_pow_succ_log_self (by norm_num) k).le

/-- The bits of an identifier are at most one more than `log₂ (k + D)` (the legacy
`clog_two_le_log2_add`). -/
theorem clog_le_log2_add (k D : ℕ) : Nat.clog 2 k ≤ Nat.log2 (k + D) + 1 := by
  refine (clog_le_log2_succ k).trans ?_
  have : Nat.log2 k ≤ Nat.log2 (k + D) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  omega

/-- On each instance the composed uniform model is the program run at the instance's team (the
legacy `uniform_run_transfer`). -/
theorem composeU_run_transfer (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts)
    (u : X.UniformAlgo) (w : GraphAgentInstance) :
    ((composeU axes goal false X).admits u w ↔
      (compose axes goal false X).admits (X.uniformRun u () w.team) w) ∧
    ((composeU axes goal false X).Solves u w ↔
      (compose axes goal false X).Solves (X.uniformRun u () w.team) w) ∧
    (composeU axes goal false X).time u w =
      (compose axes goal false X).time (X.uniformRun u () w.team) w ∧
    ((composeU axes goal false X).timeBounded u w ↔
      (compose axes goal false X).timeBounded (X.uniformRun u () w.team) w) ∧
    (composeU axes goal false X).bits u w =
      (compose axes goal false X).bits (X.uniformRun u () w.team) w ∧
    (composeU axes goal false X).coloursAt u w =
      (compose axes goal false X).colours (X.uniformRun u () w.team) :=
  ⟨Iff.rfl, Iff.rfl, rfl, Iff.rfl, rfl, rfl⟩

/-- **The activation counter** (the legacy `activationCounter`, a copy): it stays, and adds one to
its register in every activation. -/
def activationCounterProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (0 : ℕ)⟩
  compute := fun _ s v => (s, { v.own with reg := v.own.reg + 1 }, .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The counter reads no other agent: it is admissible for all parts (the legacy
`activationCounter_admissible`). -/
theorem activationCounterProgram_admissible (X : Parts) :
    X.uniformAdmissible activationCounterProgram :=
  fun _ _ _ _ => rfl


end

end MobilityMatters.Assemble.GraphAgents.Compose
