module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal

@[expose] public section

/-!
# The assembler of the model "mobile agents on graphs", composed from the parts (13 Nov 2026)

The split of the graph-agent engine by assumption (`ownscratch/assumption-split-agents/`).  A
variant's model is built from

* the **core** (`Assemble/GraphAgents/Core.lean`): the instances, the programs, the system, the
  algorithms and their executions.  Unlike the plane, the type layer of the agents **reads no
  axis**: the model's algorithms are a subtype of the core's, cut out by a reading (the
  communication);
* the **parts** (`Parts`): one meaning per axis the engine reads -- ten of the model class
  (communication, timing, ids, faults, node memory, node ids, topology, initial, direction, count)
  and five of the families (termination, knowledge, team, graph size, start) -- and the goal of
  the family;
* two **routing fields** of the axes record, read as they are: the fault budget `crashes` (a
  parameter of the variant) and the label space `labelSpace` (the generator's reviewed table), and
  the flag `epochs` of the builders (time in epochs under the `async` timing).

`modelOf` builds the model from **readings** (`Readings`: the admissible programs, the well-formed
instances, the task, the bits, the time and its bound) and matches on no value.  The readings of the
parts (`Parts.readings`) copy the old engine's definitions in its order and nesting, each axis
reading replaced by the meaning of that axis (a guard by the guard of the meaning, a `match` on a
value by the meaning's field), so that the old `assemble` is `modelOf` at its own readings (**by
`rfl`**) and equal to `compose` at the parts of its axes, for every axes record and goal
(`SplitCheck.lean`).
-/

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

/-- The **parts** of a variant: one meaning per axis the engine reads, and the goal of the family. -/
structure Parts where
  communication : Model.Communication.Meaning
  timing : Model.Timing.Meaning
  ids : Model.Ids.Meaning
  faults : Model.Faults.Meaning
  nodeMemory : Model.NodeMemory.Meaning
  nodeIds : Model.NodeIds.Meaning
  topology : Model.Topology.Meaning
  initial : Model.Initial.Meaning
  direction : Model.Direction.Meaning
  count : Model.Count.Meaning
  termination : Family.Termination.Meaning
  knowledge : Family.Knowledge.Meaning
  team : Family.Team.Meaning
  graphSize : Family.GraphSize.Meaning
  start : Family.Start.Meaning
  goal : Family.Goal.Meaning

/-- The **readings** of a variant: what the model states. -/
structure Readings where
  /-- the programs the model admits -/
  admissible : GraphAgentProgram → Prop
  /-- the well-formed instances -/
  instanceOk : GraphAgentInstance → Prop
  /-- the task: the algorithm solves the instance -/
  task : GraphAgentAlgorithm → GraphAgentInstance → Prop
  /-- the memory, in bits -/
  bits : GraphAgentInstance → GraphAgentProgram → ℕ
  /-- the time -/
  time : GraphAgentAlgorithm → GraphAgentInstance → ℕ
  /-- the time is a uniform bound -/
  timeBounded : GraphAgentAlgorithm → GraphAgentInstance → Prop

/-- The **model of the readings**.  It matches on no value. -/
def modelOf (axes : GraphAgentAxes) (goal : GraphAgentGoal) (R : Readings) : Model where
  assumptions := axesToAssumptions axes goal
  World := GraphAgentInstance
  Algo := { a : GraphAgentAlgorithm // R.admissible a.program }
  goal alg w := R.task alg.1 w
  Solves alg w := R.task alg.1 w
  team w := w.team
  size w := instanceSize w
  edges w := instanceEdges w
  degree w := w.D
  diameter w := graphDiameter w.H
  agents alg := alg.1.program.agents
  teamAt _ w := w.team
  colours alg := alg.1.program.dataStates
  bits alg w := R.bits w alg.1.program
  time alg w := R.time alg.1 w
  admits alg w := w.team = alg.1.program.agents ∧ R.instanceOk w
  timeBounded alg w := R.timeBounded alg.1 w

/-- The model of the readings carries the assumptions of the variant. -/
theorem modelOf_assumptions (axes : GraphAgentAxes) (goal : GraphAgentGoal) (R : Readings) :
    (modelOf axes goal R).assumptions = axesToAssumptions axes goal := rfl

/-! ## A generic measure -/

/-- The **least uniform bound** `t` with `B h t`, `0` when there is none (the shape of the old
`instanceTime`, `bhInstanceTime`, `epochInstanceTime`). -/
def leastTime {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (B : a.program.agents = w.team → ℕ → Prop) : ℕ := by
  classical
  exact
    if h : a.program.agents = w.team then
      if h2 : ∃ t : ℕ, B h t then Nat.find h2 else 0
      else 0

/-! ## The readings of the parts (the old definitions, each axis reading replaced by its meaning) -/

variable (X : Parts) (axes : GraphAgentAxes)

/-- The initial configuration (the old `initialConf`): the label is the ids meaning's. -/
def Parts.initialConf (w : GraphAgentInstance) (p : GraphAgentProgram) (h : p.agents = w.team) :
    Common.Configuration (graphAgentSystem w p) p.stateType :=
  fun i =>
    let m := p.initLight w.D
    ((w.start (Fin.cast h i), ⟨m.mem, X.ids.visible w (Fin.cast h i), m.reg⟩), p.init)

/-- The admitted runs (the old `ExecOk`): the faults meaning with the budget and the labels, the
node-memory guard, the start guard, the black-hole guard of the goal.  Under global communication
(`X.communication.glob`, hub task 362) the faults constraint reads the agents' step in the global
view (`execOkG true`); otherwise it is the old one (`Parts.execOk_of_glob_false`). -/
def Parts.execOk (w : GraphAgentInstance) {p : GraphAgentProgram} (h : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) : Prop :=
  cond X.communication.glob (X.faults.execOkG true axes.crashes X.ids.visible h e)
    (X.faults.execOk axes.crashes X.ids.visible h e) ∧
    (X.nodeMemory.isNone → ∀ t v, (e.adv t).board v = 0) ∧
    (X.start.isSimultaneous → e.sched 0 = Set.univ) ∧
    (X.goal.isBlackHole →
      ∀ t a, (e.conf t a).1.1 = w.blackHole →
        ∀ t' ≥ t, a ∉ e.sched t' ∧ e.conf t' a = e.conf t a)

/-- The well-formed instances (the old `InstanceOk`, with the old `GoodCountOk` inline). -/
def Parts.instanceOk (w : GraphAgentInstance) : Prop :=
  letI := w.hAdj
  X.count.ok w.team w.n ∧
    X.ids.admits w.labels ∧
    (∀ i, w.labels i < w.team + w.labelBound) ∧
    (1 ≤ w.goodCount ∧ w.goodCount ≤ w.team ∧
      (X.faults.isNone → w.goodCount = w.team)) ∧
    X.initial.ok w.start ∧
    X.topology.ok w ∧
    (X.topology.connected → w.H.Connected) ∧
    (X.direction.isUndirected → ∀ u v, w.H.Adj u v → w.H.Adj v u) ∧
    X.team.ok w.team w.n ∧
    X.graphSize.ok w ∧
    X.nodeIds.ok w ∧
    LabelSpaceOk axes.labelSpace w

/-- The schedule a run is read on (the old `taskSchedule`). -/
def Parts.schedule {p : GraphAgentProgram} {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) :
    RoundSchedule (Fin p.agents) :=
  cond X.goal.live (bhSchedule e) e.sched

/-- The memory is measured until coverage (the old `coverageMemory`). -/
def Parts.coverage : Prop :=
  X.goal.isExploration ∧ X.termination.isPerpetual

/-- The measured prefix (the old `memoryHorizon`). -/
def Parts.memoryHorizon {p : GraphAgentProgram} {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) (t : ℕ) : Prop :=
  X.coverage → ∀ s < t,
    ¬ Problems.CoversBy (fun u => (e.conf u ⟨0, by have := p.hagents; omega⟩).1.1) s

/-- The registers the agents hold (the old `usedRegs`); the agent follows the step of the view of
the communication (hub task 362). -/
def Parts.usedRegs (w : GraphAgentInstance) (p : GraphAgentProgram) : Set p.Reg :=
  {r | ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      X.timing.predicate (X.schedule e) ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧
        (∀ s < t, cond X.communication.glob ((e.viewAs true).FollowsStep s i) (e.FollowsStep s i)) ∧
        X.memoryHorizon e t ∧ (e.conf t i).1.2.reg = r}

/-- The register is bounded on the instance (the old `RegBoundedOn`). -/
def Parts.RegBoundedOn (w : GraphAgentInstance) (p : GraphAgentProgram) : Prop :=
  BddAbove (p.regBits '' X.usedRegs axes w p)

/-- The task (the old `graphTask`). -/
def Parts.graphTask (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (read : GraphAgentExecution a w → Prop) : Prop :=
  a.program.agents = w.team ∧
    ((X.communication.isNone → a.program.Silent) ∧ X.RegBoundedOn axes w a.program) ∧
    (X.goal.isExploration → w.team = 1) ∧
    (X.goal.isRendezvous → w.team = 2) ∧
    ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
      X.timing.predicate e.sched →
        e.conf 0 = X.initialConf w a.program h →
        X.execOk axes w h e →
        read e

/-- The task on the live schedule (the old `bhTask`). -/
def Parts.bhTask (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (read : GraphAgentExecution a w → Prop) : Prop :=
  a.program.agents = w.team ∧
    ((X.communication.isNone → a.program.Silent) ∧ X.RegBoundedOn axes w a.program) ∧
    ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
      X.timing.predicate (bhSchedule e) →
        e.conf 0 = X.initialConf w a.program h →
        X.execOk axes w h e →
        read e

/-- The goal in a round (the old `GraphAgentGoal.holdsAt`). -/
def Parts.holdsAt {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (t : ℕ) : Prop :=
  X.goal.holdsAt X.termination X.knowledge X.topology e t

/-- The goal on a run (what the task reads). -/
def Parts.read (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (e : GraphAgentExecution a w) :
    Prop :=
  X.goal.read X.termination X.knowledge X.topology a w e

/-- A uniform time bound (the old `TimeBound`). -/
def Parts.TimeBound (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : a.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : GraphAgentExecution a w),
    X.timing.predicate e.sched →
    e.conf 0 = X.initialConf w a.program h →
    X.execOk axes w h e →
    ∃ r ≤ execDelay e + t, X.holdsAt e r

/-- A uniform time bound on the live schedule (the old `BHTimeBound`). -/
def Parts.BHTimeBound (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : a.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : GraphAgentExecution a w),
    X.timing.predicate (bhSchedule e) →
    e.conf 0 = X.initialConf w a.program h →
    X.execOk axes w h e →
    ∃ r ≤ execDelay e + t, X.holdsAt e r

/-- A time bound in epochs (the old `EpochTimeBound`). -/
def Parts.EpochTimeBound (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : a.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : GraphAgentExecution a w),
    X.timing.predicate e.sched →
    e.conf 0 = X.initialConf w a.program h →
    X.execOk axes w h e →
    ∀ r, EpochsBy e.sched t r → ∃ r' ≤ r, X.holdsAt e r'

/-- The memory contents the agents take (the old `usedMemory`). -/
def Parts.usedMemory (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Finset (Fin p.states × Fin p.dataStates × Option (Fin w.D)) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      X.timing.predicate e.sched ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧ X.memoryHorizon e t ∧
        ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) = x

/-- The register bits (the old `registerBits`). -/
def Parts.registerBits (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  sSup (p.regBits '' X.usedRegs axes w p)

/-- The memory in bits (the old `instanceBits`): the knowledge meaning's control bits and the
register bits. -/
def Parts.instanceBits (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  X.knowledge.control (programBits p) (X.usedMemory axes w p).card + X.registerBits axes w p

/-- The **readings of the parts**, in the old engine's order and nesting. -/
def Parts.readings (goal : GraphAgentGoal) (epochs : Bool) : Readings where
  admissible p := X.communication.isNone → p.Silent
  instanceOk w := X.instanceOk axes w
  task a w := cond X.goal.live (X.bhTask axes a w (fun e => X.read a w e))
    (X.graphTask axes a w (fun e => X.read a w e))
  bits w p := X.instanceBits axes w p
  time a w := cond X.goal.live (leastTime (X.BHTimeBound axes a w))
    (if epochs then leastTime (X.EpochTimeBound axes a w) else leastTime (X.TimeBound axes a w))
  timeBounded a w := cond X.goal.live
    (∃ h : a.program.agents = w.team, ∃ t, X.BHTimeBound axes a w h t)
    (if epochs then ∃ h : a.program.agents = w.team, ∃ t, X.EpochTimeBound axes a w h t
      else ∃ h : a.program.agents = w.team, ∃ t, X.TimeBound axes a w h t)

/-- The **composed model** of a variant: the model of the readings of its parts. -/
def compose (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) : Model :=
  modelOf axes goal (X.readings axes goal epochs)

/-- The composed model carries the assumptions of the variant. -/
theorem compose_assumptions (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) : (compose axes goal epochs X).assumptions = axesToAssumptions axes goal := rfl


/-! ## The team from the instance (the old `assembleUniform`, `assembleT`, `assembleTCounted`,
`assembleTSpace` of `Assemble/GraphAgentsTeam.lean`)

One index-free program (`GraphUniformProgram`, in the core), run by the team
of the instance.  `modelOfU` does it for any readings and any admissibility of the uniform programs
that the runs inherit; `composeU` for the readings of the parts, where a uniform program is
admissible under the communication meaning's guard.  The `bound-n` branch (`composeT`) is selected by
the knowledge meaning (`knowsBound`). -/

/-- **A run of a silent uniform program is silent** (the old `GraphUniformProgram.run_admissible`,
for any guard). -/
theorem runProgram_silent {g : Prop} (u : GraphUniformProgram) (hu : g → u.Silent) (k : ℕ) :
    g → (u.runProgram k).Silent := by
  intro hc D s v
  dsimp [GraphUniformProgram.runProgram] at s v ⊢
  change u.compute D s (collapseView v) = u.compute D s (collapseView (forgetOthers v))
  rw [collapseView_forgetOthers]
  exact hu hc D s (collapseView v)

/-- The **model of the readings with the team in the instance**: the uniform programs admitted by
`uadm`, run by the team of the instance (the old `assembleUniform`). -/
def modelOfU (axes : GraphAgentAxes) (goal : GraphAgentGoal) (R : Readings)
    (uadm : GraphUniformProgram → Prop)
    (hrun : ∀ (u : GraphUniformProgram) (k : ℕ), uadm u → R.admissible (u.runProgram k)) : Model :=
  (modelOf axes goal R).teamFromInstance { u : GraphUniformProgram // uadm u }
    (MobilityMatters.Formalization.Knowledge.nothing _)
    (fun u _ k => ⟨u.1.runAlgorithm k, hrun u.1 k u.2⟩)

/-- A uniform program is **admissible** for the parts: it is silent under the communication
meaning's guard. -/
def Parts.uniformAdmissible (X : Parts) (u : GraphUniformProgram) : Prop :=
  X.communication.isNone → u.Silent

/-- The **composed model with the team in the instance** (the old `assembleUniform`). -/
def composeU (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) : Model :=
  modelOfU axes goal (X.readings axes goal epochs) X.uniformAdmissible
    (fun u k hu => runProgram_silent u hu k)

/-- The **composed model of the team builder** (the old `assembleT`): with a known bound on the size
(the knowledge meaning's `knowsBound`), the family `N ↦ A_N` of uniform programs. -/
def composeT (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) : Model :=
  cond X.knowledge.knowsBound
    { withBoundFixed (composeU axes goal epochs X) with
      teamAt := fun _ w => w.1.team
      coloursAt := fun a w => (composeU axes goal epochs X).coloursAt (a.1 w.2) w.1 }
    (composeU axes goal epochs X)

/-- The composed model with **counted identifiers** (the old `assembleTCounted`). -/
def composeTCounted (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    Model :=
  { composeU axes goal epochs X with
    bits := fun u w => (composeU axes goal epochs X).bits u w + labelCharge u.1 w }

/-- The composed model with the identifier of the **label space** counted (the old
`assembleTSpace`; the label space is a routing field of the axes record). -/
def composeTSpace (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    Model :=
  { composeU axes goal epochs X with
    bits := fun u w => (composeU axes goal epochs X).bits u w + labelCharge' axes.labelSpace w }

/-- The composed model with a **known bound on the size** (the old `assembleKnown` of
`Assemble/GraphAgents.lean`; Stage C2, 13 Nov 2026): with the knowledge meaning's `knowsBound`, the
family `N ↦ A_N` (`withBoundFixed`, which the old `withBound` is), else `compose`. -/
def composeKnown (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    Model :=
  cond X.knowledge.knowsBound (withBoundFixed (compose axes goal epochs X)) (compose axes goal epochs X)

/-! ### The team belongs to the instance (Stage C1, 13 Nov 2026: the `model_<v>_teamAt` theorems of
the composed variants; the old `assembleT_teamAt`, `assembleTCounted_teamAt` over the parts) -/

/-- The team of the composed model with the team in the instance is the instance's team: `teamAt`
agrees with `team` for every algorithm and world, by `rfl`. -/
theorem composeU_teamAt (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts)
    (u : (composeU axes goal epochs X).Algo) (w : (composeU axes goal epochs X).World) :
    (composeU axes goal epochs X).teamAt u w = (composeU axes goal epochs X).team w := rfl

/-- The team of the team builder `composeT` is the instance's team, `teamAt u w = team w`, in both
branches of the knowledge meaning's `knowsBound` (the plain `composeU`, and the `withBoundFixed`
variant whose `teamAt` is the team of the instance).  Used by the `model_<v>_teamAt` theorems of
the variants built on `composeT` (for example in `DormantStart` and the survey model files). -/
theorem composeT_teamAt (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts)
    (u : (composeT axes goal epochs X).Algo) (w : (composeT axes goal epochs X).World) :
    (composeT axes goal epochs X).teamAt u w = (composeT axes goal epochs X).team w := by
  revert u w
  let P : Model → Prop := fun M => ∀ u w, M.teamAt u w = M.team w
  change P (composeT axes goal epochs X)
  unfold composeT
  generalize X.knowledge.knowsBound = b
  cases b <;> dsimp only [P, cond] <;> intros <;> rfl

/-- The team of the model with counted identifiers is the instance's team: only `bits` differs from
`composeU`, so `teamAt u w = team w` holds by `rfl`. -/
theorem composeTCounted_teamAt (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) (u : (composeTCounted axes goal epochs X).Algo)
    (w : (composeTCounted axes goal epochs X).World) :
    (composeTCounted axes goal epochs X).teamAt u w = (composeTCounted axes goal epochs X).team w :=
  rfl

/-- The team of the model with the label space counted is the instance's team: only `bits` differs
from `composeU`, so `teamAt u w = team w` holds by `rfl`. -/
theorem composeTSpace_teamAt (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) (u : (composeTSpace axes goal epochs X).Algo)
    (w : (composeTSpace axes goal epochs X).World) :
    (composeTSpace axes goal epochs X).teamAt u w = (composeTSpace axes goal epochs X).team w :=
  rfl

end

end MobilityMatters.Assemble.GraphAgents.Compose
