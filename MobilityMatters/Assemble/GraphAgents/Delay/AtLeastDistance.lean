module

public import MobilityMatters.Assemble.GraphAgents.Delay

@[expose] public section

/-!
# The delayed rendezvous readings over the runs whose delay is at least the initial distance
(task #48, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #48 (2/3), entry 6, 15 Nov 2026).  `composeDelayAnonFar` is
`composeDelayAnon` (`Assemble/GraphAgents/Delay.lean`) with every reading restricted to the runs
whose delay `execDelay e` is **at least the initial distance** `d`
(`GraphAgentsArbitraryLabels.startDistance w`): the task, the time bound (hence the time) and the
memory (the memory contents and the registers) alike.  It sets `startDistance` to that distance
(as `composeArbitrary` does); `composeDelayAnon` sets none, so its `startDistance` is the default
`0`.  Every other field is that of `compose`, as in `composeDelayAnon`, and the time is still
counted from the start of the later agent.  Nothing existing changes.

Why ([Pelc2019Time], arXiv): over **every** delay, including `0`, no algorithm meets from two
symmetric start nodes, so every lower bound on `composeDelayAnon` is vacuous there (defect F3 of
the contract).  By Definition 3.1 (PDF p.5 = printed p.4) `Shrink(u, v) ≤ dist(u, v)` (the empty
port sequence), so by Corollary 3.1 (PDF p.9 = printed p.8) every space-time initial configuration
with delay `δ ≥ d` is feasible, and Algorithm UniversalRV (Theorem 3.1) meets on all of them.  The
space-time initial configurations `[(r, v), D]` of Theorem 4.1 (PDF p.11 = printed p.10) have delay
`D` equal to the distance `D` of `v ∈ Z` from `r`, so they are runs of this reading.

| reading | Lean | status |
|---|---|---|
| the task over the runs with delay `≥ d` | `Parts.taskDFar` | DEFINED |
| the time bound and the time over them | `Parts.TimeBoundDFar`, `Parts.instanceTimeDFar` | DEFINED |
| the memory over them | `Parts.usedMemoryDFar`, `Parts.registerBitsDFar`, `Parts.instanceBitsDFar` | DEFINED |
| the model | `composeDelayAnonFar` | DEFINED |
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Formalization MobilityMatters.Schedule MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgentsDelay
noncomputable section

/-- The registers the agents hold, over the delayed runs whose delay is at least the initial
distance. -/
def Parts.usedRegsDFar (X : Parts) (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (p : GraphAgentProgram) : Set p.Reg :=
  {r | ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      IsDelayedFSync (X.schedule e) ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧ GraphAgentsArbitraryLabels.startDistance w ≤ execDelay e ∧
        (∀ s < t, cond X.communication.glob ((e.viewAs true).FollowsStep s i) (e.FollowsStep s i)) ∧
        X.memoryHorizon e t ∧ (e.conf t i).1.2.reg = r}

/-- The register is bounded over the delayed runs whose delay is at least the initial distance. -/
def Parts.RegBoundedOnDFar (X : Parts) (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (p : GraphAgentProgram) : Prop :=
  BddAbove (p.regBits '' X.usedRegsDFar axes w p)

/-- **The task, over the delayed runs whose delay is at least the initial distance.** -/
def Parts.taskDFar (X : Parts) (axes : GraphAgentAxes)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (read : GraphAgentExecution a w → Prop) : Prop :=
  a.program.agents = w.team ∧
    ((X.communication.isNone → a.program.Silent) ∧ X.RegBoundedOnDFar axes w a.program) ∧
    (X.goal.isExploration → w.team = 1) ∧
    (X.goal.isRendezvous → w.team = 2) ∧
    ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
      IsDelayedFSync e.sched →
        e.conf 0 = X.initialConf w a.program h →
        X.execOk axes w h e →
        GraphAgentsArbitraryLabels.startDistance w ≤ execDelay e →
        read e

/-- **The uniform bound on the time, over the delayed runs whose delay is at least the initial
distance**, from the start of the later agent. -/
def Parts.TimeBoundDFar (X : Parts) (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (h : a.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : GraphAgentExecution a w),
    IsDelayedFSync e.sched →
    e.conf 0 = X.initialConf w a.program h →
    X.execOk axes w h e →
    GraphAgentsArbitraryLabels.startDistance w ≤ execDelay e →
    ∃ r ≤ execDelay e + t, X.holdsAt e r

/-- **The time**: the least uniform bound over the delayed runs whose delay is at least the
initial distance. -/
noncomputable def Parts.instanceTimeDFar (X : Parts) (axes : GraphAgentAxes)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) : ℕ := by
  classical
  exact
    if h : a.program.agents = w.team then
      if h2 : ∃ t : ℕ, X.TimeBoundDFar axes a w h t then Nat.find h2 else 0
      else 0

/-- The memory contents the agents take, over the delayed runs whose delay is at least the initial
distance. -/
noncomputable def Parts.usedMemoryDFar (X : Parts) (axes : GraphAgentAxes)
    (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Finset (Fin p.states × Fin p.dataStates × Option (Fin w.D)) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      IsDelayedFSync e.sched ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧ GraphAgentsArbitraryLabels.startDistance w ≤ execDelay e ∧
        X.memoryHorizon e t ∧
        ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) = x

/-- The register bits, over the delayed runs whose delay is at least the initial distance. -/
noncomputable def Parts.registerBitsDFar (X : Parts) (axes : GraphAgentAxes)
    (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  sSup (p.regBits '' X.usedRegsDFar axes w p)

/-- The memory measure, over the delayed runs whose delay is at least the initial distance. -/
noncomputable def Parts.instanceBitsDFar (X : Parts) (axes : GraphAgentAxes)
    (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  X.knowledge.control (programBits p) (X.usedMemoryDFar axes w p).card +
    X.registerBitsDFar axes w p

/-- **The anonymous delayed model over the runs whose delay is at least the initial distance**:
`composeDelayAnon` with the task, the time and the memory read on those runs only, and the initial
distance `startDistance` of `GraphAgentsArbitraryLabels`. -/
def composeDelayAnonFar (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) : Model :=
  { compose axes goal false X with
    goal := fun alg w => X.taskDFar axes alg.1 w (fun e => X.read alg.1 w e)
    Solves := fun alg w => X.taskDFar axes alg.1 w (fun e => X.read alg.1 w e)
    bits := fun alg w => X.instanceBitsDFar axes w alg.1.program
    time := fun alg w => X.instanceTimeDFar axes alg.1 w
    timeBounded := fun alg w =>
      ∃ h : alg.1.program.agents = w.team, ∃ t, X.TimeBoundDFar axes alg.1 w h t
    startDistance := GraphAgentsArbitraryLabels.startDistance }

end
end MobilityMatters.Assemble.GraphAgents.Compose
