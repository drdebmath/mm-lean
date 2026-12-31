module

public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabels
public import MobilityMatters.Assemble.GraphAgents.DelayCore

@[expose] public section

/-! The delayed rendezvous readings over assumption parts. Initial configurations, admissible executions, goals and memory readings come from the parts; the delayed schedule and later-start time convention are unchanged. Limit (L1): `composeDelay` and `composeDelayAnon` have closed per-variant equalities with the legacy builders only (`SplitCheckVariants.lean`); no general equality for every parts record and goal is proved. -/

namespace MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Formalization MobilityMatters.Schedule MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgentsDelay
noncomputable section


/-- The registers the agents hold over the delayed runs: the values `(e.conf t i).1.2.reg` reached by some agent `i` in some round `t` of a run `e` of the program on `w`. The run has a delayed synchronous schedule (`IsDelayedFSync`) on the schedule `X.schedule e`, starts from `X.initialConf`, satisfies `X.execOk`, follows the step of the view (`viewAs true` under global communication) in every earlier round, and `t` lies in the measured prefix `X.memoryHorizon`. The delayed counterpart of `Parts.usedRegs`. -/
def Parts.usedRegsD (X : Parts) (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (p : GraphAgentProgram) : Set p.Reg :=
  {r | ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      IsDelayedFSync (X.schedule e) ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧
        (∀ s < t, cond X.communication.glob ((e.viewAs true).FollowsStep s i) (e.FollowsStep s i)) ∧
        X.memoryHorizon e t ∧ (e.conf t i).1.2.reg = r}

/-- The register is bounded over the delayed runs. -/
def Parts.RegBoundedOnD (X : Parts) (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (p : GraphAgentProgram) : Prop :=
  BddAbove (p.regBits '' X.usedRegsD axes w p)

/-- **The task, over the delayed runs.** -/
def Parts.taskD (X : Parts) (axes : GraphAgentAxes)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (read : GraphAgentExecution a w → Prop) : Prop :=
  a.program.agents = w.team ∧
    ((X.communication.isNone → a.program.Silent) ∧ X.RegBoundedOnD axes w a.program) ∧
    (X.goal.isExploration → w.team = 1) ∧
    (X.goal.isRendezvous → w.team = 2) ∧
    ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
      IsDelayedFSync e.sched →
        e.conf 0 = X.initialConf w a.program h →
        X.execOk axes w h e →
        read e

/-- **The uniform bound on the time, over the delayed runs**, from the start of the later
agent. -/
def Parts.TimeBoundD (X : Parts) (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (h : a.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : GraphAgentExecution a w),
    IsDelayedFSync e.sched →
    e.conf 0 = X.initialConf w a.program h →
    X.execOk axes w h e →
    ∃ r ≤ execDelay e + t, X.holdsAt e r

/-- **The time**: the least uniform bound over the delayed runs. -/
noncomputable def Parts.instanceTimeD (X : Parts) (axes : GraphAgentAxes)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) : ℕ := by
  classical
  exact
    if h : a.program.agents = w.team then
      if h2 : ∃ t : ℕ, X.TimeBoundD axes a w h t then Nat.find h2 else 0
      else 0

/-- The memory contents the agents take, over the delayed runs. -/
noncomputable def Parts.usedMemoryD (X : Parts) (axes : GraphAgentAxes)
    (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Finset (Fin p.states × Fin p.dataStates × Option (Fin w.D)) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      IsDelayedFSync e.sched ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧ X.memoryHorizon e t ∧
        ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) = x

/-- The register bits, over the delayed runs. -/
noncomputable def Parts.registerBitsD (X : Parts) (axes : GraphAgentAxes)
    (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  sSup (p.regBits '' X.usedRegsD axes w p)

/-- The memory measure, over the delayed runs. -/
noncomputable def Parts.instanceBitsD (X : Parts) (axes : GraphAgentAxes)
    (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  X.knowledge.control (programBits p) (X.usedMemoryD axes w p).card + X.registerBitsD axes w p

/-- The **delayed rendezvous model over arbitrary positive labels**: `composeArbitrary axes goal false X` with the task, solving relation, memory (`instanceBitsD`), time (`instanceTimeD`) and time-boundedness (`TimeBoundD`) read over the delayed runs instead. The instance predicate, labels and distances are those of `composeArbitrary`. -/
def composeDelay (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) : Model :=
  { composeArbitrary axes goal false X with
    goal := fun alg w => X.taskD axes alg.1 w (fun e => X.read alg.1 w e)
    Solves := fun alg w => X.taskD axes alg.1 w (fun e => X.read alg.1 w e)
    bits := fun alg w => X.instanceBitsD axes w alg.1.program
    time := fun alg w => X.instanceTimeD axes alg.1 w
    timeBounded := fun alg w => ∃ h : alg.1.program.agents = w.team, ∃ t, X.TimeBoundD axes alg.1 w h t }

/-- The **delayed rendezvous model of `compose`**: as `composeDelay`, but built on `compose axes goal false X` rather than `composeArbitrary`, so it keeps the instance predicate and label bounds of `compose`. The task, solving relation, memory, time and time-boundedness are read over the delayed runs (`taskD`, `instanceBitsD`, `instanceTimeD`, `TimeBoundD`). -/
def composeDelayAnon (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) : Model :=
  { compose axes goal false X with
    goal := fun alg w => X.taskD axes alg.1 w (fun e => X.read alg.1 w e)
    Solves := fun alg w => X.taskD axes alg.1 w (fun e => X.read alg.1 w e)
    bits := fun alg w => X.instanceBitsD axes w alg.1.program
    time := fun alg w => X.instanceTimeD axes alg.1 w
    timeBounded := fun alg w => ∃ h : alg.1.program.agents = w.team, ∃ t, X.TimeBoundD axes alg.1 w h t }

end
end MobilityMatters.Assemble.GraphAgents.Compose
