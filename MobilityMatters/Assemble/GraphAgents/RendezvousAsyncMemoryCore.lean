module

public import MobilityMatters.Assemble.GraphAgents.Compose

@[expose] public section

/-!
# The rendezvous task without a register bound

NOT GENERATED. The definitions and the generic facts of `RendezvousAsyncMemory.lean` (hub task #2980),
moved here verbatim on 23 Dec 2026, so that a model file reaches them without the sanity facts and
their imports. The reasons, the sources and the reading of `bits` are in the header of that file.
Used by `RendezvousAsyncMemory.lean` (anonymous agents) and `RendezvousAsyncMemoryArbitrary.lean`
(labelled agents).

| content | Lean | status |
|---|---|---|
| the task, the readings, the model | `task`, `readings`, `compose` | DEFINED |
| same assumptions, instances, bits, time as `Compose.compose` | `compose_assumptions`, `compose_admits_iff`, `compose_bits`, `compose_time`, `compose_timeBounded` | PROVED (`rfl`) |
| old task = new task and `RegBoundedOn` (goal not live) | `old_task_iff`, `old_solves_iff`, `solves_iff_old_of_regBounded` | PROVED |
| live goals unchanged | `task_of_live` | PROVED |
-/

namespace MobilityMatters.Assemble.GraphAgents.RendezvousAsyncMemory

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions
open MobilityMatters.Assemble.GraphAgents.Compose

noncomputable section

/-! ## The reading -/

/-- The task of the parts **without the register bound**: `Parts.graphTask` with its second
conjunct reduced to the silence guard. -/
def task (axes : GraphAgentAxes) (X : Parts) (a : GraphAgentAlgorithm) (w : GraphAgentInstance) :
    Prop :=
  a.program.agents = w.team ∧
    (X.communication.isNone → a.program.Silent) ∧
    (X.goal.isExploration → w.team = 1) ∧
    (X.goal.isRendezvous → w.team = 2) ∧
    ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
      X.timing.predicate e.sched →
        e.conf 0 = X.initialConf w a.program h →
        X.execOk axes w h e →
        X.read a w e

/-- The readings of the parts with the task replaced (goal not live) by `task`. -/
def readings (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    Readings :=
  { X.readings axes goal epochs with
    task := fun a w => cond X.goal.live ((X.readings axes goal epochs).task a w) (task axes X a w) }

/-- The **composed model with unrestricted registers**. -/
def compose (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) : Model :=
  modelOf axes goal (readings axes goal epochs X)

variable (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts)

theorem compose_assumptions :
    (compose axes goal epochs X).assumptions = axesToAssumptions axes goal := rfl

theorem compose_algo : (compose axes goal epochs X).Algo = (Compose.compose axes goal epochs X).Algo :=
  rfl

theorem compose_world :
    (compose axes goal epochs X).World = (Compose.compose axes goal epochs X).World := rfl

theorem compose_admits_iff (a : (compose axes goal epochs X).Algo) (w : GraphAgentInstance) :
    (compose axes goal epochs X).admits a w ↔ (Compose.compose axes goal epochs X).admits a w :=
  Iff.rfl

theorem compose_bits (a : (compose axes goal epochs X).Algo) (w : GraphAgentInstance) :
    (compose axes goal epochs X).bits a w = (Compose.compose axes goal epochs X).bits a w := rfl

theorem compose_time (a : (compose axes goal epochs X).Algo) (w : GraphAgentInstance) :
    (compose axes goal epochs X).time a w = (Compose.compose axes goal epochs X).time a w := rfl

theorem compose_timeBounded (a : (compose axes goal epochs X).Algo) (w : GraphAgentInstance) :
    (compose axes goal epochs X).timeBounded a w ↔
      (Compose.compose axes goal epochs X).timeBounded a w := Iff.rfl

/-- On a live goal the task is the engine's. -/
theorem task_of_live (hLive : X.goal.live = true) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) :
    (readings axes goal epochs X).task a w = (X.readings axes goal epochs).task a w := by
  show cond X.goal.live _ _ = _
  rw [hLive]
  rfl

theorem task_of_not_live (hLive : X.goal.live = false) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) : (readings axes goal epochs X).task a w = task axes X a w := by
  show cond X.goal.live _ _ = _
  rw [hLive]
  rfl

/-- **The engine's task is the new task and the register bound** (goal not live). -/
theorem old_task_iff (hLive : X.goal.live = false) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) :
    (X.readings axes goal epochs).task a w ↔ task axes X a w ∧ X.RegBoundedOn axes w a.program := by
  have e1 : (X.readings axes goal epochs).task a w =
      X.graphTask axes a w (fun e => X.read a w e) := by
    show cond X.goal.live _ _ = _
    rw [hLive]
    rfl
  rw [e1]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h4, h5, h6⟩, h3⟩
  · rintro ⟨⟨h1, h2, h4, h5, h6⟩, h3⟩
    exact ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩

theorem old_solves_iff (hLive : X.goal.live = false) (a : (Compose.compose axes goal epochs X).Algo)
    (w : GraphAgentInstance) :
    (Compose.compose axes goal epochs X).Solves a w ↔
      (compose axes goal epochs X).Solves a w ∧ X.RegBoundedOn axes w a.1.program := by
  have h := old_task_iff axes goal epochs X hLive a.1 w
  rw [← task_of_not_live axes goal epochs X hLive] at h
  exact h

/-- Programs with a bounded register keep the same success predicate. -/
theorem solves_iff_old_of_regBounded (hLive : X.goal.live = false)
    (a : (Compose.compose axes goal epochs X).Algo) (w : GraphAgentInstance)
    (hB : X.RegBoundedOn axes w a.1.program) :
    (compose axes goal epochs X).Solves a w ↔ (Compose.compose axes goal epochs X).Solves a w := by
  rw [old_solves_iff axes goal epochs X hLive]
  exact ⟨fun h => ⟨h, hB⟩, fun h => h.1⟩

end

end MobilityMatters.Assemble.GraphAgents.RendezvousAsyncMemory
