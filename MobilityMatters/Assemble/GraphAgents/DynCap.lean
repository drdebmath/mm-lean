module

public import MobilityMatters.Assemble.GraphAgents.DynCapCore
public import MobilityMatters.Assemble.GraphAgents.Compose

@[expose] public section

/-! The capability model composed from assumption meanings and an independent graph-dynamics reading. The same core system, label charge and time convention are used as in the legacy engine. Limits: (L1) `composeCap` has closed per-variant equalities only; (L3) its capabilities are the generator's `DYN_CAPS` literals, not communication assumption files, and faults are fixed to `NoFaults`. -/

namespace MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound
noncomputable section

/-- **A reading of the graph dynamics**: a predicate on the instance `w` and the adversary's sequence
of round graphs `ℕ → SimpleGraph (Fin w.n)` saying which sequences the dynamics admits. It is a
parameter of the engine (used, for example, in `Parts.dynGoalTask` of `DynamicGoal`), independent of
the assumption meanings. -/
abbrev GraphReading := (w : GraphAgentInstance) → (ℕ → SimpleGraph (Fin w.n)) → Prop

/-- The **initial configuration** of a run of the program `u` with capabilities `caps` on `w`: agent
`i` stands on `w.start i`, carries the program's initial light `u.initLight w.D` with its label
replaced by the ids meaning's visible label `X.ids.visible w i`, and is in the state `u.init`. -/
def Parts.capInitialConf (X : Parts) (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (w : GraphAgentInstance) : Common.Configuration (capSystem caps w u w.team) (Fin u.states) :=
  fun i =>
    let m := u.initLight w.D
    ((w.start i, ⟨m.mem, X.ids.visible w i, m.reg⟩), u.init)

/-- **The runs the axes admit** (fault-free; the adversary's graphs admitted). -/
def Parts.CapExecOk (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes) {caps : DynCaps} {u : CapProgram} {w : GraphAgentInstance}
    (e : CapRun caps u w) : Prop :=
  Common.NoFaults e ∧
    (X.nodeMemory.isNone → ∀ t v, (e.adv t).board v = 0) ∧
    (X.start.isSimultaneous → e.sched 0 = Set.univ) ∧
    graphs w (fun t => (e.adv t).extra)

/-- The **admitted runs** of the program on the instance. -/
def Parts.CapAdmitted (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (w : GraphAgentInstance) (e : CapRun caps u w) : Prop :=
  X.timing.predicate e.sched ∧ e.conf 0 = X.capInitialConf axes caps u w ∧
    X.CapExecOk graphs axes e

/-- The **registers used**: the register values `r` that some agent holds in some round `t` of some
admitted run (`CapAdmitted`) of `u` on `w`. `capBits` and `capTask` read their sizes. -/
def Parts.capUsedRegs (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (w : GraphAgentInstance) : Set (RegType u.usesReg) :=
  {r | ∃ (e : CapRun caps u w) (t : ℕ) (i : Fin w.team),
      X.CapAdmitted graphs axes caps u w e ∧ (e.conf t i).1.2.reg = r}

/-- The memory contents (state, data, port of arrival) the agents take on the admitted runs. -/
noncomputable def Parts.capUsedMemory (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (w : GraphAgentInstance) : Finset (Fin u.states × Fin u.dataStates × Option (Fin w.D)) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (e : CapRun caps u w) (t : ℕ) (i : Fin w.team), X.CapAdmitted graphs axes caps u w e ∧
      ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) = x

/-- **The memory** of a program with capabilities on the instance. -/
noncomputable def Parts.capBits (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (w : GraphAgentInstance) : ℕ :=
  Nat.clog 2 (X.capUsedMemory graphs axes caps u w).card +
    sSup ((regSize u.usesReg) '' X.capUsedRegs graphs axes caps u w)

/-- **The task**: the register is bounded and every admitted run disperses. -/
def Parts.capTask (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) :
    Prop :=
  BddAbove ((regSize u.usesReg) '' X.capUsedRegs graphs axes caps u w) ∧
    ∀ e : CapRun caps u w, X.CapAdmitted graphs axes caps u w e → ∃ r, e.DispersedFrom r

/-- **A uniform time bound**: every admitted run is dispersed from a round at most `t` rounds after
the start of the later agent. -/
def Parts.CapTimeBound (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (w : GraphAgentInstance) (t : ℕ) : Prop :=
  ∀ e : CapRun caps u w, X.CapAdmitted graphs axes caps u w e → ∃ r ≤ execDelay e + t, e.DispersedFrom r

/-- **The time**: the least uniform bound, `0` when there is none. -/
noncomputable def Parts.capTime (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (w : GraphAgentInstance) : ℕ := by
  classical
  exact if h : ∃ t, X.CapTimeBound graphs axes caps u w t then Nat.find h else 0

/-- The **model of a dynamic variant with capabilities**: the algorithms are `CapProgram`s, the worlds
are `GraphAgentInstance`s, and the task, memory and time are `capTask`, `capBits` and `capTime` for
the given `graphs` reading, the capabilities `caps` and the parts `X`. The memory adds the identifier
charge `capLabelCharge` when `counted` is true. An instance is admitted when `X.instanceOk axes w`
holds and, if `caps.chiral`, its ports are `PortsChiral`. -/
noncomputable def composeCap (graphs : GraphReading) (X : Parts) (caps : DynCaps) (counted : Bool) (axes : GraphAgentAxes)
    (goal : GraphAgentGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := GraphAgentInstance
  Algo := CapProgram
  goal u w := X.capTask graphs axes caps u w
  Solves u w := X.capTask graphs axes caps u w
  team w := w.team
  size w := instanceSize w
  edges w := instanceEdges w
  degree w := w.D
  agents _ := 0
  colours _ := 0
  bits u w := X.capBits graphs axes caps u w + (if counted then capLabelCharge u w else 0)
  time u w := X.capTime graphs axes caps u w
  admits _ w := X.instanceOk axes w ∧ (caps.chiral = true → PortsChiral w)
  timeBounded u w := ∃ t, X.CapTimeBound graphs axes caps u w t
  teamAt _ w := w.team
  coloursAt u _ := u.dataStates
  diameter w := graphDiameter w.H

end
end MobilityMatters.Assemble.GraphAgents.Compose
