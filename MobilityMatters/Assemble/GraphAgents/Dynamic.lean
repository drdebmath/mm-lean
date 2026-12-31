module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Assemble.GraphAgents.DynCap
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.Static
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.OneInterval
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.Temporal

@[expose] public section

/-!
# The composed dynamic builder (task 90, 16 Nov 2026)

The legacy dynamic builder `Assemble/GraphAgentsDynamic.lean` (`assembleDyn`, `assembleUniformDyn`,
`assembleTCountedDyn`) and its static-to-dynamic transfer `Assemble/GraphAgentsDynamicEmbed.lean`
are legacy reference builders (coordinator decision of 16 Nov 2026).  This file is their composed
counterpart: the same engine on dynamic graphs (the round's graph in the adversary's choice, a move
through an absent edge blocked), with every axis reading replaced by the meaning in the parts
(`Compose.Parts`) and the round graphs read by a `GraphReading` (as `composeCap`,
`Assemble/GraphAgents/DynCap.lean`).

* The engine (`dynMoveBlocked`, `dynSystem`, `dynAlgorithm`, `DynRun`, `dynHolds`, `dynDispersed`)
  reads no axis; it is a copy of the legacy one (`RestateCheck.dynSystem_eq`, …, by `rfl`).
* The readings `Parts.dynInitialConf`, `Parts.DynExecOk`, `Parts.dynUsedRegs`, `Parts.dynTask`,
  `Parts.DynTimeBound`, `Parts.dynInstanceBits` are the legacy ones over the parts; the models are
  `composeDyn`, `composeUDyn`, `composeTCountedDyn`.  `RestateCheck` proves, for every axes record,
  that at the parts of the axes and the dynamics reading `dynamicsOf axes.dynamics` they are the
  legacy builders (`assembleTCountedDyn_eq_composeTCountedDyn`).
* The transfer: a static run is a dynamic run with the instance's graph in every round
  (`toDynRunP`), so a time lower bound of the static uniform model holds in the dynamic one
  (`needsOmegaTimeT_dynP`, `needsOmegaTimeT_dynP_counted`; the legacy `needsOmegaTimeT_dyn`,
  `needsOmegaTimeT_dyn_counted`), for every reading of the round graphs that admits the full graph
  of a connected instance.
* Communication (hub task 362, GA-global): the dynamic engine keeps the co-located view of
  `graphAgentSystem` for every value; `composeDyn` is **not routed** through the global view
  (`Communication.Meaning.glob`).  No generated variant composes `global` with `composeDyn`: the
  dynamic global variant (`dispersion/dynamic-global`) is built by `composeCap`, whose capability
  record carries its own `global`.  The static-to-dynamic transfer therefore assumes a
  non-global communication (`(communicationOf axes.communication).glob = false`).
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

noncomputable section

/-! ## The engine on dynamic graphs (reads no axis; the legacy one, copied) -/

/-- **A blocked move** (the legacy `dynBlocked`). -/
def dynMoveBlocked (w : GraphAgentInstance) (G : SimpleGraph (Fin w.n)) (v : Fin w.n) :
    AgentAct (Fin w.D) → Prop
  | .leave q => q.val < w.G.degree v ∧ ¬ G.Adj v (w.G.nbr v q)
  | _ => False

/-- **The labelled agents on a dynamic graph** (the legacy `dynAgentSystem`). -/
def dynSystem (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Common.System (Fin p.agents) := by
  classical
  exact
    { Pos := (graphAgentSystem w p).Pos
    , Light := (graphAgentSystem w p).Light
    , Snap := (graphAgentSystem w p).Snap
    , Act := (graphAgentSystem w p).Act
    , Adv := AgentEnv (Fin w.n) ℕ (SimpleGraph (Fin w.n))
    , look := fun env c i => (graphAgentSystem w p).look ⟨env.board, ()⟩ c i
    , move := fun env c i a =>
        if dynMoveBlocked w env.extra (c i).1 a then (c i).1
        else (graphAgentSystem w p).move ⟨env.board, ()⟩ c i a }

/-- The **algorithm** a program gives on the dynamic graph (the legacy `toDynAlgorithm`). -/
def dynAlgorithm (p : GraphAgentProgram) (w : GraphAgentInstance) :
    Common.Algorithm (dynSystem w p) p.stateType where
  init := p.init
  initLight := p.initLight w.D
  compute := fun s v => p.computeFixed w.D s v

/-- A **run** on the dynamic graph (the legacy `DynExecution`). -/
abbrev DynRun (a : GraphAgentAlgorithm) (w : GraphAgentInstance) :=
  Common.RelaxedExecution (dynSystem w a.program) (dynAlgorithm a.program w)

/-- **Dispersion on a dynamic run** (the legacy `dynDisperses`). -/
def dynDispersed (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (e : DynRun a w) : Prop :=
  GoodDisperses (goodTeam (a := a) (w := w)) (fun t i => (e.conf t i).1.1)

/-- **Dispersed from the round `t` on** (the legacy `dynHoldsAt`). -/
def dynHolds (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (e : DynRun a w) (t : ℕ) : Prop :=
  (∀ x y, x ∈ goodTeamOf (p := a.program) (w := w) → y ∈ goodTeamOf (p := a.program) (w := w) →
      x ≠ y → (e.conf t x).1.1 ≠ (e.conf t y).1.1) ∧
    (∀ t' ≥ t, ∀ x ∈ goodTeamOf (p := a.program) (w := w), (e.conf t' x).1.1 = (e.conf t x).1.1)

/-- The reading of the round graphs of a value of the axis `dynamics`: its value file's reading
(the legacy `RoundGraphsOk`, value by value; `RestateCheck.dynamicsOf_eq`). -/
def dynamicsReading : Graphs.Dynamics → GraphReading
  | .static => Assumptions.Model.Dynamics.Static.reading
  | .oneInterval => Assumptions.Model.Dynamics.OneInterval.reading
  | .temporal => Assumptions.Model.Dynamics.Temporal.reading

/-- Every reading of the round graphs admits the full graph of a connected instance (the legacy
`roundGraphsOk_full`, value by value). -/
theorem dynamicsReading_full (d : Graphs.Dynamics) (w : GraphAgentInstance) (hH : w.H.Connected) :
    dynamicsReading d w (fun _ => w.H) := by
  cases d with
  | static => exact ⟨fun _ => le_rfl, fun _ => rfl⟩
  | oneInterval => exact ⟨fun _ => le_rfl, fun _ => hH⟩
  | temporal =>
    exact ⟨fun _ => le_rfl, Graphs.OneIntervalConnected.temporallyConnected (fun _ => hH)⟩

/-! ## The readings of the parts on dynamic graphs -/

variable (X : Parts) (graphs : GraphReading)

/-- The initial configuration (the legacy `dynInitialConf`): the label is the ids meaning's. -/
def Parts.dynInitialConf (w : GraphAgentInstance) (p : GraphAgentProgram) (h : p.agents = w.team) :
    Common.Configuration (dynSystem w p) p.stateType :=
  fun i =>
    let m := p.initLight w.D
    ((w.start (Fin.cast h i), ⟨m.mem, X.ids.visible w (Fin.cast h i), m.reg⟩), p.init)

/-- The admitted dynamic runs (the legacy `DynExecOk`): fault-free, the node-memory and start
guards, the round graphs admitted by the reading. -/
def Parts.DynExecOk (w : GraphAgentInstance) {p : GraphAgentProgram}
    (e : Common.RelaxedExecution (dynSystem w p) (dynAlgorithm p w)) : Prop :=
  Common.NoFaults e ∧
    (X.nodeMemory.isNone → ∀ t v, (e.adv t).board v = 0) ∧
    (X.start.isSimultaneous → e.sched 0 = Set.univ) ∧
    graphs w (fun t => (e.adv t).extra)

/-- The registers the agents hold on the dynamic runs (the legacy `dynUsedRegs`). -/
def Parts.dynUsedRegs (w : GraphAgentInstance) (p : GraphAgentProgram) : Set p.Reg :=
  {r | ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (dynSystem w p) (dynAlgorithm p w))
      (t : ℕ) (i : Fin p.agents),
      X.timing.predicate e.sched ∧ e.conf 0 = X.dynInitialConf w p h ∧
        X.DynExecOk graphs w e ∧ (∀ s < t, e.FollowsStep s i) ∧ (e.conf t i).1.2.reg = r}

/-- The register is bounded on the dynamic runs (the legacy `DynRegBoundedOn`). -/
def Parts.DynRegBoundedOn (w : GraphAgentInstance) (p : GraphAgentProgram) : Prop :=
  BddAbove (p.regBits '' X.dynUsedRegs graphs w p)

/-- The task on dynamic graphs (the legacy `dynTask`, dispersion). -/
def Parts.dynTask (a : GraphAgentAlgorithm) (w : GraphAgentInstance) : Prop :=
  a.program.agents = w.team ∧
    ((X.communication.isNone → a.program.Silent) ∧ X.DynRegBoundedOn graphs w a.program) ∧
    ∀ (h : a.program.agents = w.team) (e : DynRun a w),
      X.timing.predicate e.sched →
        e.conf 0 = X.dynInitialConf w a.program h →
        X.DynExecOk graphs w e →
        dynDispersed a w e

/-- A uniform time bound on the dynamic runs (the legacy `DynTimeBound`). -/
def Parts.DynTimeBound (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (h : a.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : DynRun a w),
    X.timing.predicate e.sched →
    e.conf 0 = X.dynInitialConf w a.program h →
    X.DynExecOk graphs w e →
    ∃ r ≤ execDelay e + t, dynHolds a w e r

/-- The memory contents on the dynamic runs (the legacy `dynUsedMemory`). -/
def Parts.dynUsedMemory (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Finset (Fin p.states × Fin p.dataStates × Option (Fin w.D)) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (dynSystem w p) (dynAlgorithm p w))
      (t : ℕ) (i : Fin p.agents),
      X.timing.predicate e.sched ∧ e.conf 0 = X.dynInitialConf w p h ∧
        X.DynExecOk graphs w e ∧
        ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) = x

/-- The register bits on the dynamic runs (the legacy `dynRegisterBits`). -/
def Parts.dynRegisterBits (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  sSup (p.regBits '' X.dynUsedRegs graphs w p)

/-- The memory on the dynamic runs (the legacy `dynInstanceBits`). -/
def Parts.dynInstanceBits (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  Nat.clog 2 (X.dynUsedMemory graphs w p).card + X.dynRegisterBits graphs w p

/-! ## The composed models on dynamic graphs -/

/-- **The composed model on dynamic graphs**, for a fixed team (the legacy `assembleDyn`). -/
def composeDyn (axes : GraphAgentAxes) (goal : GraphAgentGoal) (graphs : GraphReading)
    (X : Parts) : Model where
  assumptions := axesToAssumptions axes goal
  World := GraphAgentInstance
  Algo := { a : GraphAgentAlgorithm // X.communication.isNone → a.program.Silent }
  goal alg w := X.dynTask graphs alg.1 w
  Solves alg w := X.dynTask graphs alg.1 w
  team w := w.team
  size w := instanceSize w
  edges w := instanceEdges w
  degree w := w.D
  diameter w := graphDiameter w.H
  agents alg := alg.1.program.agents
  teamAt _ w := w.team
  colours alg := alg.1.program.dataStates
  bits alg w := X.dynInstanceBits graphs w alg.1.program
  time alg w := leastTime (X.DynTimeBound graphs alg.1 w)
  admits alg w := w.team = alg.1.program.agents ∧ X.instanceOk axes w
  timeBounded alg w := ∃ h : alg.1.program.agents = w.team, ∃ t, X.DynTimeBound graphs alg.1 w h t

/-- **One index-free program for every team, on dynamic graphs** (the legacy
`assembleUniformDyn`). -/
def composeUDyn (axes : GraphAgentAxes) (goal : GraphAgentGoal) (graphs : GraphReading)
    (X : Parts) : Model :=
  (composeDyn axes goal graphs X).teamFromInstance X.UniformAlgo
    (MobilityMatters.Formalization.Knowledge.nothing _)
    (fun u _ k => ⟨u.1.runAlgorithm k, runProgram_silent u.1 u.2 k⟩)

/-- **Identifiers counted, on dynamic graphs** (the legacy `assembleTCountedDyn`). -/
def composeTCountedDyn (axes : GraphAgentAxes) (goal : GraphAgentGoal) (graphs : GraphReading)
    (X : Parts) : Model :=
  { composeUDyn axes goal graphs X with
    bits := fun u w => (composeUDyn axes goal graphs X).bits u w + labelCharge u.1 w }

theorem composeUDyn_teamAt (axes : GraphAgentAxes) (goal : GraphAgentGoal) (graphs : GraphReading)
    (X : Parts) (u : (composeUDyn axes goal graphs X).Algo) (w : (composeUDyn axes goal graphs X).World) :
    (composeUDyn axes goal graphs X).teamAt u w = (composeUDyn axes goal graphs X).team w := rfl

theorem composeTCountedDyn_teamAt (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (graphs : GraphReading) (X : Parts) (u : (composeTCountedDyn axes goal graphs X).Algo)
    (w : (composeTCountedDyn axes goal graphs X).World) :
    (composeTCountedDyn axes goal graphs X).teamAt u w =
      (composeTCountedDyn axes goal graphs X).team w := rfl

/-- The admitted instances of the dynamic uniform model are the well-formed ones (the legacy
`assembleUniformDyn_admits`). -/
@[simp] theorem composeUDyn_admits (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (graphs : GraphReading) (X : Parts) (u : X.UniformAlgo) (w : GraphAgentInstance) :
    (composeUDyn axes goal graphs X).admits u w ↔ X.instanceOk axes w := by
  change (w.team = max 1 w.team ∧ X.instanceOk axes w) ↔ _
  rw [Nat.max_eq_right w.hteam]
  simp

/-! ## The static runs are dynamic runs (the legacy `GraphAgentsDynamicEmbed`, over the parts) -/

/-- The static adversary's choice with the instance's graph as the graph of the round (the legacy
`toDynEnv`). -/
def toDynEnvP (w : GraphAgentInstance) (env : AgentEnv (Fin w.n) ℕ Unit) :
    AgentEnv (Fin w.n) ℕ (SimpleGraph (Fin w.n)) :=
  ⟨env.board, w.H⟩

/-- With the full graph, no move is blocked (the legacy `not_dynBlocked_full`). -/
theorem not_dynMoveBlocked_full (w : GraphAgentInstance) (v : Fin w.n) (a : AgentAct (Fin w.D)) :
    ¬ dynMoveBlocked w w.H v a := by
  cases a with
  | stay => exact id
  | terminate => exact id
  | leave q =>
    rintro ⟨hq, hn⟩
    exact hn ((w.compat _ _).2 ⟨q, hq, rfl⟩)

/-- With the full graph, the dynamic move is the static move (the legacy `dyn_move_full`). -/
theorem dynSystem_move_full (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : AgentEnv (Fin w.n) ℕ Unit)
    (cc : Fin p.agents → (dynSystem w p).Pos × (dynSystem w p).Light)
    (i : Fin p.agents) (a : (dynSystem w p).Act) :
    (dynSystem w p).move (toDynEnvP w env) cc i a = (graphAgentSystem w p).move env cc i a := by
  classical
  show (if dynMoveBlocked w w.H (cc i).1 a then (cc i).1
    else (graphAgentSystem w p).move ⟨env.board, ()⟩ cc i a) = _
  exact ite_eq_right (not_dynMoveBlocked_full w (show Fin w.n from (cc i).1) a)

/-- With the full graph, the dynamic round is the static round (the legacy `dyn_step_full`). -/
theorem dynSystem_step_full (w : GraphAgentInstance) (p : GraphAgentProgram)
    (A : Set (Fin p.agents)) (env : AgentEnv (Fin w.n) ℕ Unit)
    (c : Common.Configuration (graphAgentSystem w p) p.stateType) :
    Common.step (dynSystem w p) (dynAlgorithm p w) A (toDynEnvP w env) c =
      Common.step (graphAgentSystem w p) (p.toAlgorithm w) A env c := by
  funext i
  simp only [Common.step]
  split_ifs with hi
  · rw [dynSystem_move_full]
    exact ite_eq_left hi
  · exact ite_eq_right hi

/-- **A static run is a dynamic run** with the full graph in every round (the legacy
`toDynRun`). -/
def toDynRunP {p : GraphAgentProgram} {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) :
    Common.RelaxedExecution (dynSystem w p) (dynAlgorithm p w) where
  conf := e.conf
  sched := e.sched
  adv := fun t => toDynEnvP w (e.adv t)

theorem toDynRunP_follows {p : GraphAgentProgram} {w : GraphAgentInstance}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) {t : ℕ}
    {i : Fin p.agents} (h : e.FollowsStep t i) : (toDynRunP e).FollowsStep t i :=
  h.trans (congrFun (dynSystem_step_full w p (e.sched t) (e.adv t) (e.conf t)) i).symm

/-- The goal of a dispersion goal record is the dispersion goal. -/
theorem goalOf_dispersion {goal : GraphAgentGoal} (hgoal : goal.family = .dispersion) :
    goalOf goal = Assumptions.Family.Dispersion.Goal.meaning := by
  unfold goalOf
  rw [hgoal]

section transfer

variable {axes : GraphAgentAxes} {goal : GraphAgentGoal}

/-- **An admitted fault-free static run is an admitted dynamic run** (the legacy `toDynRun_ok`),
for a reading of the round graphs that admits the full graph of the instance. -/
theorem toDynRunP_ok (hf : axes.faults = .none)
    (hc : (communicationOf axes.communication).glob = false) {p : GraphAgentProgram} {w : GraphAgentInstance}
    (hfull : graphs w (fun _ => w.H)) {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (hok : (partsOf axes goal).execOk axes w h e) :
    (partsOf axes goal).DynExecOk graphs w (toDynRunP e) :=
  ⟨fun t i => toDynRunP_follows e (execOk_noFaults hf hok hc t i), hok.2.1, hok.2.2.1, hfull⟩

/-- The dispersion goal, read on the static run (the legacy `read_dispersion`). -/
theorem read_dispersionP (hgoal : goal.family = .dispersion) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (e : GraphAgentExecution a w) :
    (partsOf axes goal).read a w e ↔ GoodDisperses (goodTeam (a := a) (w := w)) (trajectory e) := by
  unfold Parts.read
  rw [partsOf_goal, goalOf_dispersion hgoal]
  rfl

/-- The dispersion goal in a round, read on the dynamic run (the legacy `holdsAt_dispersion`). -/
theorem holdsAt_dispersionP (hgoal : goal.family = .dispersion) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (e : GraphAgentExecution a w) (t : ℕ) :
    (partsOf axes goal).holdsAt e t ↔ dynHolds a w (toDynRunP e) t := by
  unfold Parts.holdsAt
  rw [partsOf_goal, goalOf_dispersion hgoal]
  rfl

/-- The registers of the static runs are registers of the dynamic runs (the legacy
`usedRegs_subset_dyn`). -/
theorem usedRegs_subset_dynP (hgoal : goal.family = .dispersion) (hf : axes.faults = .none)
    (hc : (communicationOf axes.communication).glob = false)
    (w : GraphAgentInstance) (hfull : graphs w (fun _ => w.H)) (p : GraphAgentProgram) :
    (partsOf axes goal).usedRegs axes w p ⊆ (partsOf axes goal).dynUsedRegs graphs w p := by
  rintro r ⟨h, e, t, i, ht, h0, hok, hfol, -, hr⟩
  have hts : (partsOf axes goal).schedule e = e.sched := by
    unfold Parts.schedule
    rw [partsOf_goal, goalOf_dispersion hgoal]
    rfl
  rw [hts] at ht
  exact ⟨h, toDynRunP e, t, i, ht, h0, toDynRunP_ok graphs hf hc hfull hok,
    fun s hs => toDynRunP_follows e (cond_of_false hc (hfol s hs)), hr⟩

/-- **A program that solves an instance on the dynamic graphs solves it on the static graph**
(the legacy `solves_of_dyn`). -/
theorem solves_of_dynP (hgoal : goal.family = .dispersion) (hf : axes.faults = .none)
    (hc : (communicationOf axes.communication).glob = false)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (hfull : graphs w (fun _ => w.H))
    (h : (partsOf axes goal).dynTask graphs a w) :
    (partsOf axes goal).graphTask axes a w (fun e => (partsOf axes goal).read a w e) := by
  obtain ⟨hk, ⟨hadm, hreg⟩, hall⟩ := h
  have hX : (partsOf axes goal).goal = Assumptions.Family.Dispersion.Goal.meaning := by
    rw [partsOf_goal, goalOf_dispersion hgoal]
  refine ⟨hk, ⟨hadm, hreg.mono (Set.image_mono (usedRegs_subset_dynP graphs hgoal hf hc w hfull
    a.program))⟩, fun h' => ?_, fun h' => ?_, ?_⟩
  · rw [hX] at h'; exact absurd h' (by decide)
  · rw [hX] at h'; exact absurd h' (by decide)
  intro h' e ht h0 hok
  rw [read_dispersionP hgoal]
  exact hall h' (toDynRunP e) ht h0 (toDynRunP_ok graphs hf hc hfull hok)

/-- **A time bound on the dynamic graphs is a time bound on the static graph** (the legacy
`timeBound_of_dyn`). -/
theorem timeBound_of_dynP (hgoal : goal.family = .dispersion) (hf : axes.faults = .none)
    (hc : (communicationOf axes.communication).glob = false)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (hfull : graphs w (fun _ => w.H))
    (h : a.program.agents = w.team) (t : ℕ) (hb : (partsOf axes goal).DynTimeBound graphs a w h t) :
    (partsOf axes goal).TimeBound axes a w h t := by
  intro e ht h0 hok
  obtain ⟨r, hr, hhold⟩ := hb (toDynRunP e) ht h0 (toDynRunP_ok graphs hf hc hfull hok)
  exact ⟨r, hr, (holdsAt_dispersionP hgoal a w e r).2 hhold⟩

/-- **The static time is at most the dynamic time**, when the dynamic time is a bound (the legacy
`instanceTime_le_dyn`). -/
theorem instanceTime_le_dynP (hgoal : goal.family = .dispersion) (hf : axes.faults = .none)
    (hc : (communicationOf axes.communication).glob = false)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (hfull : graphs w (fun _ => w.H))
    (h : a.program.agents = w.team) (hex : ∃ t, (partsOf axes goal).DynTimeBound graphs a w h t) :
    (∃ t, (partsOf axes goal).TimeBound axes a w h t) ∧
      leastTime ((partsOf axes goal).TimeBound axes a w) ≤
        leastTime ((partsOf axes goal).DynTimeBound graphs a w) := by
  have hb := leastTime_spec h hex
  have hs := timeBound_of_dynP graphs hgoal hf hc a w hfull h _ hb
  exact ⟨⟨_, hs⟩, leastTime_le h _ hs⟩

/-- **A time lower bound of the static uniform model holds in the dynamic one** (the legacy
`needsOmegaTimeT_dyn`): dispersion, fault-free, connected footprints, and a reading of the round
graphs that admits the full graph of a connected instance. -/
theorem needsOmegaTimeT_dynP (hgoal : goal.family = .dispersion) (hf : axes.faults = .none)
    (hc : (communicationOf axes.communication).glob = false)
    (hfull : ∀ w : GraphAgentInstance, w.H.Connected → graphs w (fun _ => w.H))
    (hconn : ∀ w, (partsOf axes goal).instanceOk axes w → w.H.Connected)
    {f : GraphAgentInstance → ℕ} {P : GraphAgentInstance → Prop}
    (h : NeedsOmegaTimeT (composeU axes goal false (partsOf axes goal)) f P) :
    NeedsOmegaTimeT (composeUDyn axes goal graphs (partsOf axes goal)) f P := by
  have hlive : (partsOf axes goal).goal.live = false := by
    rw [partsOf_goal, goalOf_dispersion hgoal]; rfl
  intro u hsol
  have hsol' : ∀ w, (composeU axes goal false (partsOf axes goal)).admits u w → P w →
      (composeU axes goal false (partsOf axes goal)).Solves u w := by
    intro w hw hp
    have hok : (partsOf axes goal).instanceOk axes w := (composeU_admits _ _ _ _ _ _).1 hw
    have hd := hsol w ((composeUDyn_admits _ _ _ _ _ _).2 hok) hp
    have hs := solves_of_dynP graphs hgoal hf hc
      ((partsOf axes goal).uniformRun (axes := axes) (goal := goal) (epochs := false) u ()
        w.team).1 w (hfull w (hconn w hok)) hd
    change cond (partsOf axes goal).goal.live _ _
    rw [hlive]
    exact hs
  obtain ⟨c, hc0, hN⟩ := h u hsol'
  refine ⟨c, hc0, fun N => ?_⟩
  obtain ⟨w, hw, hp, hNf, hcase⟩ := hN N
  have hok : (partsOf axes goal).instanceOk axes w := (composeU_admits _ _ _ _ _ _).1 hw
  refine ⟨w, (composeUDyn_admits _ _ _ _ _ _).2 hok, hp, hNf, ?_⟩
  by_cases hb : (composeUDyn axes goal graphs (partsOf axes goal)).timeBounded u w
  · right
    obtain ⟨hk, hex⟩ := hb
    obtain ⟨hst, hle⟩ := instanceTime_le_dynP graphs hgoal hf hc
      ((partsOf axes goal).uniformRun (axes := axes) (goal := goal) (epochs := false) u ()
        w.team).1 w (hfull w (hconn w hok)) hk hex
    have htb : (composeU axes goal false (partsOf axes goal)).timeBounded u w := by
      change cond (partsOf axes goal).goal.live _ _
      rw [hlive]
      exact ⟨hk, hst⟩
    have htime : (composeU axes goal false (partsOf axes goal)).time u w =
        leastTime ((partsOf axes goal).TimeBound axes
          ((partsOf axes goal).uniformRun (axes := axes) (goal := goal) (epochs := false) u ()
            w.team).1 w) := by
      change cond (partsOf axes goal).goal.live _ _ = _
      rw [hlive]
      rfl
    rcases hcase with hnb | hle'
    · exact absurd htb hnb
    · rw [htime] at hle'
      change f w ≤ c * leastTime ((partsOf axes goal).DynTimeBound graphs
        ((partsOf axes goal).uniformRun (axes := axes) (goal := goal) (epochs := false) u ()
          w.team).1 w) + c
      have := Nat.mul_le_mul_left c hle
      omega
  · exact Or.inl hb

/-- **The transfer, with identifiers counted** (the legacy `needsOmegaTimeT_dyn_counted`): the
time and the solutions do not read the memory. -/
theorem needsOmegaTimeT_dynP_counted (hgoal : goal.family = .dispersion)
    (hf : axes.faults = .none) (hc : (communicationOf axes.communication).glob = false)
    (hfull : ∀ w : GraphAgentInstance, w.H.Connected → graphs w (fun _ => w.H))
    (hconn : ∀ w, (partsOf axes goal).instanceOk axes w → w.H.Connected)
    {f : GraphAgentInstance → ℕ} {P : GraphAgentInstance → Prop}
    (h : NeedsOmegaTimeT (composeTCounted axes goal false (partsOf axes goal)) f P) :
    NeedsOmegaTimeT (composeTCountedDyn axes goal graphs (partsOf axes goal)) f P :=
  needsOmegaTimeT_dynP graphs hgoal hf hc hfull hconn (f := f) (P := P) h

end transfer

end

end MobilityMatters.Assemble.GraphAgents.Compose
