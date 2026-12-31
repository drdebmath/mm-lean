module

public import MobilityMatters.Assemble.GraphAgents.DynCap

@[expose] public section

/-!
# Per-agent orientation for achiral agents in the dynamic engine (hub task #681)

Engine finding GA-cap-achiral (#361 F1): in `composeCap` (`DynCap.lean`, `DynCapCore.lean`) an
agent without the capability `chiral` reads its ports, and its ring view (`ringWalk`, the walk out
of the port `0` of its node), off the node's port numbers, so co-located agents always agree on the
clockwise direction. The achiral sources give every agent a private clockwise, fixed for the run,
and co-located agents may disagree: [Mondal2025SimulatingChirality] §2.1 p. 4 ("The agents do not
have any chirality agreement but their clockwise direction is consistent throughout the
execution"); [Agarwalla2018DynamicRings] §2.3 p. 5 and §5.1 p. 8 (No-Chir-Preprocess aligns the
robots with the least-label robot).

This file adds, without changing `DynCap.lean` or `DynCapCore.lean`, the **oriented engine**
(contract of #681, approved 6 Dec 2026):

* the adversary chooses, with the first round, an **orientation bit** `σ i` for every agent, fixed
  for the run (`Parts.CapExecOkO`: `(e.adv t).1 = (e.adv 0).1`);
* an agent with the bit `true` (and without `chiral`; chiral agents ignore the bit, `effOrient`)
  reads the node's ports `0` and `1` swapped (`orientPort`, an involution): in the ports it leaves
  by (`capMoveO` via `orientAct`), in the ports it senses (`present`, `nbr`), in the arrival ports
  (`arrival q = orientPort b (rev v (orientPort b q))`, so the entry port it stores is in its own
  frame), and in its ring view (the walk out of the node port `1`, `ringWalkFrom`);
* under global communication every packet carries the sender's `present`/`nbr` in the sender's own
  frame (ruling (a) of 6 Dec 2026);
* the swap of the ports `0` and `1` is applied on every graph, not only on rings (ruling (b)): only
  the achiral ring variant is meant to be routed through `composeCapOrient`.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| #681 obj. 1: the orientation bit, fixed for the run | `capSystemO`, `Parts.CapExecOkO`, `composeCapOrient` | DEFINED |
| #681 obj. 1: chiral instances unchanged (T1) | `composeCapOrient_chiral` (the two models are equal) | PROVED |
| #681 T2: the new adversary contains the old one | `capTaskO_imp_capTask`, `capTimeBoundO_imp_capTimeBound` | PROVED |
| #681 obj. 3 / T3 (sanity, old reading): co-located agents with equal lights and states stay together | `capStep_colocated_together` | PROVED |
| #681 obj. 3 / T3 (sanity, separation): on a chiral-ported ring with every edge present, two co-located agents with opposite bits end on one node only if neither moved | `capStepO_opposite_apart` | PROVED |
| #681 T4 (sanity): `orientPort false = id`; the walk out of port `1` reverses the walk out of port `0` | `orientPort_false`, `ringWalkFrom_eq_iterate`, `ringWalkFrom_one_reverses` | PROVED |
| #681 obj. 2: routing `dispersion/dynamic-ring-achiral` through `composeCapOrient` | (generator, coordinator 2b patch) | NOT STATED (waits on #361) |

Limits: the label-blindness of T3 is `CapProgram.LabelBlind` of `DynCapCore.lean`; T3 is stated
for one round of the engine (`Common.step`, every agent active), from a configuration where the
agents share a node, a state and their light up to the label (the rooted start of
`Parts.capInitialConf` has this form).
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound
noncomputable section

/-! ## Frames -/

/-- Swap the ports `0` and `1` (the identity when there are fewer than two ports). -/
def swapPorts01 {D : ℕ} (q : Fin D) : Fin D :=
  if h : 2 ≤ D then
    (if q.val = 0 then ⟨1, by omega⟩ else if q.val = 1 then ⟨0, by omega⟩ else q)
  else q

theorem swapPorts01_val {D : ℕ} (hD : 2 ≤ D) (q : Fin D) :
    (swapPorts01 q).val = if q.val = 0 then 1 else if q.val = 1 then 0 else q.val := by
  unfold swapPorts01
  split_ifs <;> rfl

theorem swapPorts01_swapPorts01 {D : ℕ} (q : Fin D) : swapPorts01 (swapPorts01 q) = q := by
  by_cases hD : 2 ≤ D
  · apply Fin.ext
    have hq := q.isLt
    rw [swapPorts01_val hD, swapPorts01_val hD]
    by_cases h0 : q.val = 0
    · simp [h0]
    · by_cases h1 : q.val = 1
      · simp [h1]
      · simp [h0, h1]
  · unfold swapPorts01
    simp [hD]

/-- **The port `q` of an agent with the orientation bit `b`**, as a port of the node. -/
def orientPort {D : ℕ} : Bool → Fin D → Fin D
  | false, q => q
  | true, q => swapPorts01 q

/-- (T4) The bit `false` reads the node's ports. -/
@[simp] theorem orientPort_false {D : ℕ} (q : Fin D) : orientPort false q = q := rfl

@[simp] theorem orientPort_true {D : ℕ} (q : Fin D) : orientPort true q = swapPorts01 q := rfl

theorem orientPort_involutive {D : ℕ} (b : Bool) (q : Fin D) :
    orientPort b (orientPort b q) = q := by
  cases b
  · rfl
  · exact swapPorts01_swapPorts01 q

/-- The action of the agent, in the node's ports. -/
def orientAct {D : ℕ} (b : Bool) : AgentAct (Fin D) → AgentAct (Fin D)
  | .leave q => .leave (orientPort b q)
  | .stay => .stay
  | .terminate => .terminate

@[simp] theorem orientAct_false {D : ℕ} (a : AgentAct (Fin D)) : orientAct false a = a := by
  cases a <;> rfl

/-- The node port the ring view of an agent starts from. -/
def orientStart (D : ℕ) : Bool → ℕ
  | false => 0
  | true => if 2 ≤ D then 1 else 0

/-- **The effective bit**: chiral agents ignore the adversary's bit. -/
def effOrient (caps : DynCaps) {k : ℕ} (σ : Fin k → Bool) (i : Fin k) : Bool :=
  !caps.chiral && σ i

theorem effOrient_chiral {caps : DynCaps} (hc : caps.chiral = true) {k : ℕ} (σ : Fin k → Bool)
    (i : Fin k) : effOrient caps σ i = false := by
  simp [effOrient, hc]

theorem effOrient_const_false (caps : DynCaps) {k : ℕ} (i : Fin k) :
    effOrient caps (fun _ => false) i = false := by
  simp [effOrient]

theorem effOrient_achiral {caps : DynCaps} (hc : caps.chiral = false) {k : ℕ} (σ : Fin k → Bool)
    (i : Fin k) : effOrient caps σ i = σ i := by
  simp [effOrient, hc]

/-- The walk round a ring from `v`, out of its port `p` (`ringWalk` is the walk out of `0`). -/
def ringWalkFrom (w : GraphAgentInstance) (v : Fin w.n) (p : ℕ) : ℕ → Fin w.n × ℕ
  | 0 => (v, p)
  | d + 1 => ringStep w (ringWalkFrom w v p d).1 (ringWalkFrom w v p d).2

theorem ringWalkFrom_zero_port (w : GraphAgentInstance) (v : Fin w.n) :
    ringWalkFrom w v 0 = ringWalk w v := by
  funext d
  induction d with
  | zero => rfl
  | succ d ih =>
    show ringStep w (ringWalkFrom w v 0 d).1 (ringWalkFrom w v 0 d).2 =
      ringStep w (ringWalk w v d).1 (ringWalk w v d).2
    rw [ih]

/-! ## The oriented engine -/

/-- The ring view along the walk `W` (as in `capLook`): the weak multiplicity of every node and
whether the edge to it is present. -/
def capRingList (w : GraphAgentInstance) {k : ℕ} {M : Type} (c : Fin k → Fin w.n × M)
    (G : SimpleGraph (Fin w.n)) (W : ℕ → Fin w.n × ℕ) : List (ℕ × Bool) := by
  classical
  exact (List.range (w.n - 1)).map fun d =>
    (min 2 (capAgentsAt w c (W (d + 1)).1).card, decide (G.Adj (W d).1 (W (d + 1)).1))

/-- **The view of agent `i`** in the oriented engine: as `capLook`, read in the agent's frame
`effOrient caps σ i`; the packets of global communication carry each sender's frame. -/
def capLookO (caps : DynCaps) (w : GraphAgentInstance) {k d : ℕ} {R : Type} (σ : Fin k → Bool)
    (G : SimpleGraph (Fin w.n)) (board : Fin w.n → ℕ)
    (c : Fin k → Fin w.n × GraphAgentMem d w.D R) (i : Fin k) :
    CapView (GraphAgentMem d w.D R) w.D := by
  classical
  exact
    let v := (c i).1
    let b := effOrient caps σ i
    let present := fun (x : Fin w.n) (q : Fin w.D) => caps.sensing && portPresent w G x q
    let nbr := fun (x : Fin w.n) (q : Fin w.D) =>
      if caps.hop1 && portPresent w G x q then
        (capAgentsAt w c (w.G.nbr x q)).val.map fun a => (c a).2
      else 0
    { base :=
        { entry := (c i).2.mem.entry
        , degree := w.G.degree v
        , arrival := fun q => orientPort b (w.G.rev v (orientPort b q))
        , own := (c i).2
        , others := capLightsAt w c v i
        , board := board v
        , extra := (capAgentsAt w c v).card }
    , present := fun q => present v (orientPort b q)
    , nbr := fun q => nbr v (orientPort b q)
    , global := if caps.global then
        Finset.univ.val.map fun j =>
          ⟨(c j).2, capLightsAt w c (c j).1 j,
            fun q => present (c j).1 (orientPort (effOrient caps σ j) q),
            fun q => nbr (c j).1 (orientPort (effOrient caps σ j) q)⟩
      else 0
    , ring := if caps.ring then capRingList w c G (ringWalkFrom w v (orientStart w.D b)) else [] }

/-- **The oriented system**: the adversary's choice is the orientation bits and the round's
environment. -/
def capSystemO (caps : DynCaps) (w : GraphAgentInstance) (u : CapProgram) (k : ℕ) :
    Common.System (Fin k) where
  Pos := Fin w.n
  Light := u.Mem w.D
  Snap := CapView (u.Mem w.D) w.D
  Act := AgentAct (Fin w.D)
  Adv := (Fin k → Bool) × AgentEnv (Fin w.n) ℕ (SimpleGraph (Fin w.n))
  look := fun a c i => capLookO caps w a.1 a.2.extra a.2.board c i
  move := fun a c i act => capMove w a.2.extra (c i).1 (orientAct (effOrient caps a.1 i) act)

/-- The algorithm of a program in the oriented system (as `CapProgram.toAlgorithm`). -/
def capAlgorithmO (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) (k : ℕ) :
    Common.Algorithm (capSystemO caps w u k) (Fin u.states) where
  init := u.init
  initLight := u.initLight w.D
  compute := fun s v =>
    let out := u.compute w.D s v
    (out.1, { out.2.1 with label := v.base.own.label }, out.2.2)

/-- A run of the team of the instance in the oriented engine. -/
abbrev CapRunO (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) :=
  Common.RelaxedExecution (capSystemO caps w u w.team) (capAlgorithmO caps u w w.team)

/-- Dispersed from the round `r` on (as `CapRun.DispersedFrom`). -/
def CapRunO.DispersedFrom {caps : DynCaps} {u : CapProgram} {w : GraphAgentInstance}
    (e : CapRunO caps u w) (r : ℕ) : Prop :=
  Function.Injective (fun i => (e.conf r i).1.1) ∧ ∀ t ≥ r, ∀ i, (e.conf t i).1.1 = (e.conf r i).1.1

def Parts.capInitialConfO (X : Parts) (_axes : GraphAgentAxes) (caps : DynCaps) (u : CapProgram)
    (w : GraphAgentInstance) : Common.Configuration (capSystemO caps w u w.team) (Fin u.states) :=
  fun i =>
    let m := u.initLight w.D
    ((w.start i, ⟨m.mem, X.ids.visible w i, m.reg⟩), u.init)

/-- **The runs the axes admit** in the oriented engine: those of `Parts.CapExecOk`, and the
orientation bits are fixed for the run. -/
def Parts.CapExecOkO (X : Parts) (graphs : GraphReading) (_axes : GraphAgentAxes) {caps : DynCaps}
    {u : CapProgram} {w : GraphAgentInstance} (e : CapRunO caps u w) : Prop :=
  Common.NoFaults e ∧
    (X.nodeMemory.isNone → ∀ t v, (e.adv t).2.board v = 0) ∧
    (X.start.isSimultaneous → e.sched 0 = Set.univ) ∧
    graphs w (fun t => (e.adv t).2.extra) ∧
    ∀ t, (e.adv t).1 = (e.adv 0).1

def Parts.CapAdmittedO (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes)
    (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) (e : CapRunO caps u w) : Prop :=
  X.timing.predicate e.sched ∧ e.conf 0 = X.capInitialConfO axes caps u w ∧
    X.CapExecOkO graphs axes e

def Parts.capUsedRegsO (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes)
    (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) : Set (RegType u.usesReg) :=
  {r | ∃ (e : CapRunO caps u w) (t : ℕ) (i : Fin w.team),
      X.CapAdmittedO graphs axes caps u w e ∧ (e.conf t i).1.2.reg = r}

noncomputable def Parts.capUsedMemoryO (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes)
    (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) :
    Finset (Fin u.states × Fin u.dataStates × Option (Fin w.D)) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (e : CapRunO caps u w) (t : ℕ) (i : Fin w.team), X.CapAdmittedO graphs axes caps u w e ∧
      ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) = x

noncomputable def Parts.capBitsO (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes)
    (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) : ℕ :=
  Nat.clog 2 (X.capUsedMemoryO graphs axes caps u w).card +
    sSup ((regSize u.usesReg) '' X.capUsedRegsO graphs axes caps u w)

def Parts.capTaskO (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes) (caps : DynCaps)
    (u : CapProgram) (w : GraphAgentInstance) : Prop :=
  BddAbove ((regSize u.usesReg) '' X.capUsedRegsO graphs axes caps u w) ∧
    ∀ e : CapRunO caps u w, X.CapAdmittedO graphs axes caps u w e → ∃ r, e.DispersedFrom r

def Parts.CapTimeBoundO (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes)
    (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) (t : ℕ) : Prop :=
  ∀ e : CapRunO caps u w, X.CapAdmittedO graphs axes caps u w e →
    ∃ r ≤ execDelay e + t, e.DispersedFrom r

noncomputable def Parts.capTimeO (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes)
    (caps : DynCaps) (u : CapProgram) (w : GraphAgentInstance) : ℕ := by
  classical
  exact if h : ∃ t, X.CapTimeBoundO graphs axes caps u w t then Nat.find h else 0

/-- **The capability model with per-agent orientation**: as `composeCap`, over the oriented
engine. -/
noncomputable def composeCapOrient (graphs : GraphReading) (X : Parts) (caps : DynCaps)
    (counted : Bool) (axes : GraphAgentAxes) (goal : GraphAgentGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := GraphAgentInstance
  Algo := CapProgram
  goal u w := X.capTaskO graphs axes caps u w
  Solves u w := X.capTaskO graphs axes caps u w
  team w := w.team
  size w := instanceSize w
  edges w := instanceEdges w
  degree w := w.D
  agents _ := 0
  colours _ := 0
  bits u w := X.capBitsO graphs axes caps u w + (if counted then capLabelCharge u w else 0)
  time u w := X.capTimeO graphs axes caps u w
  admits _ w := X.instanceOk axes w ∧ (caps.chiral = true → PortsChiral w)
  timeBounded u w := ∃ t, X.CapTimeBoundO graphs axes caps u w t
  teamAt _ w := w.team
  coloursAt u _ := u.dataStates
  diameter w := graphDiameter w.H

/-! ## The old engine is the oriented engine with every bit `false` -/

theorem capLookO_eq_capLook (caps : DynCaps) (w : GraphAgentInstance) {k d : ℕ} {R : Type}
    (σ : Fin k → Bool) (hσ : ∀ i, effOrient caps σ i = false) (G : SimpleGraph (Fin w.n))
    (board : Fin w.n → ℕ) (c : Fin k → Fin w.n × GraphAgentMem d w.D R) (i : Fin k) :
    capLookO caps w σ G board c i = capLook caps w G board c i := by
  unfold capLookO capLook
  rw [hσ i]
  dsimp only [orientStart]
  rw [ringWalkFrom_zero_port]
  simp only [hσ, orientPort_false]
  rfl

theorem stepO_eq (caps : DynCaps) (w : GraphAgentInstance) (u : CapProgram) (k : ℕ)
    (s : Set (Fin k)) (a : (Fin k → Bool) × AgentEnv (Fin w.n) ℕ (SimpleGraph (Fin w.n)))
    (ha : ∀ i, effOrient caps a.1 i = false)
    (c : Common.Configuration (capSystemO caps w u k) (Fin u.states)) :
    Common.step (capSystemO caps w u k) (capAlgorithmO caps u w k) s a c =
      Common.step (capSystem caps w u k) (u.toAlgorithm caps w k) s a.2 c := by
  funext i
  simp only [Common.step, capSystemO, capSystem, capAlgorithmO, CapProgram.toAlgorithm,
    capLookO_eq_capLook caps w a.1 ha, ha, orientAct_false]

section runs

variable {caps : DynCaps} {u : CapProgram} {w : GraphAgentInstance}

/-- An old run, with every orientation bit `false`. -/
def liftRun (e : CapRun caps u w) : CapRunO caps u w where
  conf := e.conf
  sched := e.sched
  adv := fun t => (fun _ => false, e.adv t)

/-- An oriented run, its bits forgotten. -/
def dropRun (e : CapRunO caps u w) : CapRun caps u w where
  conf := e.conf
  sched := e.sched
  adv := fun t => (e.adv t).2

theorem follows_lift (e : CapRun caps u w) (t : ℕ) (i : Fin w.team) :
    (liftRun e).FollowsStep t i ↔ e.FollowsStep t i := by
  unfold Common.RelaxedExecution.FollowsStep
  rw [stepO_eq caps w u w.team _ ((liftRun e).adv t) (fun i => effOrient_const_false caps i)]
  rfl

theorem follows_drop (hc : caps.chiral = true) (e : CapRunO caps u w) (t : ℕ) (i : Fin w.team) :
    (dropRun e).FollowsStep t i ↔ e.FollowsStep t i := by
  unfold Common.RelaxedExecution.FollowsStep
  rw [stepO_eq caps w u w.team _ (e.adv t) (fun i => effOrient_chiral hc _ i)]
  rfl

theorem admitted_lift (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes)
    (e : CapRun caps u w) (h : X.CapAdmitted graphs axes caps u w e) :
    X.CapAdmittedO graphs axes caps u w (liftRun e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, fun t i => (follows_lift e t i).2 (h3 t i), h4, h5, h6, fun _ => rfl⟩

theorem admitted_drop (hc : caps.chiral = true) (X : Parts) (graphs : GraphReading)
    (axes : GraphAgentAxes) (e : CapRunO caps u w) (h : X.CapAdmittedO graphs axes caps u w e) :
    X.CapAdmitted graphs axes caps u w (dropRun e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨h1, h2, fun t i => (follows_drop hc e t i).2 (h3 t i), h4, h5, h6⟩

theorem execDelay_lift (e : CapRun caps u w) : execDelay (liftRun e) = execDelay e := rfl

theorem execDelay_drop (e : CapRunO caps u w) : execDelay (dropRun e) = execDelay e := rfl

end runs

section transfer

variable (X : Parts) (graphs : GraphReading) (axes : GraphAgentAxes) (caps : DynCaps)
  (u : CapProgram) (w : GraphAgentInstance)

theorem capUsedRegs_subset_O :
    X.capUsedRegs graphs axes caps u w ⊆ X.capUsedRegsO graphs axes caps u w := by
  rintro r ⟨e, t, i, he, hr⟩
  exact ⟨liftRun e, t, i, admitted_lift X graphs axes e he, hr⟩

/-- **(T2) The oriented task implies the old one**: the bits `false` give the old runs. -/
theorem capTaskO_imp_capTask :
    X.capTaskO graphs axes caps u w → X.capTask graphs axes caps u w := by
  rintro ⟨hb, hd⟩
  refine ⟨hb.mono (Set.image_mono (capUsedRegs_subset_O X graphs axes caps u w)),
    fun e he => ?_⟩
  obtain ⟨r, hr⟩ := hd (liftRun e) (admitted_lift X graphs axes e he)
  exact ⟨r, hr⟩

/-- **(T2) A time bound of the oriented engine is one of the old engine.** -/
theorem capTimeBoundO_imp_capTimeBound (t : ℕ) :
    X.CapTimeBoundO graphs axes caps u w t → X.CapTimeBound graphs axes caps u w t := by
  intro h e he
  obtain ⟨r, hr, hd⟩ := h (liftRun e) (admitted_lift X graphs axes e he)
  exact ⟨r, hr, hd⟩

variable {caps}

theorem capUsedRegsO_eq (hc : caps.chiral = true) :
    X.capUsedRegsO graphs axes caps u w = X.capUsedRegs graphs axes caps u w := by
  refine Set.Subset.antisymm ?_ (capUsedRegs_subset_O X graphs axes caps u w)
  rintro r ⟨e, t, i, he, hr⟩
  exact ⟨dropRun e, t, i, admitted_drop hc X graphs axes e he, hr⟩

theorem capUsedMemoryO_eq (hc : caps.chiral = true) :
    X.capUsedMemoryO graphs axes caps u w = X.capUsedMemory graphs axes caps u w := by
  ext x
  simp only [Parts.capUsedMemoryO, Parts.capUsedMemory, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨e, t, i, he, hx⟩
    exact ⟨dropRun e, t, i, admitted_drop hc X graphs axes e he, hx⟩
  · rintro ⟨e, t, i, he, hx⟩
    exact ⟨liftRun e, t, i, admitted_lift X graphs axes e he, hx⟩

theorem capBitsO_eq (hc : caps.chiral = true) :
    X.capBitsO graphs axes caps u w = X.capBits graphs axes caps u w := by
  unfold Parts.capBitsO Parts.capBits
  rw [capUsedMemoryO_eq X graphs axes u w hc, capUsedRegsO_eq X graphs axes u w hc]

theorem capTaskO_iff (hc : caps.chiral = true) :
    X.capTaskO graphs axes caps u w ↔ X.capTask graphs axes caps u w := by
  refine ⟨capTaskO_imp_capTask X graphs axes caps u w, ?_⟩
  rintro ⟨hb, hd⟩
  refine ⟨by rwa [capUsedRegsO_eq X graphs axes u w hc], fun e he => ?_⟩
  obtain ⟨r, hr⟩ := hd (dropRun e) (admitted_drop hc X graphs axes e he)
  exact ⟨r, hr⟩

theorem capTimeBoundO_iff (hc : caps.chiral = true) (t : ℕ) :
    X.CapTimeBoundO graphs axes caps u w t ↔ X.CapTimeBound graphs axes caps u w t := by
  refine ⟨capTimeBoundO_imp_capTimeBound X graphs axes caps u w t, ?_⟩
  intro h e he
  obtain ⟨r, hr, hd⟩ := h (dropRun e) (admitted_drop hc X graphs axes e he)
  exact ⟨r, hr, hd⟩

theorem capTimeO_eq (hc : caps.chiral = true) :
    X.capTimeO graphs axes caps u w = X.capTime graphs axes caps u w := by
  have hfun : X.CapTimeBoundO graphs axes caps u w = X.CapTimeBound graphs axes caps u w :=
    funext fun t => propext (capTimeBoundO_iff X graphs axes u w hc t)
  unfold Parts.capTimeO Parts.capTime
  rw [hfun]

end transfer

/-- **(T1) On chiral agents the oriented model is the old model**: `composeCapOrient` and
`composeCap` are equal when `caps.chiral = true` (the bits are ignored). -/
theorem composeCapOrient_chiral (graphs : GraphReading) (X : Parts) (caps : DynCaps)
    (counted : Bool) (axes : GraphAgentAxes) (goal : GraphAgentGoal) (hc : caps.chiral = true) :
    composeCapOrient graphs X caps counted axes goal = composeCap graphs X caps counted axes goal := by
  have hT := fun u w => capTaskO_iff X graphs axes u w hc
  have hB := fun u w => capBitsO_eq X graphs axes u w hc
  have hTB := fun u w => capTimeBoundO_iff X graphs axes u w hc
  have hTi := fun u w => capTimeO_eq X graphs axes u w hc
  unfold composeCapOrient composeCap
  simp only [hT, hB, hTB, hTi]

/-! ## Sanity facts (T3, T4) -/

section sanity

theorem capAgentsAt_of_all {k : ℕ} {M : Type} (w : GraphAgentInstance) (c : Fin k → Fin w.n × M)
    (v : Fin w.n) (hpos : ∀ a, (c a).1 = v) (y : Fin w.n) :
    capAgentsAt w c y = if y = v then Finset.univ else ∅ := by
  classical
  ext a
  by_cases hy : y = v
  · subst hy; simp [capAgentsAt, hpos a]
  · simp [capAgentsAt, hpos a, hy, Ne.symm hy]

theorem capLightsAt_map_erase {k d : ℕ} {R : Type} (w : GraphAgentInstance)
    (c : Fin k → Fin w.n × GraphAgentMem d w.D R) (v : Fin w.n) (i i0 : Fin k)
    (hpos : ∀ a, (c a).1 = v)
    (hl : ∀ a, eraseLabelLight (c a).2 = eraseLabelLight (c i0).2) :
    (capLightsAt w c v i).map eraseLabelLight =
      Multiset.replicate (k - 1) (eraseLabelLight (c i0).2) := by
  classical
  have hall : capAgentsAt w c v = Finset.univ := by
    simp [capAgentsAt_of_all w c v hpos v]
  unfold capLightsAt
  rw [hall, Multiset.map_map]
  have hf : (eraseLabelLight ∘ fun a => (c a).2) = fun _ => eraseLabelLight (c i0).2 :=
    funext fun a => hl a
  rw [hf, Multiset.map_const']
  congr 1
  simp [Finset.filter_ne']

/-- Co-located agents with the same frame, lights equal up to the label, see the same view up to
the labels. -/
theorem capLookO_erase_eq_same_frame (caps : DynCaps) (w : GraphAgentInstance) {k d : ℕ}
    {R : Type} (σ : Fin k → Bool) (G : SimpleGraph (Fin w.n)) (board : Fin w.n → ℕ)
    (c : Fin k → Fin w.n × GraphAgentMem d w.D R) (v : Fin w.n) (hpos : ∀ a, (c a).1 = v)
    (hl : ∀ a b, eraseLabelLight (c a).2 = eraseLabelLight (c b).2) (i j : Fin k)
    (hb : effOrient caps σ i = effOrient caps σ j) :
    (capLookO caps w σ G board c i).eraseLabels = (capLookO caps w σ G board c j).eraseLabels := by
  have hmem : (c i).2.mem = (c j).2.mem := by
    have h := congrArg AgentLight.mem (hl i j)
    exact h
  have hoth : (capLightsAt w c v i).map eraseLabelLight =
      (capLightsAt w c v j).map eraseLabelLight := by
    rw [capLightsAt_map_erase w c v i j hpos (fun a => hl a j),
      capLightsAt_map_erase w c v j j hpos (fun a => hl a j)]
  unfold capLookO CapView.eraseLabels
  simp only [hpos, hb, hmem, hoth, hl i j]

theorem act_eq_of_erase (u : CapProgram) (hu : u.LabelBlind) (D : ℕ) (s : Fin u.states)
    (v1 v2 : CapView (u.Mem D) D) (h : v1.eraseLabels = v2.eraseLabels) :
    (u.compute D s v1).2.2 = (u.compute D s v2).2.2 := by
  rw [(hu D s v1).2.2, (hu D s v2).2.2, h]

/-- **(T3, old reading) Co-located agents move together.** In the old engine, when all the agents
share a node, a state and their light up to the label, every label-blind program sends them, in a
round where all are active, to one node (they read the same view in the node's ports). -/
theorem capStep_colocated_together (caps : DynCaps) (w : GraphAgentInstance) (u : CapProgram)
    (k : ℕ) (hu : u.LabelBlind) (env : AgentEnv (Fin w.n) ℕ (SimpleGraph (Fin w.n)))
    (c : Common.Configuration (capSystem caps w u k) (Fin u.states)) (v : Fin w.n)
    (hpos : ∀ i, (c i).1.1 = v)
    (hl : ∀ i j, eraseLabelLight (c i).1.2 = eraseLabelLight (c j).1.2)
    (hs : ∀ i j, (c i).2 = (c j).2) (i j : Fin k) :
    (Common.step (capSystem caps w u k) (u.toAlgorithm caps w k) Set.univ env c i).1.1 =
      (Common.step (capSystem caps w u k) (u.toAlgorithm caps w k) Set.univ env c j).1.1 := by
  rw [Common.step_active_position (capSystem caps w u k) (u.toAlgorithm caps w k) Set.univ env c
      (Set.mem_univ i),
    Common.step_active_position (capSystem caps w u k) (u.toAlgorithm caps w k) Set.univ env c
      (Set.mem_univ j)]
  have hv : ∀ a, (capLook caps w env.extra env.board (fun b => (c b).1) a).eraseLabels =
      (capLookO caps w (fun _ => false) env.extra env.board (fun b => (c b).1) a).eraseLabels :=
    fun a => (congrArg CapView.eraseLabels
      (capLookO_eq_capLook caps w _ (fun b => effOrient_const_false caps b) _ _ _ a)).symm
  have hview := capLookO_erase_eq_same_frame caps w (fun _ => false) env.extra env.board
    (fun b => (c b).1) v hpos hl i j
    (by rw [effOrient_const_false, effOrient_const_false])
  show capMove w env.extra (c i).1.1
      (u.compute w.D (c i).2 (capLook caps w env.extra env.board (fun b => (c b).1) i)).2.2 =
    capMove w env.extra (c j).1.1
      (u.compute w.D (c j).2 (capLook caps w env.extra env.board (fun b => (c b).1) j)).2.2
  rw [hpos i, hpos j, hs i j,
    act_eq_of_erase u hu w.D (c j).2 _ _ ((hv i).trans (hview.trans (hv j).symm))]

section ring

variable {w : GraphAgentInstance} (hD : w.D = 2) (hdeg : ∀ x, w.G.degree x = 2)
  (hc : PortsChiral w)
include hD hdeg

theorem portPresent_footprint (x : Fin w.n) (q : Fin w.D) : portPresent w w.H x q = true := by
  unfold portPresent
  have hq := q.isLt
  simp only [decide_eq_true_eq]
  exact ⟨by rw [hdeg]; omega, (w.compat x _).2 ⟨q, by rw [hdeg]; omega, rfl⟩⟩

theorem nbr_ne (x : Fin w.n) (q : Fin w.D) : w.G.nbr x q ≠ x := by
  have hq := q.isLt
  have h : w.H.Adj x (w.G.nbr x q) := (w.compat x _).2 ⟨q, by rw [hdeg]; omega, rfl⟩
  exact (w.H.ne_of_adj h).symm

include hc

theorem rev_eq_swap (x : Fin w.n) (q : Fin w.D) : w.G.rev x q = swapPorts01 q := by
  have hq := q.isLt
  have h := hc x q (by rw [hdeg]; omega)
  apply Fin.ext
  rw [swapPorts01_val (by omega)]
  split_ifs <;> omega

theorem arrival_frame (b : Bool) (x : Fin w.n) (q : Fin w.D) :
    orientPort b (w.G.rev x (orientPort b q)) = w.G.rev x q := by
  cases b
  · rfl
  · simp only [orientPort_true, rev_eq_swap hD hdeg hc, swapPorts01_swapPorts01]

/-- (T4) **The walk out of the port `p` is the iterate of the neighbour through `p`.** -/
theorem ringWalkFrom_eq_iterate (v : Fin w.n) (p : ℕ) (hp : p < w.D) (d : ℕ) :
    ringWalkFrom w v p d = ((fun x => w.G.nbr x ⟨p, hp⟩)^[d] v, p) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show ringStep w (ringWalkFrom w v p d).1 (ringWalkFrom w v p d).2 = _
    rw [ih, Function.iterate_succ_apply']
    unfold ringStep
    simp only [hp, ↓reduceDIte]
    have h1 := hc ((fun x => w.G.nbr x ⟨p, hp⟩)^[d] v) ⟨p, hp⟩ (by rw [hdeg]; omega)
    refine Prod.ext rfl ?_
    dsimp only
    split_ifs <;> simp at h1 <;> omega

theorem nbr_nbr_swap (x : Fin w.n) (p q : Fin w.D) (hpq : p.val + q.val = 1) :
    w.G.nbr (w.G.nbr x p) q = x := by
  have hp := p.isLt
  have hs := w.G.rev_spec x p (by rw [hdeg]; omega)
  have hr := hc x p (by rw [hdeg]; omega)
  have : w.G.rev x p = q := Fin.ext (by omega)
  rwa [this] at hs

/-- (T4) **The walk out of the port `1` reverses the walk out of the port `0`**: `d` steps out of
the port `1` from where `d` steps out of the port `0` ended lead back to the start. -/
theorem ringWalkFrom_one_reverses (v : Fin w.n) (d : ℕ) :
    (ringWalkFrom w (ringWalkFrom w v 0 d).1 1 d).1 = v := by
  have h0 : 0 < w.D := by omega
  have h1 : 1 < w.D := by omega
  rw [ringWalkFrom_eq_iterate hD hdeg hc v 0 h0, ringWalkFrom_eq_iterate hD hdeg hc _ 1 h1]
  exact Function.LeftInverse.iterate
    (fun x => nbr_nbr_swap hD hdeg hc x ⟨0, h0⟩ ⟨1, h1⟩ rfl) d v

theorem walk_fixed_iff (v : Fin w.n) (b : Bool) (m : ℕ) :
    (ringWalkFrom w v (orientStart w.D b) m).1 = v ↔ (ringWalkFrom w v 0 m).1 = v := by
  cases b
  · rfl
  · have h0 : 0 < w.D := by omega
    have h1 : 1 < w.D := by omega
    have hs : orientStart w.D true = 1 := by simp [orientStart, hD]
    rw [hs, ringWalkFrom_eq_iterate hD hdeg hc v 0 h0, ringWalkFrom_eq_iterate hD hdeg hc v 1 h1]
    dsimp only
    have l01 : Function.LeftInverse (fun x => w.G.nbr x ⟨1, h1⟩) (fun x => w.G.nbr x ⟨0, h0⟩) :=
      fun x => nbr_nbr_swap hD hdeg hc x ⟨0, h0⟩ ⟨1, h1⟩ rfl
    have l10 : Function.LeftInverse (fun x => w.G.nbr x ⟨0, h0⟩) (fun x => w.G.nbr x ⟨1, h1⟩) :=
      fun x => nbr_nbr_swap hD hdeg hc x ⟨1, h1⟩ ⟨0, h0⟩ rfl
    constructor
    · intro h
      have := l10.iterate m v
      rw [h] at this
      exact this
    · intro h
      have := l01.iterate m v
      rw [h] at this
      exact this

theorem walk_adj (v : Fin w.n) (b : Bool) (d : ℕ) :
    w.H.Adj (ringWalkFrom w v (orientStart w.D b) d).1
      (ringWalkFrom w v (orientStart w.D b) (d + 1)).1 := by
  have hb : orientStart w.D b < w.D := by cases b <;> simp [orientStart, hD]
  rw [ringWalkFrom_eq_iterate hD hdeg hc v _ hb, ringWalkFrom_eq_iterate hD hdeg hc v _ hb]
  dsimp only
  rw [Function.iterate_succ_apply']
  exact (w.compat _ _).2 ⟨_, by rw [hdeg]; omega, rfl⟩

/-- On a chiral-ported ring whose edges are all present, co-located agents with lights equal up to
the label see the same view up to the labels **whatever their frames**. -/
theorem capLookO_erase_eq_ring (caps : DynCaps) {k d : ℕ} {R : Type} (σ σ' : Fin k → Bool)
    (board : Fin w.n → ℕ) (c : Fin k → Fin w.n × GraphAgentMem d w.D R) (v : Fin w.n)
    (hpos : ∀ a, (c a).1 = v) (hl : ∀ a b, eraseLabelLight (c a).2 = eraseLabelLight (c b).2)
    (i j : Fin k) :
    (capLookO caps w σ w.H board c i).eraseLabels =
      (capLookO caps w σ' w.H board c j).eraseLabels := by
  classical
  have hmem : (c i).2.mem = (c j).2.mem := by
    have h := congrArg AgentLight.mem (hl i j)
    exact h
  have hoth : (capLightsAt w c v i).map eraseLabelLight =
      (capLightsAt w c v j).map eraseLabelLight := by
    rw [capLightsAt_map_erase w c v i j hpos (fun a => hl a j),
      capLightsAt_map_erase w c v j j hpos (fun a => hl a j)]
  have hpres := portPresent_footprint hD hdeg
  have hempty : ∀ q, capAgentsAt w c (w.G.nbr v q) = ∅ := fun q => by
    simp [capAgentsAt_of_all w c v hpos, nbr_ne hD hdeg v q]
  have hcard : ∀ y, (capAgentsAt w c y).card = if y = v then k else 0 := fun y => by
    rw [capAgentsAt_of_all w c v hpos]
    split_ifs <;> simp
  have hring : ∀ b, capRingList w c w.H (ringWalkFrom w v (orientStart w.D b)) =
      capRingList w c w.H (ringWalkFrom w v 0) := fun b => by
    unfold capRingList
    apply List.map_congr_left
    intro m _
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [hcard, hcard]
      simp only [walk_fixed_iff hD hdeg hc v b (m + 1)]
    · exact decide_eq_decide.2
        ⟨fun _ => walk_adj hD hdeg hc v false m, fun _ => walk_adj hD hdeg hc v b m⟩
  have harr := arrival_frame hD hdeg hc
  unfold capLookO CapView.eraseLabels
  simp only [hpos, hmem, hoth, hl i j, hpres, harr, hempty, hring, Bool.and_true,
    Finset.empty_val, Multiset.map_zero, ite_self]

/-- **(T3, separation) Opposite frames split co-located agents.** On a ring whose ports are chiral
(`PortsChiral`, two ports at every node, `D = 2`), in a round whose graph has every edge, two
achiral co-located agents with opposite orientation bits, the same state and the same light up to
the label, running a label-blind program, end the round on one node only if neither moved. In the
old reading they always end on one node (`capStep_colocated_together`). -/
theorem capStepO_opposite_apart (caps : DynCaps) (hchir : caps.chiral = false) (u : CapProgram)
    (hu : u.LabelBlind) (σ : Fin 2 → Bool) (hσ : σ 0 ≠ σ 1)
    (env : AgentEnv (Fin w.n) ℕ (SimpleGraph (Fin w.n))) (hG : env.extra = w.H)
    (c : Common.Configuration (capSystemO caps w u 2) (Fin u.states)) (v : Fin w.n)
    (hpos : ∀ i, (c i).1.1 = v)
    (hl : ∀ i j, eraseLabelLight (c i).1.2 = eraseLabelLight (c j).1.2)
    (hs : ∀ i j, (c i).2 = (c j).2)
    (heq : (Common.step (capSystemO caps w u 2) (capAlgorithmO caps u w 2) Set.univ (σ, env) c
        0).1.1 =
      (Common.step (capSystemO caps w u 2) (capAlgorithmO caps u w 2) Set.univ (σ, env) c 1).1.1) :
    (Common.step (capSystemO caps w u 2) (capAlgorithmO caps u w 2) Set.univ (σ, env) c 0).1.1 = v ∧
      (Common.step (capSystemO caps w u 2) (capAlgorithmO caps u w 2) Set.univ (σ, env) c 1).1.1 =
        v := by
  rw [Common.step_active_position (capSystemO caps w u 2) (capAlgorithmO caps u w 2) Set.univ
      (σ, env) c (Set.mem_univ 0),
    Common.step_active_position (capSystemO caps w u 2) (capAlgorithmO caps u w 2) Set.univ
      (σ, env) c (Set.mem_univ 1)] at heq ⊢
  have hview := capLookO_erase_eq_ring hD hdeg hc caps σ σ env.board (fun b => (c b).1) v hpos hl
    1 0
  have hact : (u.compute w.D (c 1).2 (capLookO caps w σ w.H env.board (fun b => (c b).1) 1)).2.2 =
      (u.compute w.D (c 0).2 (capLookO caps w σ w.H env.board (fun b => (c b).1) 0)).2.2 := by
    rw [hs 1 0]
    exact act_eq_of_erase u hu w.D (c 0).2 _ _ hview
  change capMove w env.extra (c 0).1.1 (orientAct (effOrient caps σ 0)
        (u.compute w.D (c 0).2 (capLookO caps w σ env.extra env.board (fun b => (c b).1) 0)).2.2) =
      capMove w env.extra (c 1).1.1 (orientAct (effOrient caps σ 1)
        (u.compute w.D (c 1).2 (capLookO caps w σ env.extra env.board (fun b => (c b).1) 1)).2.2)
    at heq
  change capMove w env.extra (c 0).1.1 (orientAct (effOrient caps σ 0)
        (u.compute w.D (c 0).2 (capLookO caps w σ env.extra env.board (fun b => (c b).1) 0)).2.2) =
      v ∧ capMove w env.extra (c 1).1.1 (orientAct (effOrient caps σ 1)
        (u.compute w.D (c 1).2 (capLookO caps w σ env.extra env.board (fun b => (c b).1) 1)).2.2) =
      v
  rw [hG] at heq ⊢
  rw [hact] at heq ⊢
  rw [hpos 0, hpos 1, effOrient_achiral hchir, effOrient_achiral hchir] at heq ⊢
  generalize (u.compute w.D (c 0).2 (capLookO caps w σ w.H env.board (fun b => (c b).1) 0)).2.2
    = a at heq ⊢
  have hmove : ∀ q : Fin w.D, capMove w w.H v (.leave q) = w.G.nbr v q := fun q => by
    have hq := q.isLt
    have h1 : q.val < w.G.degree v := by rw [hdeg]; omega
    have h2 : w.H.Adj v (w.G.nbr v q) := (w.compat v _).2 ⟨q, h1, rfl⟩
    unfold capMove
    simp [h1, h2]
  have hne : ∀ q : Fin w.D, w.G.nbr v q ≠ w.G.nbr v (swapPorts01 q) := fun q => by
    have hq := q.isLt
    have hsv := swapPorts01_val (show 2 ≤ w.D by omega) q
    refine w.G.nbr_inj v _ _ (by rw [hdeg]; omega) (by rw [hdeg]; have := (swapPorts01 q).isLt; omega)
      (fun h => ?_)
    have := congrArg Fin.val h
    rw [hsv] at this
    split_ifs at this <;> omega
  cases a with
  | stay => exact ⟨by cases σ 0 <;> rfl, by cases σ 1 <;> rfl⟩
  | terminate => exact ⟨by cases σ 0 <;> rfl, by cases σ 1 <;> rfl⟩
  | leave q =>
    exfalso
    revert heq
    cases h0 : σ 0 <;> cases h1 : σ 1
    · exact absurd (h0.trans h1.symm) hσ
    · simp only [orientAct, orientPort_false, orientPort_true, hmove]
      exact hne q
    · simp only [orientAct, orientPort_false, orientPort_true, hmove]
      exact fun h => hne q h.symm
    · exact absurd (h0.trans h1.symm) hσ

end ring

end sanity

end
end MobilityMatters.Assemble.GraphAgents.Compose

