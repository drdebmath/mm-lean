module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.EventCore
public import MobilityMatters.Assemble.Plane.Uniform
public import MobilityMatters.Formalization.TeamFromInstance.Construction
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Start
public import MobilityMatters.Assemble.Plane.Assumptions.Model.FramePersistence
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Goal

@[expose] public section

/-!
# The assembler of the model "robots in the plane", composed from the parts (13 Nov 2026)

The split of the plane engine by assumption (`ownscratch/assumption-split-plane/`).  A variant's
model is built from

* the **axes record**, for the **type layer** only (`Assemble/Plane/Core.lean`): the programs
  `PlaneProgram axes k` and the runs `PlaneRun axes alg` are indexed by the whole record, because
  the state, the light and the view of a program and the *Look* of the system read several axes at
  once;
* the **readings** (`Readings`): every proposition and measure the model states — the well-formed
  instances, the admissible programs, the constraints of the scheduler, the frames and the faults on
  a round run, the goal on a run and from a time on, the colours scored, the event guard, and the
  **event branch** (`EventReadings`, the event runs of the `async` value).

`modelOf` builds the model from readings and matches on no value.  The readings of the **parts**
(`Parts.readings`) are written in the old engine's order and nesting, each conjunct being the
meaning of the axis the old engine read there, so that the old `assemble` is `modelOf` at its own
readings **by `rfl`** and equal to `compose` at the parts of its axes for every axes record
(`SplitCheck.lean`).

**The event branch (Stage C1).**  The event runs themselves (the paths with the routing field
`keepLight`, the runs of a program, the crash data, the termination with the routing field
`terminate`, the epochs) are a type layer like the round runs, indexed by the whole axes record:
`Assemble/Plane/EventCore.lean`.  What a variant asks of an event run is read from the parts
(`Parts.eventAdmitted`, `Parts.events`): the frames' group under the unit of distance of the axes,
the faults' budget, the fairness of the correct robots (with termination), and the goal's event
reading (`holdsEv`, `holdsEvFrom`, read with the faults meaning).  So the event semantics does not
read every axis at once: it reads the frames, the faults and the goal, as the round branch does, and
`compose` takes no argument filled from the old engine.
-/

namespace MobilityMatters.Assemble.Plane.Compose

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Assumptions

noncomputable section

/-- The **parts** of a variant: one meaning per axis, and the goal of the family. -/
structure Parts where
  body : Model.Body.Meaning
  scheduler : Model.Scheduler.Meaning
  memory : Model.Memory.Meaning
  frames : Model.Frames.Meaning
  movement : Model.Movement.Meaning
  multiplicity : Model.Multiplicity.Meaning
  visibility : Model.Visibility.Meaning
  opacity : Model.Opacity.Meaning
  faults : Model.Faults.Meaning
  algorithm : Model.Algorithm.Meaning
  ids : Model.Ids.Meaning
  goal : Family.Goal.Meaning
  /-- **The start condition** of the variant (25 Nov 2026, hub task 374, engine finding PE1): an
  instance condition on the initial configuration, read only by the readings' `wellFormed`, where
  it guards the goal's start condition (`StartCondition.guard`).  `.any` (the default, and the
  value of `partsOf axes goal` for every axes): no condition, and the reading is the goal's start
  condition itself, definitionally.  `.distinct`: pairwise distinct positions (the "plain" start
  of [Cieliebak2012Gathering] §1.3 p. 832); `.atMostOneMultiplicity`: at most one multiplicity
  point ([Agmon2006Fault] p. 58).  Routed per variant by the generator into the variant's parts
  (`PLANE_START_CONDITIONS`); not an assumption the survey records, and not an axis: the theorems
  over the parts of arbitrary axes (`partsOf axes goal`) are about the unrestricted start. -/
  startCondition : StartCondition := .any
  /-- **Frame persistence** (hub task 1407, engine finding `PE-frames-per-activation`): whether the
  adversary fixes each robot's frame (axes, unit, chirality: `Frame.similarity`) once for the whole
  run (`.perRun`: [Feletti2023Schedulers] §2.4 p. 4, [Dieudonne2010Leader] §2, [Bose2021Opaque]
  p. 6) or re-chooses it at every activation (`.perActivation`, the default and the reading of
  every variant before this option).  Read by `Parts.framesOkRun` and the round readings' `frames`;
  at the default both are definitionally today's text.  Opted into per variant by the generator
  (`PLANE_FRAME_PERSISTENCE`), never by default. -/
  framePersistence : Model.FramePersistence := .perActivation

/-- Require strict initial separation in addition to the original family start.
The body condition continues to be checked by the readings. -/
def Parts.withStrictFatStart (X : Parts) : Parts :=
  { X with goal := { X.goal with
      start := fun axes vis w => X.goal.start axes vis w ∧ StrictFatConfig w.2.start } }

/-- On a routed goal, check contact over the entire run, including steps before
the time bound. -/
def withContact (rule : Option ContactRule) {k : ℕ} (pos : ℕ → Config k) (goal : Prop) : Prop :=
  match rule with
  | none => goal
  | some rule => goal ∧ CollisionFreeRun rule pos

/-- The parts **fit the type layer** of the axes: the readings the core makes of the axes record
in the types (the light access, the state, the multiplicity level, the radius, the movement, the
choice of the *Look* and the sight of the body) are the parts'. -/
structure Parts.Fits (X : Parts) (axes : PlaneAxes) : Prop where
  access : X.memory.access = axes.memory.access
  state : X.memory.state = planeState axes.memory
  level : X.multiplicity.level = axes.multiplicity.level
  visibility : X.visibility.visibility = axes.visibility.visibility
  movement : X.movement.movement = axes.movement.movement
  opacity : X.opacity.isOpaque = (axes.opacity == .opaque)
  sight : ∀ {n : ℕ} (c : Config n) (i j : Fin n), X.body.sight c i j = axes.sight c i j

/-- The **event branch** of a variant: the goal met in some / every admitted event run, and the
uniform time bounds on the event runs. -/
structure EventReadings (axes : PlaneAxes) where
  meets : ∀ (k : ℕ), PlaneProgram axes k → PlaneWorld → Prop
  solves : ∀ (k : ℕ), PlaneProgram axes k → PlaneWorld → Prop
  timeBound : ∀ (k : ℕ), PlaneProgram axes k → PlaneWorld → ℕ → Prop

/-- The **readings** of a variant: what the model states. -/
structure Readings (axes : PlaneAxes) where
  wellFormed : PlaneWorld → Prop
  admissible : ∀ (k : ℕ), PlaneProgram axes k → Prop
  sched : ∀ (k : ℕ) (alg : PlaneAlgo axes k), PlaneRun axes alg → Prop
  frames : ∀ (k : ℕ) (alg : PlaneAlgo axes k), PlaneRun axes alg → Prop
  faults : ∀ (k : ℕ) (alg : PlaneAlgo axes k), PlaneRun axes alg → Prop
  goalRun : ∀ (k : ℕ) (alg : PlaneAlgo axes k), PlaneRun axes alg → Multiset P → Prop
  goalFrom : ∀ (k : ℕ) (alg : PlaneAlgo axes k), PlaneRun axes alg → Multiset P → ℕ → Prop
  colours : ℕ → ℕ
  events : Prop
  eventsDec : Decidable events
  ev : EventReadings axes

attribute [instance] Readings.eventsDec

/-- A run is **admitted** by the readings: it starts in the instance and meets the scheduler, the
frames and the faults constraints. -/
def Admitted {axes : PlaneAxes} (R : Readings axes) {k k' : ℕ} (prog : PlaneProgram axes k)
    (h : k' = k) (w : PlaneInstance k') (e : PlaneRun axes (prog.at w.pattern)) : Prop :=
  e.conf 0 = PlaneInstance.initialConf axes (prog.at w.pattern) h w ∧
    R.sched k _ e ∧ R.frames k _ e ∧ R.faults k _ e

/-- `m` epochs are a **uniform time bound** on the round runs: in every admitted run the goal holds
from every time by which the round schedule has completed `m` epochs. -/
def TimeBound {axes : PlaneAxes} (R : Readings axes) {k : ℕ} (prog : PlaneProgram axes k)
    (w : PlaneWorld) (m : ℕ) : Prop :=
  ∀ h : w.1 = k, ∀ e : PlaneRun axes (prog.at w.2.pattern), Admitted R prog h w.2 e →
    ∀ T, EpochsBetween e.sched m 0 T → R.goalFrom k _ e w.2.pattern T

/-- The **least bound**: the least `m` with `B m`, or the junk `0` when there is none. -/
def leastBound (B : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ m, B m then Nat.find h else 0

/-- The **model of the readings**.  It matches on no value. -/
def modelOf (axes : PlaneAxes) (goal : PlaneGoal) (R : Readings axes) : Model where
  assumptions := axesToAssumptions axes goal
  World := { w : PlaneWorld // R.wellFormed w }
  Algo := Σ k : ℕ, { prog : PlaneProgram axes k // R.admissible k prog }
  goal alg w := alg.1 = w.1.1 ∧
    (if R.events then R.ev.meets alg.1 alg.2.1 w.1 else
    (∃ h : w.1.1 = alg.1, ∃ e : PlaneRun axes (alg.2.1.at w.1.2.pattern),
      (e.conf 0 = PlaneInstance.initialConf axes (alg.2.1.at w.1.2.pattern) h w.1.2) ∧
      R.sched _ _ e ∧
      R.frames _ _ e ∧
      R.faults _ _ e ∧
      R.goalRun _ _ e w.1.2.pattern))
  Solves alg w := alg.1 = w.1.1 ∧
    (if R.events then R.ev.solves alg.1 alg.2.1 w.1 else
    (∀ h : w.1.1 = alg.1, ∀ e : PlaneRun axes (alg.2.1.at w.1.2.pattern),
      (e.conf 0 = PlaneInstance.initialConf axes (alg.2.1.at w.1.2.pattern) h w.1.2) →
      R.sched _ _ e →
      R.frames _ _ e →
      R.faults _ _ e →
      R.goalRun _ _ e w.1.2.pattern))
  team w := w.1.1
  size w := (Finset.univ.image w.1.2.start).card
  edges _ := 0
  degree _ := 0
  agents alg := alg.1
  teamAt _ w := w.1.1
  colours alg := R.colours alg.2.1.c
  bits _ _ := 0
  time alg w := if R.events then leastBound (R.ev.timeBound alg.1 alg.2.1 w.1)
    else leastBound (TimeBound R alg.2.1 w.1)
  admits alg w := alg.1 = w.1.1
  timeBounded alg w := if R.events then ∃ m, R.ev.timeBound alg.1 alg.2.1 w.1 m
    else ∃ m, TimeBound R alg.2.1 w.1 m

/-- The model of the readings carries the assumptions of the variant. -/
theorem modelOf_assumptions (axes : PlaneAxes) (goal : PlaneGoal) (R : Readings axes) :
    (modelOf axes goal R).assumptions = axesToAssumptions axes goal := rfl

/-- The **frames constraint on the adversary's choices of an event run**, read from the frames
meaning with the unit of distance of the axes (the old `PlaneEvents.framesOkRun`, conjunct by
conjunct). -/
def Parts.framesOkRun (X : Parts) (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (adv : ℕ → (PlaneAlgo.system axes alg).Adv) : Prop :=
  axes.unit.withUnit
    (X.framePersistence.guard
      (∀ m, ∀ i, Frame.similarity ((show PlaneAdv k from adv m).frames i) ∈ X.frames.group.frames)
      (∀ m, ∀ i, Frame.similarity ((show PlaneAdv k from adv m).frames i) =
        Frame.similarity ((show PlaneAdv k from adv 0).frames i)))
    (fun m i => ((show PlaneAdv k from adv m).frames i).scale)

/-- The **core event admission** by the parts from the configuration `c₀` (the old
`PlaneEventAdmitted`, conjunct by conjunct): it starts there, the frames meet the frames meaning,
at most the faults' budget of robots crash, the correct robots that never terminate complete
infinitely many cycles, and a robot that terminates has no event after its terminating *Compute*. -/
def Parts.eventAdmittedCore (X : Parts) (axes : PlaneAxes) {k : ℕ} {alg : PlaneAlgo axes k}
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r) : Prop :=
  r.c₀ = c₀ ∧ X.framesOkRun axes alg r.adv ∧
    AtMostFaulty (X.faults.budget axes k) d.crashed ∧
    (∀ i, i ∉ d.crashed → ¬ r.Halts i → ∀ T, ∃ t ≥ T, r.Completes t i) ∧
    ∀ i t, r.HaltsAt t i → ∀ t' > t, (r.ev t').robot ≠ some i

/-- An **event run is admitted** by the parts: the core admission (`eventAdmittedCore`) and, when
the scheduler sets one, its constraint on the event run (`Scheduler.Meaning.eventRun`, hub task
368: k-ASYNC).  With no constraint (`none`, every scheduler but `kAsync`) this is the core
admission, definitionally (`Option.elim none`). -/
def Parts.eventAdmitted (X : Parts) (axes : PlaneAxes) {k : ℕ} {alg : PlaneAlgo axes k}
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r) : Prop :=
  X.scheduler.eventRun.elim (X.eventAdmittedCore axes c₀ r d)
    (fun P => X.eventAdmittedCore axes c₀ r d ∧ P r d)

/-- With no event-run constraint the admission is the core one. -/
theorem Parts.eventAdmitted_of_none (X : Parts) (h : X.scheduler.eventRun = none)
    (axes : PlaneAxes) {k : ℕ} {alg : PlaneAlgo axes k}
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r) :
    X.eventAdmitted axes c₀ r d ↔ X.eventAdmittedCore axes c₀ r d := by
  unfold Parts.eventAdmitted; rw [h]; rfl

/-- **Monotonicity of the admission** in the core admission, for parts with the same scheduler. -/
theorem Parts.eventAdmitted_mono {X Y : Parts} (hs : Y.scheduler = X.scheduler)
    {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    {c₀ c₁ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)}
    {r : PlaneEventRun axes alg} {d : PlaneEventCrash r}
    (hcore : Y.eventAdmittedCore axes c₀ r d → X.eventAdmittedCore axes c₁ r d) :
    Y.eventAdmitted axes c₀ r d → X.eventAdmitted axes c₁ r d := by
  unfold Parts.eventAdmitted
  rw [hs]
  cases X.scheduler.eventRun with
  | none => exact hcore
  | some P => exact fun h => ⟨hcore h.1, h.2⟩

/-- The admission implies the core admission. -/
theorem Parts.eventAdmitted.core {X : Parts} {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    {c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)}
    {r : PlaneEventRun axes alg} {d : PlaneEventCrash r} (h : X.eventAdmitted axes c₀ r d) :
    X.eventAdmittedCore axes c₀ r d := by
  unfold Parts.eventAdmitted at h
  cases hX : X.scheduler.eventRun with
  | none => rw [hX] at h; exact h
  | some P => rw [hX] at h; exact h.1

/-- The **event branch of the parts** (the old `PlaneEventMeets`, `PlaneEventSolves`,
`PlaneEventTimeBound`): the goal's event reading, read with the faults meaning, in some / every
event run admitted by the parts, and the uniform time bounds in epochs of the correct robots. -/
def Parts.events (X : Parts) (axes : PlaneAxes)
    (contact : Option ContactRule := none) : EventReadings axes where
  meets k prog w :=
    ∃ h : w.1 = k, ∃ r : PlaneEventRun axes (prog.at w.2.pattern), ∃ d : PlaneEventCrash r,
      X.eventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d ∧
      withContact contact r.posAt (X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.2.pattern)
  solves k prog w :=
    ∀ h : w.1 = k, ∀ r : PlaneEventRun axes (prog.at w.2.pattern), ∀ d : PlaneEventCrash r,
      X.eventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d →
      withContact contact r.posAt (X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.2.pattern)
  timeBound k prog w m :=
    ∀ h : w.1 = k, ∀ r : PlaneEventRun axes (prog.at w.2.pattern), ∀ d : PlaneEventCrash r,
      X.eventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d →
      ∀ T, r.EpochsOn d.crashedᶜ m 0 T →
        withContact contact r.posAt
          (X.goal.holdsEvFrom X.faults r.posAt d.crashed d.crashAt w.2.pattern T)

/-- The **readings of the parts**, in the old engine's order and nesting: the team, the body's
start condition and the goal's, the latter guarded by the start condition of the axes
(`Parts.startCondition`, hub task 374: definitionally the goal's alone at the default `.any`); the light access, the randomness for every pattern, the team; the
scheduler's round constraint; the frames' group under the unit of distance of the axes; the faults
with their budget; the goal read with the faults; the memory's colours; the scheduler's event guard
with the routing field `atomicAsync`; the event branch of the parts. -/
def Parts.readings (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (contact : Option ContactRule := none) : Readings axes where
  wellFormed w := TeamOk goal.team w.1 ∧ X.body.holds w.2.start ∧
    X.startCondition.guard w.2.start (X.goal.start axes X.visibility w)
  admissible k prog := LightConstraint X.memory.access (PlaneAlgo.system axes (prog.at 0)) ∧
    (∀ F : Multiset P, X.algorithm.holds (prog.at F)) ∧ TeamOk goal.team k
  sched _ _ e := X.scheduler.round e
  frames k _ e := axes.unit.withUnit
    (Common.FramesAllowed Common.Plane.Similarity X.frames.group
      X.framePersistence.mode k (fun t i => Frame.similarity ((e.adv t).frames i)))
    (fun t i => ((e.adv t).frames i).scale)
  faults k _ e := X.faults.holds (X.faults.budget axes k) e
  goalRun _ _ e p := withContact contact (fun t i => (e.conf t i).1.1) (X.goal.holdsRun X.faults e p)
  goalFrom _ _ e p T :=
    withContact contact (fun t i => (e.conf t i).1.1) (X.goal.holdsRunFrom X.faults e p T)
  colours := X.memory.colours
  events := X.scheduler.eventGuard ∧ axes.atomicAsync = false
  eventsDec := @instDecidableAnd _ _ X.scheduler.eventDec inferInstance
  ev := X.events axes contact

/-- The **composed model** of a variant: the model of the readings of its parts. -/
def compose (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (contact : Option ContactRule := none) : Model :=
  modelOf axes goal (X.readings axes goal contact)

/-- The composed model carries the assumptions of the variant. -/
theorem compose_assumptions (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts) :
    (compose axes goal X).assumptions = axesToAssumptions axes goal := rfl

/-! ## The team from the instance (Stage C2)

The models of the variants are built with the team in the instance (the old `assembleT`): one
team-free program (`PlaneUniformProgram`), run by the team of the instance when the family allows
it, and the idle program on the other teams (a branch no well-formed world reaches).  `modelOfT`
does it for any readings, given that the readings admit the idle program; `composeT` for the
readings of the parts, where the idle program is admitted because the parts' light access is the
core's (`Parts.admitsIdle`). -/

/-- The readings **admit the idle program** on every team the family allows. -/
def Readings.AdmitsIdle {axes : PlaneAxes} (R : Readings axes) (goal : PlaneGoal) : Prop :=
  ∀ k, TeamOk goal.team k → R.admissible k (PlaneProgram.ofAlgo (idlePlaneAlgo axes k))

/-- The team-free programs admitted by the readings on every team the family allows. -/
abbrev UniformAlgo {axes : PlaneAxes} (R : Readings axes) (goal : PlaneGoal) : Type :=
  { u : PlaneUniformProgram axes // ∀ k, TeamOk goal.team k → R.admissible k (u.run k) }

/-- The team-free program run by `k` robots (the old `planeUniformRun`): the program itself on the
teams the family allows, the idle program otherwise. -/
noncomputable def uniformRun (axes : PlaneAxes) (goal : PlaneGoal) (R : Readings axes)
    (hidle : R.AdmitsIdle goal) (u : UniformAlgo R goal) (_ : Unit) (k : ℕ) :
    (modelOf axes goal R).Algo := by
  classical
  exact if hk : TeamOk goal.team k then ⟨k, u.1.run k, u.2 k hk⟩
    else ⟨Classical.choose (TeamOk.exists goal.team),
      PlaneProgram.ofAlgo (idlePlaneAlgo axes _),
      hidle _ (Classical.choose_spec (TeamOk.exists goal.team))⟩

/-- The **model of the readings with the team in the instance** (the old `assembleT`). -/
noncomputable def modelOfT (axes : PlaneAxes) (goal : PlaneGoal) (R : Readings axes)
    (hidle : R.AdmitsIdle goal) : Model :=
  (modelOf axes goal R).teamFromInstance (UniformAlgo R goal) (Knowledge.nothing _)
    (uniformRun axes goal R hidle)

/-- The parts **admit the idle program** when their light access is the core's: the idle program
meets the light constraint of the core's access and does not read its state, and every algorithm
meaning admits such a program. -/
theorem Parts.admitsIdle (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (h : X.memory.access = axes.memory.access) : (X.readings axes goal).AdmitsIdle goal :=
  fun k hk => ⟨by rw [h]; exact idlePlaneAlgo_lightConstraint axes k,
    fun _ => X.algorithm.holds_of_stateBlind _ (idlePlaneAlgo_stateBlind axes k), hk⟩

/-- The **composed model with the team in the instance**: the model of the readings of the parts,
run by the team of the instance. -/
noncomputable def composeT (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) (contact : Option ContactRule := none) : Model :=
  modelOfT axes goal (X.readings axes goal contact) (X.admitsIdle axes goal h)

/-- The composed model with the team in the instance carries the assumptions of the variant. -/
theorem composeT_assumptions (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) :
    (composeT axes goal X h).assumptions = axesToAssumptions axes goal := rfl

/-- The instance range of opaque fat robots ([Mondal2020Uniform] §4.1 Defs. 3–4).
The engine uses radius units, with the model requirement `2 < V`. -/
abbrev FatVisibilityRange := { V : ℝ // 2 < V }

/-- The generator routes only UCF fat-async-limited through this builder. A fat
body rules out the connected-start flag (which requires point robots). The
world subtype enforces the strict lower bound on the common range before any
round or event run is formed. The common length unit is the existing frame
constraint `PlaneUnit.known`, selected by the generator. -/
def composeRangeT (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (visibilityAt : ℝ → Model.Visibility.Meaning) (contact : Option ContactRule := none)
    (_route : axes.body = .fat ∧ ∃ V, axes.visibility = .limited V := by exact ⟨rfl, _, rfl⟩)
    (access : X.memory.access = axes.memory.access := by rfl) : Model := by
  let base := composeT axes goal X access contact
  let readings (V : ℝ) :=
    ({ X with visibility := visibilityAt V } : Parts).readings (axes.withVisibilityRange V) goal contact
  let atRange (V : ℝ) := modelOf (axes.withVisibilityRange V) goal (readings V)
  let Worlds := Σ V : FatVisibilityRange, (atRange V.val).World
  let Programs := { p : base.Algo //
    ∀ V : FatVisibilityRange, ∀ k, TeamOk goal.team k →
      (readings V.val).admissible k (PlaneUniformProgram.run (p.val.withVisibilityRange V.val) k) }
  let run (p : Programs) (w : Worlds) : (atRange w.1.val).Algo :=
    ⟨w.2.val.1, PlaneUniformProgram.run (p.val.val.withVisibilityRange w.1.val) w.2.val.1,
      p.property w.1 w.2.val.1 w.2.property.1⟩
  exact {
    assumptions := base.assumptions
    World := Worlds
    Algo := Programs
    goal := fun p w => (atRange w.1.val).goal (run p w) w.2
    Solves := fun p w => (atRange w.1.val).Solves (run p w) w.2
    team := fun w => (atRange w.1.val).team w.2
    size := fun w => (atRange w.1.val).size w.2
    edges := fun w => (atRange w.1.val).edges w.2
    degree := fun w => (atRange w.1.val).degree w.2
    -- The team-free model has no declared team. Its run's actual agent count is teamAt.
    agents := fun p => base.agents p.val
    colours := fun p => X.memory.colours p.val.val.c
    bits := fun p w => (atRange w.1.val).bits (run p w) w.2
    time := fun p w => (atRange w.1.val).time (run p w) w.2
    admits := fun p w => (atRange w.1.val).admits (run p w) w.2
    timeBounded := fun p w => (atRange w.1.val).timeBounded (run p w) w.2
    teamAt := fun p w => (atRange w.1.val).agents (run p w)
    coloursAt := fun p w => (atRange w.1.val).colours (run p w) }

/-- A fat body cannot have a connected point-gathering start (the invariant
in PlaneAxes); specializing its range therefore preserves that flag. -/
theorem fat_range_connected_start (axes : PlaneAxes) (hf : axes.body = .fat) (V : ℝ) :
    (axes.withVisibilityRange V).connectedGatheringStart = axes.connectedGatheringStart := by
  cases hc : axes.connectedGatheringStart with
  | false => rfl
  | true => have h := (axes.connectedGatheringStart_valid hc).1; simp [hf] at h

end

end MobilityMatters.Assemble.Plane.Compose
