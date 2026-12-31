module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.EventCore
public import MobilityMatters.Assemble.Plane.EventRunExists

@[expose] public section

/-!
# Fixed points visible as landmarks (hub task 724, Step 2 of the approved contract)

Some families give the robots **landmarks**: points of the plane that every robot sees, in its
own local coordinate system, at every *Look*.  In [Bhagat2021kCircle] (Algorithms 14:62) the
fixed points `F` are "pre-fixed and visible to all the robots like landmarks" (§1 p. 1), and the
configuration is `C(t) = (R(t), F)` (§2 p. 4).

The plane engine withholds every global landmark by design: `PlaneProgram.at` hands the program
the pattern of the instance **unchanged**, in local coordinates, and `PlaneAlgo.algorithm` feeds
it the view of the snapshot, with the frame forgotten (`Assemble/Plane/Core.lean`,
`PlaneProgram` docstring; `Plane/LCM.lean`, `planeSnapshot.view`).  This file adds landmark
delivery **without editing any existing definition** (Design 2 of the contract, approved by the
coordinator ruling of 4 Dec 2026):

* `PlaneProgram.landmarkAlgorithm axes prog F`: an algorithm of the **same system**
  `PlaneAlgo.system axes (prog.at F)` whose *Compute* passes to the program, as its pattern
  input, the fixed points `F` mapped into the frame of **that** *Look*
  (`F.map (frame of the snapshot).toLocal`), and the view of the snapshot.  Nothing else of the
  frame reaches the program.  The light rule (`landmarkPaths`, `keep`) and the termination
  (`LandmarkEventRun.HaltsAt`, `halt`) read the same localised fixed points.
* the landmark event runs, their crash data, termination and epochs, copied verbatim from
  `Assemble/Plane/EventCore.lean` with the run type changed;
* the event branch of the parts with landmarks (`Parts.landmarkEvents`), the readings
  (`Parts.landmarkReadings`: the readings of the parts with the event branch replaced, so the
  start guard of hub task 374, the admissibility, the colours and the event guard are
  **literally** those of `Parts.readings`), and the models `composeLandmark`,
  `composeLandmarkT`, for variants whose runs are the event runs (the route argument).

**Neutrality.**  No existing definition changes, so every generated model is the same term.
For a program that ignores its pattern (`PlaneProgram.ofAlgo alg`) the landmark algorithm *is*
`PlaneAlgo.algorithm axes alg` and the landmark paths *are* `planePaths axes alg`, by `rfl`; the
landmark event branch agrees with `Parts.events` (`landmarkEvents_*_ofAlgo`), and the landmark
model agrees with `compose` (`composeLandmark_goal_ofAlgo`, `composeLandmark_solves_ofAlgo`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2021kCircle] §1 p. 1, fixed points visible like landmarks | `PlaneProgram.landmarkAlgorithm` | DEFINED |
| [Bhagat2021kCircle] §2 p. 4, `C(t) = (R(t), F)` | `LandmarkEventRun`, `Parts.landmarkEvents` | DEFINED |
| neutrality for programs that ignore the pattern | `landmarkAlgorithm_ofAlgo`, `landmarkEvents_meets_ofAlgo`, `composeLandmark_goal_ofAlgo` | PROVED |
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane

noncomputable section

/-- The **frame of a snapshot** of the plane, under the light access `a`: the robot's local
coordinate system at that *Look* (the engine's, never the program's). -/
def planeSnapshotFrame {d : Common.Multiplicity} {c n : ℕ} :
    (a : Common.LightAccess) → planeSnapshot d a c n → Frame
  | .none => fun s => s.frame
  | .own => fun s => s.frame
  | .others => fun s => s.frame
  | .both => fun s => s.frame

/-- The **fixed points seen in a snapshot**: the points `F` of the plane, in the local
coordinates of the snapshot's frame. -/
def landmarksSeen {d : Common.Multiplicity} {c n : ℕ} (a : Common.LightAccess) (F : Multiset P)
    (snap : planeSnapshot d a c n) : Multiset P :=
  F.map (planeSnapshotFrame a snap).toLocal

/-- **The algorithm of a program that sees the fixed points `F` as landmarks**: on the system of
`prog.at F`, the *Compute* reads the fixed points in the frame of the *Look* and the view. -/
def PlaneProgram.landmarkAlgorithm (axes : PlaneAxes) {k : ℕ} (prog : PlaneProgram axes k)
    (F : Multiset P) : Algorithm (PlaneAlgo.system axes (prog.at F)) (planeState axes.memory) where
  init := prog.init
  initLight := prog.initLight
  compute := fun _ snap => prog.compute (landmarksSeen axes.memory.access F snap)
    (planeSnapshot.view axes.memory.access snap)

/-- The *Compute* of the landmark algorithm. -/
theorem PlaneProgram.landmarkAlgorithm_compute (axes : PlaneAxes) {k : ℕ}
    (prog : PlaneProgram axes k) (F : Multiset P) (s : planeState axes.memory)
    (snap : (PlaneAlgo.system axes (prog.at F)).Snap) :
    (prog.landmarkAlgorithm axes F).compute s snap =
      prog.compute ((F.map (planeSnapshotFrame axes.memory.access snap).toLocal))
        (planeSnapshot.view axes.memory.access snap) := rfl

/-- The landmark algorithm starts as the program does. -/
theorem PlaneProgram.landmarkAlgorithm_init (axes : PlaneAxes) {k : ℕ}
    (prog : PlaneProgram axes k) (F : Multiset P) :
    (prog.landmarkAlgorithm axes F).init = (PlaneAlgo.algorithm axes (prog.at F)).init ∧
      (prog.landmarkAlgorithm axes F).initLight =
        (PlaneAlgo.algorithm axes (prog.at F)).initLight := ⟨rfl, rfl⟩

/-- **Neutrality**: a program that ignores its pattern runs, with landmarks, as itself. -/
theorem PlaneProgram.landmarkAlgorithm_ofAlgo (axes : PlaneAxes) {k : ℕ}
    (alg : PlaneAlgo axes k) (F : Multiset P) :
    (PlaneProgram.ofAlgo alg).landmarkAlgorithm axes F = PlaneAlgo.algorithm axes alg := rfl

/-- With no fixed point the landmark algorithm is the engine's algorithm at the empty pattern. -/
theorem PlaneProgram.landmarkAlgorithm_zero (axes : PlaneAxes) {k : ℕ}
    (prog : PlaneProgram axes k) :
    prog.landmarkAlgorithm axes 0 = PlaneAlgo.algorithm axes (prog.at 0) := rfl

/-- The **paths with landmarks**: those of `planePaths`, the light rule `keep` reading the fixed
points in the frame of the *Look*. -/
def landmarkPaths (axes : PlaneAxes) {k : ℕ} (prog : PlaneProgram axes k) (F : Multiset P) :
    PlaneEvents.Paths (PlaneAlgo.system axes (prog.at F)) where
  on := fun (x y z : P) => z ∈ segment ℝ x y
  write := fun snap old new =>
    if axes.keepLight && prog.keep (landmarksSeen axes.memory.access F snap)
        (planeSnapshot.view (axes.memory.access) snap) then old
    else new

/-- A program that ignores its pattern has the plane's paths. -/
theorem landmarkPaths_ofAlgo (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k)
    (F : Multiset P) :
    landmarkPaths axes (PlaneProgram.ofAlgo alg) F = PlaneEvents.planePaths axes alg := rfl

/-- The **event runs with landmarks** of a program, for the fixed points `F`. -/
abbrev LandmarkEventRun (axes : PlaneAxes) {k : ℕ} (prog : PlaneProgram axes k)
    (F : Multiset P) :=
  PlaneEvents.ERun (PlaneAlgo.system axes (prog.at F)) (prog.landmarkAlgorithm axes F)
    (landmarkPaths axes prog F)

variable {axes : PlaneAxes} {k : ℕ} {prog : PlaneProgram axes k} {F : Multiset P}

/-- The positions of a landmark event run at time `t`. -/
def LandmarkEventRun.posAt (r : LandmarkEventRun axes prog F) : ℕ → Config k :=
  fun t i => (r.pos t i : P)

/-- The **crash data** of a landmark event run (`PlaneEventCrash`, verbatim). -/
structure LandmarkEventCrash (r : LandmarkEventRun axes prog F) where
  /-- the robots that crash -/
  crashed : Set (Fin k)
  /-- the time at which a robot crashes -/
  crashAt : Fin k → ℕ
  /-- a crashed robot has no event from its crash time on -/
  frozen : ∀ i ∈ crashed, ∀ t ≥ crashAt i, (r.ev t).robot ≠ some i

/-- Robot `i` **terminates** at time `t` (`PlaneEventRun.HaltsAt`, with `halt` reading the fixed
points in the frame of the *Look*). -/
def LandmarkEventRun.HaltsAt (r : LandmarkEventRun axes prog F) (t : ℕ) (i : Fin k) : Prop :=
  axes.terminate = true ∧ r.ev t = .compute i ∧ ∃ a cf, (r.state t).phase i = .looked a cf ∧
    prog.halt (landmarksSeen axes.memory.access F ((PlaneAlgo.system axes (prog.at F)).look a cf i))
      (planeSnapshot.view (axes.memory.access) ((PlaneAlgo.system axes (prog.at F)).look a cf i))
      = true

/-- Robot `i` **terminates** in the run. -/
def LandmarkEventRun.Halts (r : LandmarkEventRun axes prog F) (i : Fin k) : Prop :=
  ∃ t, r.HaltsAt t i

/-- An **epoch** of a landmark event run, counted on the robots `C` (`PlaneEventRun.EpochOn`). -/
def LandmarkEventRun.EpochOn (r : LandmarkEventRun axes prog F) (C : Set (Fin k)) (s u : ℕ) :
    Prop :=
  s ≤ u ∧ ∀ i ∈ C, (∃ t < u, r.HaltsAt t i) ∨
    ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u ∧ r.Looks a i ∧ r.Completes b i

/-- The times `s, …, t - 1` contain `m` consecutive epochs of the robots of `C`. -/
def LandmarkEventRun.EpochsOn (r : LandmarkEventRun axes prog F) (C : Set (Fin k)) :
    ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | m + 1, s, t => ∃ u, r.EpochOn C s u ∧ r.EpochsOn C m u t

/-- For a program that ignores its pattern, the epochs are those of `PlaneEventRun`. -/
theorem LandmarkEventRun.epochsOn_ofAlgo {alg : PlaneAlgo axes k}
    (r : LandmarkEventRun axes (PlaneProgram.ofAlgo alg) F) (C : Set (Fin k)) :
    ∀ m s t, r.EpochsOn C m s t ↔ PlaneEventRun.EpochsOn (axes := axes) (alg := alg) r C m s t
  | 0, _, _ => Iff.rfl
  | m + 1, s, t => by
    show (∃ u, r.EpochOn C s u ∧ r.EpochsOn C m u t) ↔
      (∃ u, PlaneEventRun.EpochOn (axes := axes) (alg := alg) r C s u ∧
        PlaneEventRun.EpochsOn (axes := axes) (alg := alg) r C m u t)
    exact exists_congr fun u => and_congr Iff.rfl (epochsOn_ofAlgo r C m u t)

/-- A path of the landmark paths from a point to itself stays at the point. -/
theorem landmarkPaths_self (axes : PlaneAxes) {k : ℕ} (prog : PlaneProgram axes k)
    (F : Multiset P) : ∀ x z, (landmarkPaths axes prog F).on x x z → z = x := by
  intro x z h
  have h' : (show P from z) ∈ segment ℝ (show P from x) (show P from x) := h
  rw [segment_same] at h'
  exact h'

/-- **The idle program never moves in a landmark event run.** -/
theorem LandmarkEventRun.idle_pos (r : LandmarkEventRun axes
    (PlaneProgram.ofAlgo (idlePlaneAlgo axes k)) F) (t : ℕ) (i : Fin k) :
    r.posAt t i = r.posAt 0 i :=
  ((PlaneEvents.ERun.pos_const r (Compose.idlePlaneAlgo_stay axes k)
    (landmarkPaths_self axes _ F) t) i).1

end

namespace Compose

open MobilityMatters.Assemble.PlaneEvents

noncomputable section

variable {axes : PlaneAxes} {k : ℕ}

/-- A **landmark event run is admitted** by the parts from `c₀` (`Parts.eventAdmitted`,
conjunct by conjunct). -/
def Parts.landmarkEventAdmitted (X : Parts) (axes : PlaneAxes) {prog : PlaneProgram axes k}
    {F : Multiset P} (c₀ : Configuration (PlaneAlgo.system axes (prog.at F)) (planeState axes.memory))
    (r : LandmarkEventRun axes prog F) (d : LandmarkEventCrash r) : Prop :=
  r.c₀ = c₀ ∧ X.framesOkRun axes (prog.at F) r.adv ∧
    AtMostFaulty (X.faults.budget axes k) d.crashed ∧
    (∀ i, i ∉ d.crashed → ¬ r.Halts i → ∀ T, ∃ t ≥ T, r.Completes t i) ∧
    ∀ i t, r.HaltsAt t i → ∀ t' > t, (r.ev t').robot ≠ some i

/-- The **event branch of the parts with landmarks** (`Parts.events` with the landmark event
runs of the program at the instance's fixed points `w.2.pattern`). -/
def Parts.landmarkEvents (X : Parts) (axes : PlaneAxes)
    (contact : Option ContactRule := none) : EventReadings axes where
  meets k prog w :=
    ∃ h : w.1 = k, ∃ r : LandmarkEventRun axes prog w.2.pattern, ∃ d : LandmarkEventCrash r,
      X.landmarkEventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d ∧
      withContact contact r.posAt (X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.2.pattern)
  solves k prog w :=
    ∀ h : w.1 = k, ∀ r : LandmarkEventRun axes prog w.2.pattern, ∀ d : LandmarkEventCrash r,
      X.landmarkEventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d →
      withContact contact r.posAt (X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.2.pattern)
  timeBound k prog w m :=
    ∀ h : w.1 = k, ∀ r : LandmarkEventRun axes prog w.2.pattern, ∀ d : LandmarkEventCrash r,
      X.landmarkEventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d →
      ∀ T, r.EpochsOn d.crashedᶜ m 0 T →
        withContact contact r.posAt
          (X.goal.holdsEvFrom X.faults r.posAt d.crashed d.crashAt w.2.pattern T)

/-- The **readings of the parts with landmarks**: `Parts.readings` with the event branch
replaced by `Parts.landmarkEvents`; every other reading (the well-formed instances with the start
guard of hub task 374, the admissible programs, the round constraints, the colours, the event
guard) is that of `Parts.readings`, literally. -/
def Parts.landmarkReadings (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (contact : Option ContactRule := none) : Readings axes :=
  { X.readings axes goal contact with ev := X.landmarkEvents axes contact }

/-- The landmark readings with the plain event branch put back are `Parts.readings`. -/
theorem Parts.landmarkReadings_with_events (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (contact : Option ContactRule) :
    { X.landmarkReadings axes goal contact with ev := X.events axes contact } =
      X.readings axes goal contact := rfl

/-- The landmark readings keep the well-formed instances of the parts (the start guard). -/
theorem Parts.landmarkReadings_wellFormed (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (contact : Option ContactRule) :
    (X.landmarkReadings axes goal contact).wellFormed = (X.readings axes goal contact).wellFormed :=
  rfl

/-- The landmark readings keep the admissible programs and the event guard of the parts. -/
theorem Parts.landmarkReadings_admissible (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (contact : Option ContactRule) :
    (X.landmarkReadings axes goal contact).admissible = (X.readings axes goal contact).admissible ∧
      (X.landmarkReadings axes goal contact).events = (X.readings axes goal contact).events :=
  ⟨rfl, rfl⟩

/-- Crash data moved between a landmark run of `ofAlgo alg` and the same plane event run. -/
def toCrash {alg : PlaneAlgo axes k} {F : Multiset P}
    {r : LandmarkEventRun axes (PlaneProgram.ofAlgo alg) F} (d : LandmarkEventCrash r) :
    PlaneEventCrash (axes := axes) (alg := alg) r :=
  ⟨d.crashed, d.crashAt, d.frozen⟩

def ofCrash {alg : PlaneAlgo axes k} {F : Multiset P}
    {r : LandmarkEventRun axes (PlaneProgram.ofAlgo alg) F}
    (d : PlaneEventCrash (axes := axes) (alg := alg) r) : LandmarkEventCrash r :=
  ⟨d.crashed, d.crashAt, d.frozen⟩

/-- **Neutrality of the event branch** (meets): for a program that ignores its pattern, the
landmark event branch is the event branch of the parts. -/
theorem Parts.landmarkEvents_meets_ofAlgo (X : Parts) (axes : PlaneAxes)
    (contact : Option ContactRule) (alg : PlaneAlgo axes k) (w : PlaneWorld)
    (hev : X.scheduler.eventRun = none := by rfl) :
    (X.landmarkEvents axes contact).meets k (PlaneProgram.ofAlgo alg) w ↔
      (X.events axes contact).meets k (PlaneProgram.ofAlgo alg) w := by
  simp only [Parts.events, X.eventAdmitted_of_none hev]
  constructor
  · rintro ⟨h, r, d, hadm, hg⟩
    exact ⟨h, r, toCrash d, hadm, hg⟩
  · rintro ⟨h, r, d, hadm, hg⟩
    exact ⟨h, r, ofCrash d, hadm, hg⟩

/-- **Neutrality of the event branch** (solves). -/
theorem Parts.landmarkEvents_solves_ofAlgo (X : Parts) (axes : PlaneAxes)
    (contact : Option ContactRule) (alg : PlaneAlgo axes k) (w : PlaneWorld)
    (hev : X.scheduler.eventRun = none := by rfl) :
    (X.landmarkEvents axes contact).solves k (PlaneProgram.ofAlgo alg) w ↔
      (X.events axes contact).solves k (PlaneProgram.ofAlgo alg) w := by
  simp only [Parts.events, X.eventAdmitted_of_none hev]
  constructor
  · intro H h r d hadm
    exact H h r (ofCrash d) hadm
  · intro H h r d hadm
    exact H h r (toCrash d) hadm

/-- **Neutrality of the event branch** (time bounds). -/
theorem Parts.landmarkEvents_timeBound_ofAlgo (X : Parts) (axes : PlaneAxes)
    (contact : Option ContactRule) (alg : PlaneAlgo axes k) (w : PlaneWorld) (m : ℕ)
    (hev : X.scheduler.eventRun = none := by rfl) :
    (X.landmarkEvents axes contact).timeBound k (PlaneProgram.ofAlgo alg) w m ↔
      (X.events axes contact).timeBound k (PlaneProgram.ofAlgo alg) w m := by
  simp only [Parts.events, X.eventAdmitted_of_none hev]
  constructor
  · intro H h r d hadm T hT
    exact H h r (ofCrash d) hadm T ((LandmarkEventRun.epochsOn_ofAlgo r _ m 0 T).2 hT)
  · intro H h r d hadm T hT
    exact H h r (toCrash d) hadm T ((LandmarkEventRun.epochsOn_ofAlgo r _ m 0 T).1 hT)

/-- The **composed model with landmarks**: the model of the landmark readings.  The route says
that the variant's runs are the event runs (`Readings.events`), the only runs that deliver the
landmarks; the round branch of `modelOf` is then never read (`composeLandmark_goal_iff`). -/
def composeLandmark (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (contact : Option ContactRule := none)
    (_route : X.scheduler.eventGuard ∧ axes.atomicAsync = false := by exact ⟨rfl, rfl⟩) : Model :=
  modelOf axes goal (X.landmarkReadings axes goal contact)

/-- The composed model with landmarks carries the assumptions of the variant. -/
theorem composeLandmark_assumptions (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (contact : Option ContactRule) (route : X.scheduler.eventGuard ∧ axes.atomicAsync = false) :
    (composeLandmark axes goal X contact route).assumptions = axesToAssumptions axes goal := rfl

/-- On the route, the goal of the model with landmarks is the landmark event branch. -/
theorem composeLandmark_goal_iff (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (contact : Option ContactRule) (route : X.scheduler.eventGuard ∧ axes.atomicAsync = false)
    (a : (composeLandmark axes goal X contact route).Algo)
    (w : (composeLandmark axes goal X contact route).World) :
    (composeLandmark axes goal X contact route).goal a w ↔
      a.1 = w.1.1 ∧ (X.landmarkEvents axes contact).meets a.1 a.2.1 w.1 := by
  have hE : (X.landmarkReadings axes goal contact).events := route
  show (a.1 = w.1.1 ∧ (if (X.landmarkReadings axes goal contact).events then _ else _)) ↔ _
  rw [ite_eq_left_of_eq_true _ _ (eq_true hE)]
  rfl

/-- On the route, the model with landmarks solves an instance when every admitted landmark event
run meets the goal. -/
theorem composeLandmark_solves_iff (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (contact : Option ContactRule) (route : X.scheduler.eventGuard ∧ axes.atomicAsync = false)
    (a : (composeLandmark axes goal X contact route).Algo)
    (w : (composeLandmark axes goal X contact route).World) :
    (composeLandmark axes goal X contact route).Solves a w ↔
      a.1 = w.1.1 ∧ (X.landmarkEvents axes contact).solves a.1 a.2.1 w.1 := by
  have hE : (X.landmarkReadings axes goal contact).events := route
  show (a.1 = w.1.1 ∧ (if (X.landmarkReadings axes goal contact).events then _ else _)) ↔ _
  rw [ite_eq_left_of_eq_true _ _ (eq_true hE)]
  rfl

/-- **Neutrality of the model** (goal): for a program that ignores its pattern, the model with
landmarks and `compose` agree. -/
theorem composeLandmark_goal_ofAlgo (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (contact : Option ContactRule) (route : X.scheduler.eventGuard ∧ axes.atomicAsync = false)
    (a : (composeLandmark axes goal X contact route).Algo)
    (w : (composeLandmark axes goal X contact route).World)
    (alg : PlaneAlgo axes a.1) (ha : a.2.1 = PlaneProgram.ofAlgo alg)
    (hev : X.scheduler.eventRun = none := by rfl) :
    (composeLandmark axes goal X contact route).goal a w ↔ (compose axes goal X contact).goal a w := by
  have hE : (X.readings axes goal contact).events := route
  rw [composeLandmark_goal_iff]
  show _ ↔ (a.1 = w.1.1 ∧ (if (X.readings axes goal contact).events then _ else _))
  rw [ite_eq_left_of_eq_true _ _ (eq_true hE), ha]
  exact and_congr Iff.rfl (X.landmarkEvents_meets_ofAlgo axes contact alg w.1 hev)

/-- **Neutrality of the model** (solves). -/
theorem composeLandmark_solves_ofAlgo (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (contact : Option ContactRule) (route : X.scheduler.eventGuard ∧ axes.atomicAsync = false)
    (a : (composeLandmark axes goal X contact route).Algo)
    (w : (composeLandmark axes goal X contact route).World)
    (alg : PlaneAlgo axes a.1) (ha : a.2.1 = PlaneProgram.ofAlgo alg)
    (hev : X.scheduler.eventRun = none := by rfl) :
    (composeLandmark axes goal X contact route).Solves a w ↔
      (compose axes goal X contact).Solves a w := by
  have hE : (X.readings axes goal contact).events := route
  rw [composeLandmark_solves_iff]
  show _ ↔ (a.1 = w.1.1 ∧ (if (X.readings axes goal contact).events then _ else _))
  rw [ite_eq_left_of_eq_true _ _ (eq_true hE), ha]
  exact and_congr Iff.rfl (X.landmarkEvents_solves_ofAlgo axes contact alg w.1 hev)

/-- The landmark readings **admit the idle program** when the parts do. -/
theorem Parts.landmarkAdmitsIdle (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (contact : Option ContactRule) (h : X.memory.access = axes.memory.access) :
    (X.landmarkReadings axes goal contact).AdmitsIdle goal :=
  fun k hk => X.admitsIdle axes goal h k hk

/-- The **composed model with landmarks and the team in the instance** (`composeT` with the
landmark readings). -/
noncomputable def composeLandmarkT (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) (contact : Option ContactRule := none)
    (_route : X.scheduler.eventGuard ∧ axes.atomicAsync = false := by exact ⟨rfl, rfl⟩) : Model :=
  modelOfT axes goal (X.landmarkReadings axes goal contact) (X.landmarkAdmitsIdle axes goal contact h)

/-- The composed model with landmarks and the team in the instance carries the assumptions of
the variant. -/
theorem composeLandmarkT_assumptions (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) (contact : Option ContactRule)
    (route : X.scheduler.eventGuard ∧ axes.atomicAsync = false) :
    (composeLandmarkT axes goal X h contact route).assumptions = axesToAssumptions axes goal := rfl

/-- **The idle program has an admitted landmark event run** from every instance of its team,
with no crash (`exists_admitted_eventRun`). -/
theorem Parts.exists_landmark_idle_run (X : Parts) (axes : PlaneAxes) (w : PlaneWorld)
    (h : w.1 = k) :
    ∃ (r : LandmarkEventRun axes (PlaneProgram.ofAlgo (idlePlaneAlgo axes k)) w.2.pattern)
      (d : LandmarkEventCrash r),
      X.landmarkEventAdmitted axes
        (PlaneInstance.initialConf axes ((PlaneProgram.ofAlgo (idlePlaneAlgo axes k)).at
          w.2.pattern) h w.2) r d ∧ d.crashed = ∅ := by
  obtain ⟨r, d, hadm, hd⟩ := exists_admitted_eventRun_core (alg := idlePlaneAlgo axes k) X
    (PlaneInstance.initialConf axes (idlePlaneAlgo axes k) h w.2)
  exact ⟨r, ofCrash d, hadm, hd⟩

end

end Compose

end MobilityMatters.Assemble.Plane
