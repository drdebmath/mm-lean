module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.MobilityCompose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Mobility
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.Claims.Gathering.LightsMobilityOpaque

@[expose] public section

/-!
# The model of the variant `lights_mobility_opaque` of the family `gathering`

Hand-written leaf module of hub task 7298: indulgent gathering of `N ≥ 2` opaque robots with full
lights, any number `f < N` of mobility faults, ASYNC, rigid moves, no common compass or chirality.

**Source.** [Pramanick2025Mobility], arXiv v2 (page numbers of v2).  The readings follow the source
contract #858 and its ruling: findings F1 (the goal constrains the non-faulty robots only) and F2
(co-located robots act together) are built in here, because the accepted leaf
`Assemble/Plane/MobilityFault.lean` states both only in the form that suits two robots.

| source | Lean name | status |
|---|---|---|
| p. 5 points, anonymous, one algorithm, unlimited visibility | `axes_lights_mobility_opaque` | DEFINITION |
| p. 5 opaque: two robots see each other if no third robot is between them | `opacity := .opaque` (`Plane.SeesOpaque`) | DEFINITION |
| p. 5 lights: own and other colour visible, the colour is the only memory | `memory := .lights` | DEFINITION |
| p. 5 "robots are disoriented"; p. 8 the adversary fixes the frames | `frames := .none`, re-chosen at every activation | DEFINITION |
| p. 5 distinct colours, not the number of robots, are seen at a point | `multiplicity := .none` | DEFINITION |
| p. 5 Look, Compute, Move; ASYNC; every move of a mobile robot ends at its destination | event runs `PlaneMobilityRun`, `movement := .rigid` | DEFINITION (accepted leaf #350) |
| p. 5 mobility faults at any time, permanent, the light keeps working; `f < N`, both unknown | `Parts.mobilityAdmitted`, `crashAllButOne := true` (budget `N - 1`) | DEFINITION (accepted leaf #350) |
| p. 5 every robot, faulty or not, is activated infinitely often | `Parts.mobilityAdmitted` | DEFINITION |
| p. 5 co-located robots act as a single entity | `OneEntity` | DEFINITION (contract #858, F2) |
| p. 2 Definition 1, indulgent gathering | `Definition1From`, `Definition1` | DEFINITION (contract #858, F1) |
| with at most one faulty robot this is the goal of the accepted leaf | `definition1_iff_leaf` | PROVED |
| p. 5 epochs, counted on all robots | `PlaneMobilityRun.EpochsOn` in `opaqueEvents` | DEFINITION (accepted leaf #350) |
| Theorems 4 and 5 are in `N`, the number of robots | the size of an instance is its team, `model_lights_mobility_opaque_size` | DEFINITION (contract #858, R1 (a)) |
| the assumptions are the survey's | `model_lights_mobility_opaque_assumptions` | PROVED |
| p. 7 Theorem 2 | `Rows/LightsMobilityOpaque.lean` | see that file |
| p. 23 Theorem 4, p. 34 Theorem 5 | none | STATED ONLY (see that file) |

**Readings and their limits.**
* **Frames** are chosen again at every activation (engine finding PE-frames-per-activation), as the
  adversary of the source does (p. 8).  An upper bound over this model is stronger, and a lower
  bound weaker, than with one fixed frame per robot.
* **Co-located robots** (`OneEntity`).  Robots that are idle at one point look together, at the same
  positions and in one frame assignment, and robots that looked together at one point then compute,
  advance and arrive together.  In the interleaved engine, "together" is a block of consecutive
  events, one for each robot.  A faulty robot of the group takes the same events but does not move
  (p. 5, "the remaining non-faulty robots proceed").  The text's "compute the same destination" is
  a duty of the program and not a condition on the run: as a condition, a program that sends two
  co-located robots of different colours to different points would solve such instances vacuously.
* **Start**: "an arbitrary configuration" (p. 2), so common start points are admitted.  The initial
  colour is one colour, chosen by the program.
* **Termination** is read as standing still for ever from some time on (PE-weak-termination).
* **Size**: the engine's default size counts the distinct start points.  The source's `N` is the
  number of robots, so the size of this model is the team.
* The event branch is not `composeMobilityT`: the family's goal kind `reachesCrashed` is guarded by
  the crash value of the axis `faults`, so it is false for mobility faults.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble
open MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane

noncomputable section

/-- The **axes** of the variant "Gathering, full lights, mobility faults, opaque, ASYNC" of the
family `gathering`: `body = point`, `faults = mobility` with every budget below the team,
`memory = lights`, `movement = rigid`, `opacity = opaque`, `visibility = unlimited`, ASYNC, no
common compass and no chirality ([Pramanick2025Mobility] §2, p. 5). -/
def axes_lights_mobility_opaque : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .lights
  frames := .none
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .mobility
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  crashAllButOne := true
  recorded := ["opacity"]

/-- The **goal record** of the variant: gathering of any team of at least two robots.  The goal
itself is `opaqueEvents`. -/
def goal_lights_mobility_opaque : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant: one value file per axis. -/
def parts_lights_mobility_opaque : Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Mobility.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning
    goal_lights_mobility_opaque

/-! ## Co-located robots act as one entity -/

section Entity

variable {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
  {paths : PlaneEvents.Paths sys}

/-- The same event for robot `j`. -/
def evFor {Q : Type*} (j : Fin n) : PlaneEvents.Ev n Q → PlaneEvents.Ev n Q
  | .idle => .idle
  | .look _ => .look j
  | .compute _ => .compute j
  | .progress _ q => .progress j q
  | .arrive _ => .arrive j

/-- Robots `i` and `j` are **in the same stage** of a cycle: they hold the same snapshot, or they
move to the same destination. -/
def SameStage (r : PlaneEvents.MRun sys alg paths) (t : ℕ) (i j : Fin n) : Prop :=
  (∃ a cf, (r.state t).phase i = .looked a cf ∧ (r.state t).phase j = .looked a cf) ∨
    ∃ y, (r.state t).phase i = .moving y ∧ (r.state t).phase j = .moving y

/-- Robots `i` and `j` **form one entity** at time `t`: they are idle at one point, or robot `i`
took its present snapshot at a point that it shared with `j` and both are in the same stage. -/
def EntityAt (r : PlaneEvents.MRun sys alg paths) (t : ℕ) (i j : Fin n) : Prop :=
  (r.pos t i = r.pos t j ∧ (r.state t).phase i = .idle ∧ (r.state t).phase j = .idle) ∨
    ((∃ s < t, r.Looks s i ∧ r.pos s i = r.pos s j ∧ ∀ u, s < u → u < t → ¬ r.Looks u i) ∧
      SameStage r t i j)

/-- **Co-located robots act as a single entity** ([Pramanick2025Mobility] §2, p. 5; Theorem 1, p. 6,
shows it necessary): two robots at one point that both hold a snapshot hold the same one, and an
event of a robot is followed, in one block, by the same event of every robot of its entity. -/
def OneEntity (r : PlaneEvents.MRun sys alg paths) : Prop :=
  (∀ t (i j : Fin n) a cf a' cf', r.pos t i = r.pos t j →
    (r.state t).phase i = .looked a cf → (r.state t).phase j = .looked a' cf' →
    a = a' ∧ cf = cf') ∧
  ∀ t (i j : Fin n), i ≠ j → (r.ev t).robot = some i → EntityAt r t i j →
    ∃ s > t, r.ev s = evFor j (r.ev t) ∧
      ∀ u, t < u → u < s → ∃ l, r.ev u = evFor l (r.ev t)

/-- A run in which no robot ever looks at a point that it shares with another robot, and in which
every event at a common point is the end of a *Move*, acts as `OneEntity` asks. -/
theorem oneEntity_of_looks (r : PlaneEvents.MRun sys alg paths)
    (h : ∀ t (i j : Fin n) a cf a' cf', r.pos t i = r.pos t j →
      (r.state t).phase i = .looked a cf → (r.state t).phase j = .looked a' cf' →
      a = a' ∧ cf = cf')
    (hl : ∀ t (i j : Fin n), i ≠ j → r.Looks t i → r.pos t i ≠ r.pos t j)
    (he : ∀ t (i j : Fin n), i ≠ j → r.pos t i = r.pos t j → (r.ev t).robot = some i →
      (r.state t).phase i ≠ .idle) : OneEntity r := by
  refine ⟨h, fun t i j hij hev hent => ?_⟩
  rcases hent with ⟨hp, hi, -⟩ | ⟨⟨s, -, hs, hp, -⟩, -⟩
  · exact absurd hi (he t i j hij hp hev)
  · exact absurd hp (hl s i j hij hs)

/-! ## Indulgent gathering -/

/-- **Indulgent gathering from `T`** ([Pramanick2025Mobility] Definition 1, p. 2): from `T` on the
non-faulty robots stand at one point, which, if some robot is faulty, is the place where a faulty
robot stands.  The faulty robots may stand at different points. -/
def Definition1From (r : PlaneEvents.MRun sys alg paths) (T : ℕ) : Prop :=
  ∃ p, (∀ t ≥ T, ∀ i, i ∉ r.data.faulty → r.pos t i = p) ∧
    (r.data.faulty.Nonempty → ∃ f ∈ r.data.faulty, ∀ t ≥ T, r.pos t f = p)

/-- The run **achieves indulgent gathering** (Definition 1, p. 2). -/
def Definition1 (r : PlaneEvents.MRun sys alg paths) : Prop := ∃ T, Definition1From r T

/-- With at most one faulty robot the goal is the one of the accepted leaf
(`MRun.IndulgentGathering`), which asks all robots to be at the point. -/
theorem definition1_iff_leaf (r : PlaneEvents.MRun sys alg paths) (hf : r.data.faulty.ncard ≤ 1) :
    Definition1 r ↔ PlaneEvents.MRun.IndulgentGathering r := by
  constructor
  · rintro ⟨T, p, hall, hne⟩
    refine ⟨T, p, fun t ht i => ?_, fun h => ?_⟩
    · by_cases hi : i ∈ r.data.faulty
      · obtain ⟨f, hff, hfp⟩ := hne ⟨i, hi⟩
        have : i = f := (Set.ncard_le_one (Set.toFinite _)).1 hf i hi f hff
        rw [this]
        exact hfp t ht
      · exact hall t ht i hi
    · obtain ⟨f, hff, hfp⟩ := hne h
      exact ⟨f, hff, hfp T le_rfl⟩
  · rintro ⟨T, p, hall, hne⟩
    refine ⟨T, p, fun t ht i _ => hall t ht i, fun h => ?_⟩
    obtain ⟨f, hff, -⟩ := hne h
    exact ⟨f, hff, fun t ht => hall t ht f⟩

end Entity

/-! ## The model -/

/-- A mobility run is **admitted** from `c₀`: the admission of the engine (`Parts.mobilityAdmitted`:
it starts in `c₀`, its frames meet the frames meaning, fewer robots than the team are faulty, every
robot completes infinitely many cycles), and co-located robots act as one entity
([Pramanick2025Mobility] §2, p. 5). -/
def OpaqueAdmitted (X : Compose.Parts) (axes : PlaneAxes) {k : ℕ} {alg : PlaneAlgo axes k}
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (r : PlaneMobilityRun axes alg) : Prop :=
  X.mobilityAdmitted axes c₀ r ∧ OneEntity r

/-- The **event branch** of the variant: indulgent gathering ([Pramanick2025Mobility] Definition 1,
p. 2) in some / every admitted mobility run, and the uniform bounds in epochs of all robots. -/
def opaqueEvents (X : Compose.Parts) (axes : PlaneAxes) : Compose.EventReadings axes where
  meets k prog w :=
    ∃ h : w.1 = k, ∃ r : PlaneMobilityRun axes (prog.at w.2.pattern),
      OpaqueAdmitted X axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r ∧
      Definition1 r
  solves k prog w :=
    ∀ h : w.1 = k, ∀ r : PlaneMobilityRun axes (prog.at w.2.pattern),
      OpaqueAdmitted X axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r →
      Definition1 r
  timeBound k prog w m :=
    ∀ h : w.1 = k, ∀ r : PlaneMobilityRun axes (prog.at w.2.pattern),
      OpaqueAdmitted X axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r →
      ∀ T, PlaneMobilityRun.EpochsOn r Set.univ m 0 T → Definition1From r T

/-- The **readings** of the variant: those of the parts, with the event branch `opaqueEvents`. -/
def readings_lights_mobility_opaque : Compose.Readings axes_lights_mobility_opaque :=
  { parts_lights_mobility_opaque.readings axes_lights_mobility_opaque
      goal_lights_mobility_opaque with
    ev := opaqueEvents parts_lights_mobility_opaque axes_lights_mobility_opaque }

/-- The variant is read on its event runs. -/
theorem readings_lights_mobility_opaque_events : readings_lights_mobility_opaque.events :=
  ⟨rfl, rfl⟩

/-- The **model** of the variant "Gathering, full lights, mobility faults, opaque, ASYNC" of the
family `gathering` ([Pramanick2025Mobility] §2; the module docstring gives the page of each clause
and the limits).  The team, at least two robots, is supplied by the instance, the program is
uniform, and the size of an instance is its team. -/
noncomputable def model_lights_mobility_opaque : Model :=
  { Compose.modelOfT axes_lights_mobility_opaque goal_lights_mobility_opaque
      readings_lights_mobility_opaque
      (parts_lights_mobility_opaque.admitsIdle axes_lights_mobility_opaque
        goal_lights_mobility_opaque rfl) with
    size := fun w => w.1.1 }

/-- The **assumptions** of the model are the ones the survey records for the variant. -/
theorem model_lights_mobility_opaque_assumptions :
    model_lights_mobility_opaque.assumptions =
      Claims.gathering.assumptions_lights_mobility_opaque := by
  decide

/-- The team belongs to the instance. -/
theorem model_lights_mobility_opaque_teamAt (u : model_lights_mobility_opaque.Algo)
    (w : model_lights_mobility_opaque.World) :
    model_lights_mobility_opaque.teamAt u w = model_lights_mobility_opaque.team w := rfl

/-- The size of an instance is its number of robots. -/
theorem model_lights_mobility_opaque_size (w : model_lights_mobility_opaque.World) :
    model_lights_mobility_opaque.size w = model_lights_mobility_opaque.team w := rfl

/-- The fault budget of a team of `k` robots is `k - 1`: every `f < N`. -/
theorem budget_lights_mobility_opaque (k : ℕ) :
    parts_lights_mobility_opaque.faults.budget axes_lights_mobility_opaque k = k - 1 := rfl

end

end MobilityMatters.Survey.Gathering.Models
