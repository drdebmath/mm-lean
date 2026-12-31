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
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Mobility
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.Claims.Gathering.TwoLightsMobility

@[expose] public section

/-!
# The model of the variant `two_lights_mobility` of the family `gathering`

Hand-written leaf module of hub task 7286: rendezvous of two robots with full lights and at most
one mobility fault, ASYNC.

**Source.** [Pramanick2025Mobility], arXiv v2 (page numbers of v2; the theorem numbers of v1
differ, and its algorithm is another one, see the audit #862).  The readings follow the source
contract #862.

| source | Lean name | status |
|---|---|---|
| p. 5 points, anonymous, one algorithm, unlimited visibility | `axes_two_lights_mobility` | DEFINITION |
| p. 5 opaque robots | `opacity := .transparent` (the survey's value; two robots never hide each other) | DEFINITION |
| p. 5 lights: own and other colour visible, the colour is the only memory | `memory := .lights` | DEFINITION |
| p. 5 "robots are disoriented"; p. 8 the adversary fixes the frames | `frames := .none`, re-chosen at every activation | DEFINITION |
| p. 5 distinct colours, not the number of robots, are seen at a point | `multiplicity := .none` | DEFINITION |
| p. 5 Look, Compute, Move; ASYNC; every move of a mobile robot ends at its destination | event runs `PlaneMobilityRun`, `movement := .rigid` | DEFINITION (accepted leaf #350) |
| p. 5 mobility faults, at any time, permanent, the light keeps working; `f ≤ 1` | `Parts.mobilityAdmitted`, `faultBudget := 1` | DEFINITION (accepted leaf #350) |
| p. 5 every robot, faulty or not, is activated infinitely often | `Parts.mobilityAdmitted` | DEFINITION |
| p. 5 co-located robots act as a single entity | `PlaneEvents.MRun.ColocatedAsOne` in `IndulgentAdmitted` | DEFINITION (accepted leaf #350), see the limits |
| p. 2 Definition 1, indulgent gathering | `PlaneEvents.MRun.IndulgentGatheredFrom` in `indulgentEvents` | DEFINITION (accepted leaf #350) |
| Definition 1, word for word, is this goal when at most one robot is faulty | `indulgent_iff_definition1` | PROVED |
| the assumptions are the survey's | `model_two_lights_mobility_assumptions` | PROVED |
| p. 7 Theorem 2, p. 14 Theorem 3 | `Rows/TwoLightsMobility.lean` | see that file |

**Readings and their limits.**
* **Frames** are chosen again at every activation (engine finding PE-frames-per-activation).  The
  adversary of the source does so too ("whenever the two robots have the same color, the adversary
  fixes their coordinate systems as mirror images", p. 8).  Theorem 3 is stronger over this model
  than for a fixed frame per robot, Theorem 2 is weaker.
* **Co-located robots.**  The leaf's clause constrains two robots at one point that both hold a
  snapshot; the text also asks that they are activated together (#858, finding F2).  The rows do not
  depend on this: Theorem 3 is proved without the clause, and in the runs of Theorem 2 no robot
  looks while the two robots share a point (`Rows/TwoLightsMobility.lean`).
* **Start**: "an arbitrary configuration" (p. 2), so a common start point is admitted.  The initial
  colour is one colour, chosen by the program.
* **Termination** (p. 14, "they both terminate") is read as standing still for ever from some time
  on (engine finding PE-weak-termination).
* **Time**: the source gives `O(1)` epochs for fault-free runs only (p. 14).  The survey's row says
  "finite", and the model's epochs count both robots.
* The event branch is not `composeMobilityT`: the family's goal kind `reachesCrashed` is guarded by
  the crash value of the axis `faults`, so it is false for mobility faults.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble
open MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane

noncomputable section

/-- The **axes** of the variant "Rendezvous, full lights, a mobility fault, ASYNC" of the family
`gathering`: `body = point`, `faults = mobility` with the budget 1 (the `(2, 1)`-mobility system),
`memory = lights`, `movement = rigid`, `opacity = transparent`, `visibility = unlimited`, ASYNC, no
common compass and no chirality ([Pramanick2025Mobility] §2, p. 5). -/
def axes_two_lights_mobility : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .lights
  frames := .none
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .mobility
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 1

/-- The **goal record** of the variant: gathering of two robots.  The goal itself is
`indulgentEvents`. -/
def goal_two_lights_mobility : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .two

/-- The **meanings of the assumptions** of the variant: one value file per axis. -/
def parts_two_lights_mobility : Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Mobility.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning
    goal_two_lights_mobility

/-- A mobility run is **admitted** from `c₀`: the admission of the engine (`Parts.mobilityAdmitted`:
it starts in `c₀`, its frames meet the frames meaning, at most one robot is faulty, every robot
completes infinitely many cycles), and co-located robots act as one entity
([Pramanick2025Mobility] §2, p. 5). -/
def IndulgentAdmitted (X : Compose.Parts) (axes : PlaneAxes) {k : ℕ} {alg : PlaneAlgo axes k}
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (r : PlaneMobilityRun axes alg) : Prop :=
  X.mobilityAdmitted axes c₀ r ∧ PlaneEvents.MRun.ColocatedAsOne r

/-- The **event branch** of the variant: indulgent gathering ([Pramanick2025Mobility] Definition 1,
p. 2) in some / every admitted mobility run, and the uniform bounds in epochs of both robots. -/
def indulgentEvents (X : Compose.Parts) (axes : PlaneAxes) : Compose.EventReadings axes where
  meets k prog w :=
    ∃ h : w.1 = k, ∃ r : PlaneMobilityRun axes (prog.at w.2.pattern),
      IndulgentAdmitted X axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r ∧
      PlaneEvents.MRun.IndulgentGathering r
  solves k prog w :=
    ∀ h : w.1 = k, ∀ r : PlaneMobilityRun axes (prog.at w.2.pattern),
      IndulgentAdmitted X axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r →
      PlaneEvents.MRun.IndulgentGathering r
  timeBound k prog w m :=
    ∀ h : w.1 = k, ∀ r : PlaneMobilityRun axes (prog.at w.2.pattern),
      IndulgentAdmitted X axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r →
      ∀ T, PlaneMobilityRun.EpochsOn r Set.univ m 0 T →
        PlaneEvents.MRun.IndulgentGatheredFrom r T

/-- The **readings** of the variant: those of the parts, with the event branch
`indulgentEvents`. -/
def readings_two_lights_mobility : Compose.Readings axes_two_lights_mobility :=
  { parts_two_lights_mobility.readings axes_two_lights_mobility goal_two_lights_mobility with
    ev := indulgentEvents parts_two_lights_mobility axes_two_lights_mobility }

/-- The variant is read on its event runs. -/
theorem readings_two_lights_mobility_events : readings_two_lights_mobility.events := ⟨rfl, rfl⟩

/-- The **model** of the variant "Rendezvous, full lights, a mobility fault, ASYNC" of the family
`gathering` ([Pramanick2025Mobility] §2; the module docstring gives the page of each clause and the
limits).  The team, two robots, is supplied by the instance; the program is uniform. -/
noncomputable def model_two_lights_mobility : Model :=
  Compose.modelOfT axes_two_lights_mobility goal_two_lights_mobility readings_two_lights_mobility
    (parts_two_lights_mobility.admitsIdle axes_two_lights_mobility goal_two_lights_mobility rfl)

/-- The **assumptions** of the model are the ones the survey records for the variant. -/
theorem model_two_lights_mobility_assumptions :
    model_two_lights_mobility.assumptions = Claims.gathering.assumptions_two_lights_mobility := by
  decide

/-- The team belongs to the instance. -/
theorem model_two_lights_mobility_teamAt (u : model_two_lights_mobility.Algo)
    (w : model_two_lights_mobility.World) :
    model_two_lights_mobility.teamAt u w = model_two_lights_mobility.team w := rfl

/-- **The goal is Definition 1** ([Pramanick2025Mobility] p. 2): with two robots, at most one of
them faulty, the run gathers in the sense of the leaf exactly when, from some time on, the
non-faulty robots stand at one point which, if some robot is faulty, is the place where a faulty
robot stands for ever. -/
theorem indulgent_iff_definition1 {alg : PlaneAlgo axes_two_lights_mobility 2}
    (r : PlaneMobilityRun axes_two_lights_mobility alg) (hf : r.data.faulty.ncard ≤ 1) :
    PlaneEvents.MRun.IndulgentGathering r ↔
      ∃ T p, (∀ t ≥ T, ∀ i, i ∉ r.data.faulty → r.pos t i = p) ∧
        (r.data.faulty.Nonempty → ∃ f ∈ r.data.faulty, ∀ t ≥ T, r.pos t f = p) := by
  constructor
  · rintro ⟨T, p, hall, hne⟩
    refine ⟨T, p, fun t ht i _ => hall t ht i, fun h => ?_⟩
    obtain ⟨f, hff, -⟩ := hne h
    exact ⟨f, hff, fun t ht => hall t ht f⟩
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

end

end MobilityMatters.Survey.Gathering.Models
