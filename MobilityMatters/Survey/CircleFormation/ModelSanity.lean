module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.CircleFormation.Goal
public import MobilityMatters.Assemble.Plane.EventCore
public import MobilityMatters.Assemble.Plane.Uniform
public import MobilityMatters.Assemble.Plane.Assumptions.Family.UniversalPatternFormation.Goal

@[expose] public section

/-!
# Circle formation: sanity of the goal readings on the plane engine (hub task 352, item D)

For both readings of the family's goal leaf (`meaningOf false` = `basic`, `meaningOf true` =
`ssync`), the sanity pair on the **idle program** (every robot stays where it is):

* **S1** (some program meets the goal on some admitted instance): three robots at distinct points
  of the unit circle (`circleWorld`, distinct start `start_circleWorld`) -- the idle program meets
  the goal on every fault-free round run (`idle_meets_circle`; such runs exist: `exists_run`) and on
  every event run (`idle_event_meets_circle`, the ASYNC runs of `basic`);
* **S2** (not every program meets it): three robots at distinct points of one line
  (`lineWorld`, distinct start `start_lineWorld`) -- the idle program fails the goal on every round
  run (`idle_fails_line`) and every event run (`idle_event_fails_line`), since three collinear points
  are on no circle (`not_goalOnCircle_line`).

| item | Lean | status |
|---|---|---|
| S1, round runs (SSYNC/FSYNC engine), both readings | `idle_meets_circle`, `exists_run` | PROVED |
| S1, event runs (ASYNC), both readings | `idle_event_meets_circle` | PROVED |
| S2, round runs, both readings | `idle_fails_line` | PROVED |
| S2, event runs, both readings | `idle_event_fails_line` | PROVED |
| S1/S2 over the generated `model_basic` / `model_ssync` | -- | NOT STATED: the models are generated at the coordinator's step 2b of hub task 352 |

`planePaths_self'` and `idle_event_pos'` are local copies of `Compose.planePaths_self` and
`Compose.idle_event_pos`: importing `ComposeFacts.lean` would bring the import closure to 108.
-/

namespace MobilityMatters.Survey.CircleFormation.ModelSanity

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Assemble.Plane.Assumptions.Family.CircleFormation.Goal
open MobilityMatters.Common (NoFaults step_inactive)

noncomputable section

/-- Three robots on one line, at `(0,0)`, `(1,0)`, `(2,0)`. -/
def lineConf : Config 3 := fun i => !₂[(i.val : ℝ), 0]

/-- **The three collinear points are distinct**: `lineConf` is injective, so the three robots of
the line instance stand at three different points of the line.

The first coordinate of the point of robot `i` is `i.val`, and `0, 1, 2` are pairwise different, so
an equality of points gives `i.val = j.val` (`firstCoord_eq`, then a cast from `ℝ` to `ℕ`) and
hence `i = j`.

Role: the start condition of every reading `meaningOf b` is injectivity of the start configuration
alone (`start_iff` in the family's goal file), so this is what makes the line instance `lineWorld`
an **admitted** instance (`start_lineWorld`). Distinctness is not what makes the goal fail there:
collinearity is (`not_goalOnCircle_line`). -/
theorem lineConf_injective : Function.Injective lineConf := by
  intro i j h
  have h1 : (i.val : ℝ) = j.val := firstCoord_eq h
  exact Fin.ext (by exact_mod_cast h1)

/-- Three distinct points of one line are on no circle. -/
theorem not_goalOnCircle_line : ¬ GoalOnCircle (fun _ : ℕ => lineConf) := by
  rintro ⟨T, o, r, -, h⟩
  have hd : ∀ i : Fin 3, ((i.val : ℝ) - o 0) ^ 2 + (0 - o 1) ^ 2 = r ^ 2 := by
    intro i
    have h1 : dist (lineConf i) o = r := (h T le_rfl).2 i
    have h2 : dist (lineConf i) o ^ 2 = r ^ 2 := by rw [h1]
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)] at h2
    simpa [lineConf, Fin.sum_univ_two, Real.dist_eq, sq_abs] using h2
  have e0 := hd 0
  have e1 := hd 1
  have e2 := hd 2
  norm_num at e0 e1 e2
  nlinarith [e0, e1, e2]

/-- **Neither reading of the goal holds on the line configuration**: the frozen reading
(`b = false`) and the `ssync` reading (`b = true`) both fail on the configuration that stays at
`lineConf` forever.

Both readings imply the `ssync` goal `GoalOnCircle` (`circleGoal_imp_goalOnCircle`), and three
distinct collinear points are on no circle (`not_goalOnCircle_line`); the frozen reading's own goal
is stronger, so it fails too.

Role: the mathematical reason why the idle program fails S2 on the line instance, both in the round
runs (`idle_fails_line`) and in the event runs (`idle_event_fails_line`). -/
theorem not_circleGoal_line (b : Bool) : ¬ circleGoal b (fun _ : ℕ => lineConf) :=
  fun h => not_goalOnCircle_line (circleGoal_imp_goalOnCircle b h)

/-- **Both readings hold on the frozen unit circle**: the configuration that stays at
`onUnitCircle` forever meets the frozen goal (the robots are frozen on their circle from round `0`)
and the `ssync` goal (three distinct points of one fixed circle of radius `1`).

It follows from the survey's `goal_satisfiable` (`Goal (stayOnCircle)`) through
`circleGoal_of_goal`, which transports the frozen goal to either reading.

Role: the **witness of S1**. With `idle_round_pos` (round runs) and `idle_event_pos'` (event runs)
it shows that the idle program meets the goal on the circle instance: `idle_meets_circle`,
`idle_event_meets_circle`. -/
theorem circleGoal_stay (b : Bool) : circleGoal b (stayOnCircle : ℕ → Config 3) :=
  circleGoal_of_goal b goal_satisfiable

/-- The instance of S1: three robots at distinct points of the unit circle. -/
def circleWorld : PlaneInstance 3 := ⟨onUnitCircle, 0⟩

/-- The instance of S2: three robots at distinct points of one line. -/
def lineWorld : PlaneInstance 3 := ⟨lineConf, 0⟩

/-- **The circle instance is admitted**: on the three robots of `circleWorld`, for both readings,
every system of axes and every meaning of visibility, the start condition of `meaningOf b` holds.

The family's start condition is only that the robots start at distinct points (`start_iff`), and
`onUnitCircle` is injective (`onUnitCircle_injective`); the axes and the visibility meaning play no
part in it, which is why they are arbitrary hypotheses here.

Role: the "admitted instance" half of S1 -- an instance on which some program does meet the goal
(`exists_run`, `idle_meets_circle`). -/
theorem start_circleWorld (b : Bool) (axes : PlaneAxes) (V : Model.Visibility.Meaning) :
    (meaningOf b).start axes V ⟨3, circleWorld⟩ :=
  onUnitCircle_injective

/-- **The line instance is admitted**: on the three robots of `lineWorld`, for both readings,
every system of axes and every meaning of visibility, the start condition of `meaningOf b` holds.

As for `start_circleWorld`, the start condition is only injectivity of the start configuration
(`start_iff`); here that is `lineConf_injective`. The robots are at distinct points, so the
instance is legitimate: S2 is not cheating by starting two robots at one point.

Role: the "admitted instance" half of S2 (`idle_fails_line`, `idle_event_fails_line`). -/
theorem start_lineWorld (b : Bool) (axes : PlaneAxes) (V : Model.Visibility.Meaning) :
    (meaningOf b).start axes V ⟨3, lineWorld⟩ :=
  lineConf_injective

/-- **The idle program never moves in a fault-free round run**: in a round run of
`idlePlaneAlgo` that starts at the initial configuration of the instance `w` and in which no robot
ever crashes, the position of every robot in every round is its start position.

Hypotheses. `he : NoFaults e` says that no robot crashes (the family has no faults, so every run
we care about is fault-free); it is what the universal-pattern-formation lemma `idle_pos` asks for.
`h0` pins the first configuration of the run to `PlaneInstance.initialConf` of `w`, i.e. to the
start configuration of the instance with the engine's initial lights and states.

The conclusion is about the **positions**: `(e.conf t i).1.1` is the point of robot `i` at round
`t`, forgetting lights and internal states.

Role: the bridge from a statement about the start configuration to a statement about a whole run.
`idle_meets_circle` and `idle_fails_line` rewrite their goal with it, since the goal of either
reading reads the run's positions only. -/
theorem idle_round_pos (axes : PlaneAxes) (w : PlaneInstance 3)
    (e : PlaneRun axes (idlePlaneAlgo axes 3)) (he : NoFaults e)
    (h0 : e.conf 0 = PlaneInstance.initialConf axes _ rfl w) :
    (fun t i => (e.conf t i).1.1) = fun _ : ℕ => w.start := by
  funext t i
  have h : (e.conf t i).1.1 = (e.conf 0 i).1.1 :=
    congrFun (Family.UniversalPatternFormation.Goal.idle_pos axes e he t) i
  rw [h, h0]
  rfl

/-- **S1 on the round runs**: in every fault-free round run of the idle program started at the
circle instance `circleWorld`, both readings of the family's goal hold.

The hypotheses are those of `idle_round_pos`: no robot crashes, and the run begins at the initial
configuration of `circleWorld`. The pattern argument `circleWorld.pattern` (the empty multiset) and
the fault meaning `Model.Faults.None.meaning` are unused: this family's goal reads only the run's
positions.

Proof: the run's positions are the frozen `onUnitCircle` (`idle_round_pos`), and both readings hold
on it (`circleGoal_stay`).

Role: S1 for the plane engine's **round runs** (the SSYNC/FSYNC schedulers): some program (the idle
one) meets the goal on an admitted instance. -/
theorem idle_meets_circle (b : Bool) (axes : PlaneAxes)
    (e : PlaneRun axes (idlePlaneAlgo axes 3)) (he : NoFaults e)
    (h0 : e.conf 0 = PlaneInstance.initialConf axes _ rfl circleWorld) :
    (meaningOf b).holdsRun Model.Faults.None.meaning e circleWorld.pattern := by
  change circleGoal b (fun t i => (e.conf t i).1.1)
  rw [idle_round_pos axes circleWorld e he h0]
  exact circleGoal_stay b

/-- **S2 on the round runs**: in every fault-free round run of the idle program started at the
line instance `lineWorld`, neither reading of the family's goal holds.

The hypotheses are those of `idle_round_pos`. The failure is not the idle program's fault but the
instance's: three distinct collinear points are on no circle, and staying put keeps them collinear
(`not_circleGoal_line`).

Role: S2 for the plane engine's **round runs**: not every program meets the goal on every admitted
instance, so the goal is not vacuous. -/
theorem idle_fails_line (b : Bool) (axes : PlaneAxes)
    (e : PlaneRun axes (idlePlaneAlgo axes 3)) (he : NoFaults e)
    (h0 : e.conf 0 = PlaneInstance.initialConf axes _ rfl lineWorld) :
    ¬ (meaningOf b).holdsRun Model.Faults.None.meaning e lineWorld.pattern := by
  change ¬ circleGoal b (fun t i => (e.conf t i).1.1)
  rw [idle_round_pos axes lineWorld e he h0]
  exact not_circleGoal_line b

/-- **The idle program has a fault-free round run from any instance**: for every system of axes and
every instance `w` there is a run of `idlePlaneAlgo` with no faults whose first configuration is
`w`'s initial configuration.

The witness is the constant run: no robot is ever activated (the active set of every round is
empty, so every robot keeps its position, colour and state -- `step_inactive`), no robot crashes,
and the adversary is constant, giving every robot the compass frame and travel fraction `1`.

Role: `holdsRun` quantifies over the runs of a program, so S1 (`idle_meets_circle`) needs at least
one admitted run to say something. This lemma supplies one for every instance; combined with
`start_circleWorld` it makes S1 non-vacuous. -/
theorem exists_run (axes : PlaneAxes) (w : PlaneInstance 3) :
    ∃ e : PlaneRun axes (idlePlaneAlgo axes 3), NoFaults e ∧
      e.conf 0 = PlaneInstance.initialConf axes _ rfl w := by
  refine ⟨⟨fun _ => PlaneInstance.initialConf axes _ rfl w, fun _ => ∅,
    fun _ => (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv 3)⟩, ?_, rfl⟩
  intro t i
  exact (step_inactive _ _ _ _ _ (Set.notMem_empty i)).symm

/-- A path of the plane from a point to itself stays at the point (a copy of
`Compose.planePaths_self`, whose file `ComposeFacts.lean` would bring the closure to 108). -/
private theorem planePaths_self' (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k) :
    ∀ x z, (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg).on x x z → z = x := by
  intro x z h
  have h' : (show P from z) ∈ segment ℝ (show P from x) (show P from x) := h
  rw [segment_same] at h'
  exact h'

/-- The idle program never moves in an event run (as `Compose.idle_event_pos`). -/
theorem idle_event_pos' (axes : PlaneAxes) {k : ℕ}
    (r : PlaneEventRun axes (idlePlaneAlgo axes k)) (t : ℕ) (i : Fin k) :
    r.posAt t i = r.posAt 0 i :=
  ((MobilityMatters.Assemble.PlaneEvents.ERun.pos_const r (Compose.idlePlaneAlgo_stay axes k)
    (planePaths_self' axes _) t) i).1

/-- **S1 on the event runs**: in every event run (the ASYNC scheduler) of the idle program whose
first configuration is the unit-circle configuration, both readings of the family's goal hold.

Hypothesis `h0 : ∀ i, r.posAt 0 i = onUnitCircle i` fixes the start: the robots begin at the three
distinct points of the unit circle. The crash set `cr`, the termination times `tm` and the pattern
`pat` are unused, since this family has no faults and its goal reads only the positions.

Proof: the idle program does not move in an event run (`idle_event_pos'`), so the positions are the
frozen `onUnitCircle`, on which both readings hold (`circleGoal_stay`).

Role: S1 for the plane engine's **event runs** -- the ASYNC executions of the `basic` variant, whose
goal must not need the round structure. -/
theorem idle_event_meets_circle (b : Bool) (axes : PlaneAxes)
    (r : PlaneEventRun axes (idlePlaneAlgo axes 3)) (h0 : ∀ i, r.posAt 0 i = onUnitCircle i)
    (cr : Set (Fin 3)) (tm : Fin 3 → ℕ) (pat : Multiset P) :
    (meaningOf b).holdsEv Model.Faults.None.meaning r.posAt cr tm pat := by
  have hpos : r.posAt = (stayOnCircle : ℕ → Config 3) := by
    funext t i
    rw [idle_event_pos' axes r t i, h0]
    rfl
  change circleGoal b r.posAt
  rw [hpos]
  exact circleGoal_stay b

/-- **S2 on the event runs**: in every event run of the idle program whose first configuration is
the collinear configuration `lineConf`, neither reading of the family's goal holds.

The hypotheses are those of `idle_event_meets_circle`, with the line start; `cr`, `tm` and `pat`
are again unused. The run's positions are the frozen `lineConf` (`idle_event_pos'`), and no circle
contains three distinct collinear points (`not_circleGoal_line`).

Role: S2 for the plane engine's **event runs**: the goal is refuted on an admitted instance in the
ASYNC execution too, so S1/S2 are not an artefact of the round structure. -/
theorem idle_event_fails_line (b : Bool) (axes : PlaneAxes)
    (r : PlaneEventRun axes (idlePlaneAlgo axes 3)) (h0 : ∀ i, r.posAt 0 i = lineConf i)
    (cr : Set (Fin 3)) (tm : Fin 3 → ℕ) (pat : Multiset P) :
    ¬ (meaningOf b).holdsEv Model.Faults.None.meaning r.posAt cr tm pat := by
  have hpos : r.posAt = (fun _ : ℕ => lineConf) := by
    funext t i
    rw [idle_event_pos' axes r t i, h0]
  change ¬ circleGoal b r.posAt
  rw [hpos]
  exact not_circleGoal_line b

end

end MobilityMatters.Survey.CircleFormation.ModelSanity
