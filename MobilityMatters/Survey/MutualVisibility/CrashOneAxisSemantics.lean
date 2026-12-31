module

public import MobilityMatters.Assemble.Plane.MobilityCompose
public import MobilityMatters.Survey.MutualVisibility.Shared.MrunStayinvCrashOneAxis
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Mobility
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal
public import MobilityMatters.Formalization.Claims.MutualVisibility.CrashOneAxis

@[expose] public section

/-!
# The model of the variant `crash_one_axis` of the family `mutual-visibility` (mobility faults)

Hand-written leaf module of hub task 827: the per-variant step 2b of the value `mobility` of the
axis `faults` (engine Lean 445968cca, hub task 350), through the mobility builder
`Compose.composeMobilityT` (`Assemble/Plane/MobilityCompose.lean`).  `Models/` holds generator
output only; the generator patch that emits this model is posted on #827.

**Source.** [Poudel2021FaultTolerant] (TCS 850:116-134) Theorem 1.1, p. 117 (PDF p. 2): "For any
configuration of N ≥ 3 robots (with lights) positioned initially at distinct points on a plane,
Complete Visibility can be solved tolerating (up to) f ≤ N crash-faulty (w.r.t. mobility) robots
using 3 colors in O(N) time and without collisions in the asynchronous setting under non-rigid
movements, provided that robots have one-axis agreement and the lights of the robots work
correctly even after they experience mobility faults."  Quantifiers (contract accepted by the
coordinator ruling of 8 Dec 2026): ∃ one uniform 3-colour program (N unknown) ∀ N ≥ 3 ∀ injective
start ∀ f ≤ N, fault set and fault times ∀ ASYNC non-rigid schedule ∀ one-axis frames: no
collision (faulty robots included), every correct robot terminates, and within O(N) epochs the
correct robots see each other.  Lower row: [DiLuna2017Mutual] §7 pp. 54-55, one colour does not
suffice, fault-free, explicit termination, N unknown.

| source | Lean name | status |
|---|---|---|
| p. 117 point robots, opaque, anonymous, lights, unlimited visibility, one axis, ASYNC, non-rigid | `axes_crash_one_axis`, `parts_crash_one_axis` | DEFINITION |
| p. 117 mobility faults: a faulty robot stops moving, keeps Look/Compute and its light | `Faults.Mobility.meaning`, event runs `PlaneMobilityRun` via `composeMobilityT` | DEFINITION (engine) |
| p. 117 f ≤ N | budget `crashBudget` with `crashAllButOne` (f ≤ N − 1); see the note on f = N | DEFINITION |
| p. 117 distinct start points | the family goal's start (`Function.Injective`) | DEFINITION |
| p. 117 no collision, faulty robots included (#725) | goal `meaningWithScope … .all` | DEFINITION |
| p. 117 robots terminate | `terminate := true`; the goal reads stillness (`StoppedFrom`, finding PE-weak-termination) | DEFINITION (weak termination) |
| model assumptions = survey's list | `model_crash_one_axis_assumptions` | PROVED |
| sanity: admitted worlds of team 2 and 3 | `crash_one_axis_pairWorld`, `crash_one_axis_lineWorld` | PROVED |
| sanity: the idle program solves every world of team 2, whatever the faults | `crash_one_axis_idle_two_solves`, `crash_one_axis_some_solves` | PROVED |
| sanity: the idle program fails on three collinear robots (fault-free admitted run) | `crash_one_axis_idle_three_not_solves`, `crash_one_axis_not_all_solve` | PROVED |
| [Poudel2021FaultTolerant] Thm 1.1 (row `obligation_Poudel2021FaultTolerant_crash_one_axis_0`) | — | STATED ONLY (the fault-tolerant ASYNC proof is not formalised) |
| [DiLuna2017Mutual] §7 (row `obligation_lb_DiLuna2017Mutual_crash_one_axis_0`) | — | NOT STATED proposed (needs irrevocable termination, engine task #1405; as `lights-async-one-axis`) |
| colour optimality (row `obligation_optimal_colours_crash_one_axis`) | — | STATED ONLY (both halves open here; survey "tight" should read "unknown (2 or 3)", #289) |
| time optimality, open questions | — | text only |

**Readings and their limits.**
* f ≤ N is read as f ≤ N − 1 (`crashAllButOne`).  This loses nothing: the goal speaks only of the
  correct robots (collisions of a correct robot with any robot, the visibility and stopping of
  correct robots), so a run with all N robots faulty satisfies the goal trivially.
* A fault takes effect at the fault event: a faulty robot's progress events do nothing and its
  arrive ends where it is (`EState.mrun`); epochs count every robot, faulty ones included.
* Frames are re-chosen at every activation (finding PE-frames-per-activation): an upper row over
  this model is stronger than the source.
* δ = 1 (finding "Non-rigid delta is fixed to 1"); `size` is the team under injective starts.
* Termination is read as stillness from some time on (finding PE-weak-termination); the source's
  "each robot moves at most once" is not part of the goal.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble
open MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule

noncomputable section

open Classical

/-- The **axes** of the variant "Lights, mobility faults, ASYNC, one axis": `body = point`,
`faults = mobility` (every budget below the team, `crashAllButOne`), `frames = one-axis`,
`memory = lights`, `visibility = unlimited`, ASYNC, non-rigid, and a program may terminate
([Poudel2021FaultTolerant] Theorem 1.1, p. 117). -/
def axes_crash_one_axis : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .lights
  frames := .oneAxis
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .mobility
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  crashAllButOne := true
  terminate := true

/-- The **goal record** of the variant: mutual visibility of the correct robots, any team
(`N ≥ 2`; the row carries `N ≥ 3`), terminating reading. -/
def goal_crash_one_axis : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  gatheringKind := .correct
  visibilityReading := .terminating

/-- The **meanings of the assumptions** of the variant: the value files of the axes, the faults
`mobility`, and the family goal with the collision scope `.all` (hub task 725: a correct robot
collides with no robot, faulty ones included). -/
noncomputable def parts_crash_one_axis : Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Mobility.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaningWithScope
    goal_crash_one_axis false .all

/-- The **model** of the variant "Lights, mobility faults, ASYNC, one axis": the readings of the
parts with the mobility event branch, the team in the instance, one program for every team. -/
noncomputable def model_crash_one_axis : Model :=
  Compose.composeMobilityT axes_crash_one_axis goal_crash_one_axis parts_crash_one_axis rfl

/-- The readings of the model. -/
noncomputable abbrev readings_crash_one_axis : Compose.Readings axes_crash_one_axis :=
  parts_crash_one_axis.mobilityReadings axes_crash_one_axis goal_crash_one_axis

/-- The model reads the event runs (ASYNC, not atomic). -/
theorem readings_crash_one_axis_events : readings_crash_one_axis.events := by
  refine ⟨?_, rfl⟩
  trivial

/-- The **assumptions** of the model are the ones the survey records for the variant. -/
theorem model_crash_one_axis_assumptions :
    model_crash_one_axis.assumptions = Claims.mutual_visibility.assumptions_crash_one_axis := by
  decide

/-- The team belongs to the instance. -/
theorem model_crash_one_axis_teamAt (u : model_crash_one_axis.Algo)
    (w : model_crash_one_axis.World) :
    model_crash_one_axis.teamAt u w = model_crash_one_axis.team w := rfl

/-! ## Sanity facts -/

section Sanity

/-- The idle program never terminates. -/
theorem idle_noHalt_crash_one_axis (k : ℕ) :
    (idlePlaneAlgo axes_crash_one_axis k).NoHalt axes_crash_one_axis := fun _ _ => rfl

/-- **An immobile robot or the idle program**: a program whose target is its own position never
moves in a mobility run. -/
theorem mrun_stayInv_crash_one_axis {n : ℕ} {sys : System (Fin n)} {S : Type*}
    {alg : Algorithm sys S} {paths : PlaneEvents.Paths sys} (r : PlaneEvents.MRun sys alg paths)
    (hstay : ∀ a cf i st, sys.move a cf i (alg.compute st (sys.look a cf i)).2.2 = (cf i).1)
    (hpath : ∀ x z, paths.on x x z → z = x) :
    ∀ t, PlaneEvents.StayInv (r.state t) (fun i => ((r.state 0).conf i).1.1) :=
  Shared.mrun_stayInv r hstay hpath

/-- **The idle program never moves in a mobility run**, faulty robots or not. -/
theorem idle_mrun_pos_crash_one_axis {k : ℕ} (r : PlaneMobilityRun axes_crash_one_axis
      (idlePlaneAlgo axes_crash_one_axis k)) (t : ℕ) (i : Fin k) :
    r.posAt t i = r.posAt 0 i := by
  show ((r.pos t i : P)) = (r.pos 0 i : P)
  exact congrArg (fun x => (x : P))
    ((mrun_stayInv_crash_one_axis r (Compose.idlePlaneAlgo_stay axes_crash_one_axis k)
      (Compose.planePaths_self axes_crash_one_axis _) t i).1)

/-- The first point of the line used by the sanity facts: the origin `(0, 0)`, where robot `0`
of both start configurations (`coaPairStart`, `coaLineStart`) stands. -/
def coaP : P := !₂[0, 0]
/-- The second point of the line used by the sanity facts: the point `(2, 0)` on the first axis,
where robot `1` of both start configurations stands; the midpoint `(1, 0)` of `coaP` and `coaQ`
is robot `2` of `coaLineStart`. -/
def coaQ : P := !₂[2, 0]

/-- **The two line points are distinct**: `coaP` is `(0, 0)` and `coaQ` is `(2, 0)`, so they
differ in their first coordinate (the proof projects onto coordinate `0` and reduces).  This is
the only distinctness fact the sanity facts below need: it makes both start configurations
injective, hence their worlds admitted. -/
theorem coaP_ne_coaQ : coaP ≠ coaQ := by
  intro h
  have := congrArg (fun x : P => x 0) h
  simp [coaP, coaQ] at this

/-- Three collinear robots, robot `2` at the midpoint of the other two. -/
def coaLineStart : Config 3 := ![coaP, coaQ, _root_.midpoint ℝ coaP coaQ]

/-- **The three collinear robots start at distinct points**: `coaP`, `coaQ` and their midpoint
are pairwise different (`left_eq_midpoint_iff` and `right_eq_midpoint_iff` reduce the two midpoint
cases to `coaP_ne_coaQ`; the outer pair is that lemma itself).  Hence `coaLineStart` is an
admitted start of team 3, which `crash_one_axis_lineWorld` needs. -/
theorem coaLineStart_injective : Function.Injective coaLineStart := by
  intro i j hij
  have h1 : coaP ≠ _root_.midpoint ℝ coaP coaQ :=
    fun h => coaP_ne_coaQ ((left_eq_midpoint_iff ℝ).mp h)
  have h2 : coaQ ≠ _root_.midpoint ℝ coaP coaQ :=
    fun h => coaP_ne_coaQ ((right_eq_midpoint_iff ℝ).mp h)
  fin_cases i <;> fin_cases j <;> simp_all [coaLineStart, coaP_ne_coaQ, coaP_ne_coaQ.symm]

/-- Two robots at distinct points. -/
def coaPairStart : Config 2 := ![coaP, coaQ]

/-- **The two robots start at distinct points**: `coaPairStart` is `![coaP, coaQ]`, injective by
`coaP_ne_coaQ`, so team 2 has an admitted world (`crash_one_axis_pairWorld`). -/
theorem coaPairStart_injective : Function.Injective coaPairStart := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [coaPairStart, coaP_ne_coaQ, coaP_ne_coaQ.symm]

/-- **An admitted world of team 3**: three collinear robots at distinct points. -/
def crash_one_axis_lineWorld : model_crash_one_axis.World :=
  ⟨⟨3, ⟨coaLineStart, 0⟩⟩, ⟨show 2 ≤ 3 by decide, trivial, coaLineStart_injective⟩⟩

/-- **An admitted world of team 2.** -/
def crash_one_axis_pairWorld : model_crash_one_axis.World :=
  ⟨⟨2, ⟨coaPairStart, 0⟩⟩, ⟨show 2 ≤ 2 from le_rfl, trivial, coaPairStart_injective⟩⟩

/-- The idle program of `k` robots, made uniform. -/
def coaIdleUniform (k : ℕ) : model_crash_one_axis.Algo :=
  ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_crash_one_axis k)),
    parts_crash_one_axis.uniform_admissible axes_crash_one_axis goal_crash_one_axis rfl _⟩

/-- The run of the uniform idle program of `k` robots on its own team. -/
theorem coa_uniformRun_idle (k : ℕ) (hk : TeamOk goal_crash_one_axis.team k) :
    Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
      (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
        rfl)
      (coaIdleUniform k) () k =
      ⟨k, PlaneProgram.ofAlgo (idlePlaneAlgo axes_crash_one_axis k),
        parts_crash_one_axis.admitsIdle axes_crash_one_axis goal_crash_one_axis rfl k hk⟩ := by
  simp [Compose.uniformRun, hk, coaIdleUniform]
  rfl

/-- **The idle program of two robots solves every admitted world of team 2**, whatever the
mobility faults: two robots at distinct points see each other, never move and never collide. -/
theorem crash_one_axis_idle_two_solves (w : model_crash_one_axis.World)
    (hw : model_crash_one_axis.team w = 2) :
    model_crash_one_axis.Solves (coaIdleUniform 2) w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  change k = 2 at hw
  subst hw
  have hT : TeamOk goal_crash_one_axis.team 2 := show 2 ≤ 2 from le_rfl
  show (Compose.modelOf axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis).Solves
    (Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
      (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
        rfl)
      (coaIdleUniform 2) () 2) ⟨⟨2, inst⟩, hwf⟩
  rw [coa_uniformRun_idle 2 hT]
  refine ⟨rfl, ?_⟩
  simp only [readings_crash_one_axis_events, ↓reduceIte]
  intro h r hadm
  have hinj : Function.Injective inst.start := hwf.2.2
  have hpos : ∀ t i, r.posAt t i = inst.start i := by
    intro t i
    refine (idle_mrun_pos_crash_one_axis r t i).trans ?_
    show ((r.c₀ i).1.1 : P) = _
    rw [hadm.1]
    rfl
  refine ⟨0, fun t i _ j hij => ?_, fun i _ t' _ => ?_, fun t _ i _ j _ hij => ?_⟩
  · rw [hpos, hpos]; exact fun h' => hij (hinj h')
  · rw [hpos, hpos]
  · intro l hli hlj
    exfalso
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all

/-- The synchronous configurations of a program of three robots (every robot active in every
round, compass frames). -/
def coaSyncConf3 {axes : PlaneAxes} (alg : PlaneAlgo axes 3)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    ℕ → Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)
  | 0 => c₀
  | t + 1 => step (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg)
      Set.univ (Compose.compassAdv 3) (coaSyncConf3 alg c₀ t)

/-- **The idle program of three robots fails on three collinear robots**: in the fault-free,
fair, admitted mobility run built from the synchronous rounds, the middle robot hides the outer
two from each other for ever. -/
theorem crash_one_axis_idle_three_not_solves :
    ¬ model_crash_one_axis.Solves (coaIdleUniform 3) crash_one_axis_lineWorld := by
  have hT : TeamOk goal_crash_one_axis.team 3 := show 2 ≤ 3 by decide
  show ¬ (Compose.modelOf axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis).Solves
    (Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
      (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
        rfl)
      (coaIdleUniform 3) () 3) crash_one_axis_lineWorld
  rw [coa_uniformRun_idle 3 hT]
  rintro ⟨-, hs⟩
  simp only [readings_crash_one_axis_events, ↓reduceIte] at hs
  let axes := axes_crash_one_axis
  let X := parts_crash_one_axis
  let X₀ : Compose.Parts :=
    { X with faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning }
  let a := idlePlaneAlgo axes 3
  let c₀ := PlaneInstance.initialConf axes a rfl (⟨coaLineStart, 0⟩ : PlaneInstance 3)
  let ex : Execution (PlaneAlgo.system axes a) (PlaneAlgo.algorithm axes a) :=
    { conf := coaSyncConf3 a c₀, sched := fun _ => Set.univ,
      adv := fun _ => Compose.compassAdv 3, step_eq := fun _ => rfl }
  let wex := ex.toW (Assemble.PlaneEvents.planePaths_plain (a.noKeep_of_axes rfl))
  have hfair : ex.sched.Fair := fun i t => ⟨t, le_rfl, Set.mem_univ i⟩
  have hframes : X₀.framesOkRun axes a ex.adv :=
    fun _ _ => Compose.framesOf_compassFrame_mem axes.frames
  obtain ⟨hc0, hfr, -, hfairE, -⟩ := X₀.eventAdmitted_wrun (axes := axes) (by decide : 0 < 3) rfl
    (idle_noHalt_crash_one_axis 3) (c₀ := c₀) wex rfl hfair hframes
  let r : PlaneMobilityRun axes a := { toERun := wex.run, data := ⟨∅, fun _ => 0⟩ }
  have hempty : r.data.faulty = ∅ := rfl
  have hpos : ∀ t i, r.posAt t i = coaLineStart i := by
    intro t i
    refine (idle_mrun_pos_crash_one_axis r t i).trans ?_
    show ((r.c₀ i).1.1 : P) = _
    rw [show r.c₀ = c₀ from hc0]
    rfl
  have hnh : ∀ i, ¬ ∃ t, PlaneMobilityRun.HaltsAt r t i := by
    rintro i ⟨t, -, -, a', cf, -, hh⟩
    exact absurd hh Bool.false_ne_true
  have hfairM : ∀ i, (¬ ∃ t, PlaneMobilityRun.HaltsAt r t i) →
      ∀ T, ∃ t ≥ T, PlaneEvents.MRun.Completes r t i := by
    intro i _ T
    obtain ⟨t, ht, hc⟩ := hfairE i (Set.notMem_empty i)
      (PlaneEventRun.not_halts (idle_noHalt_crash_one_axis 3) wex.run i) T
    refine ⟨t, ht, ?_⟩
    show r.ev t = _ ∧ ∃ y, (r.state t).phase i = _
    rw [PlaneEvents.MRun.state_faultFree hempty]
    exact hc
  have hadm : X.mobilityAdmitted axes c₀ r :=
    ⟨hc0, hfr, by rw [hempty]; exact AtMostFaulty.empty _, hfairM,
      fun i t hh => absurd ⟨t, hh⟩ (hnh i)⟩
  obtain ⟨T, -, -, hsee⟩ := hs rfl r hadm
  have hmid (t : ℕ) : r.posAt t 2 = _root_.midpoint ℝ (r.posAt t 0) (r.posAt t 1) := by
    rw [hpos, hpos, hpos]
    rfl
  have hmem : ∀ i, i ∈ correctRobots r.data.faulty := fun i => by
    simp [correctRobots, hempty]
  exact (hsee T le_rfl 0 (hmem 0) 1 (hmem 1) (by simp)) 2 (by decide) (by decide)
    ((congrArg (· ∈ openSegment ℝ (r.posAt T 0) (r.posAt T 1)) (hmid T)).mpr
      (midpoint_mem_openSegment _ _))

/-- **Not every program solves the variant**: the uniform idle program is admitted on the
collinear world of team 3 and does not solve it. -/
theorem crash_one_axis_not_all_solve :
    ∃ u : model_crash_one_axis.Algo, ∃ w : model_crash_one_axis.World,
      model_crash_one_axis.admits u w ∧ ¬ model_crash_one_axis.Solves u w := by
  refine ⟨coaIdleUniform 3, crash_one_axis_lineWorld, ?_, crash_one_axis_idle_three_not_solves⟩
  have hT : TeamOk goal_crash_one_axis.team 3 := show 2 ≤ 3 by decide
  show (Compose.modelOf axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis).admits
    (Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
      (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
        rfl)
      (coaIdleUniform 3) () 3) crash_one_axis_lineWorld
  rw [coa_uniformRun_idle 3 hT]
  rfl

/-- **Some program solves an admitted world** (non-vacuity of the solver side): the idle program
on the world of team 2. -/
theorem crash_one_axis_some_solves :
    ∃ u : model_crash_one_axis.Algo, ∃ w : model_crash_one_axis.World,
      model_crash_one_axis.admits u w ∧ model_crash_one_axis.Solves u w := by
  refine ⟨coaIdleUniform 2, crash_one_axis_pairWorld, ?_,
    crash_one_axis_idle_two_solves _ rfl⟩
  have hT : TeamOk goal_crash_one_axis.team 2 := show 2 ≤ 2 from le_rfl
  show (Compose.modelOf axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis).admits
    (Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
      (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
        rfl)
      (coaIdleUniform 2) () 2) crash_one_axis_pairWorld
  rw [coa_uniformRun_idle 2 hT]
  rfl

end Sanity

end

end MobilityMatters.Survey.MutualVisibility.Models
