module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Weak
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Assemble.Plane.InstantComputeSchedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.Gathering.CrashAsyncRestricted

@[expose] public section

/-!
# The model of the variant `crash_async_restricted` of the family `gathering`

HAND-WRITTEN LEAF (hub task 813), not a generated file: the model is built over the ASYNC_IC
readings of `Assemble/Plane/InstantComputeSchedule.lean` (hub task 787: `composeICT`, `icPolicy`,
`crashWith sourceBudget`, the team guard `7 ≤ k`), as the coordinator's note of 11 Dec 2026 asks.
The step-2b generator patch posted on hub task 813 (11 Dec 2026) moves the model definitions
(axes, goal, parts, `model_crash_async_restricted`) into the generated `Models/` file; the
witness section (namespace `CrashAsyncRestricted`) stays in this file.

**The assumptions of [Pattanayak2019Crash] and their Lean reading** (source contract hub task 813,
notes 1-3/3; ruling of 8 Dec 2026; Problem 2, Sec. 6.1, PDF p. 6; Sec. 5, PDF p. 6; Sec. 6,
PDF p. 7; Theorem 3, PDF p. 8).

* Robots: anonymous, oblivious, silent point robots with unlimited visibility that do not hide
  each other (`body = point`, `memory = oblivious`, `ids = anonymous`, `visibility = unlimited`,
  `opacity = transparent`); deterministic programs, no colours.
* No agreement on coordinates: `frames = none` (every similarity, reflections included),
  re-chosen at every activation (engine finding PE-frames-per-activation: upper rows over this
  model are stronger than the source's, impossibilities weaker).
* Weak multiplicity detection: `multiplicity = weak`.
* Scheduler ASYNC_IC (Sec. 5, p. 6: Look and Compute at one instant, the Move starts at once,
  Move delays finite and adversarial): the event runs of the parts (`scheduler = async`,
  `atomicAsync = false`) restricted by `icPolicy` (`InstantCompute`: every Look and Compute lies
  in a block, `InstantComputeSchedule.Block`), applied alike in `meets`, `solves` and `timeBound`.
* Crashes: at most `⌊n/2⌋ - 2` crashed robots at any times (Problem 2): `faults = crash` read
  through `crashWith sourceBudget`, `sourceBudget _ k = k / 2 - 2`; the fields `faultBudget` and
  `crashAllButOne` of the axes are not read by this model.
* Team: `n ≥ 7` (Problem 2, Theorem 3): the readings' guard `7 ≤ k` (`seven_le_team`); the survey
  records `three-plus` (correction approved in hub task 255).
* Start (`start = restricted`): the legal starts, at most one multiplicity point (Def. p. 3), as the
  parts' start condition `.atMostOneMultiplicity` (`legal_start`; engine task 374). NOT FORMALISED
  here: the exclusion of the symmetric families `C(0)`, `C(1/k)`, `C(1/2)`, `C(1/2 + 1/k)` (Sec. 6,
  p. 7), which is a row class of Theorem 3 once those families are defined (the A3 leaf of the
  ruling of 8 Dec 2026, not yet filed); the model admits them.
* Movement: non-rigid segment moves (`movement = .nonRigid 1`, as the sibling variant `crash`,
  Behavior 1 p. 3). Algorithm 5 moves some robots along circular arcs (PDF p. 8); the plane engine
  moves along segments. This deviation is open (movement ruling), and is why Theorem 3 is
  withheld.
* Goal: the correct robots meet at one point and stay there (`gatheringKind = correct`), the
  correct set read from the crash witness of the run.
* The assumption list: the assembler has no `start` axis, so the model's list is
  `axesToAssumptions` with `("start", "restricted")` inserted (as `Rendezvous/Models/Async.lean`
  adds `knowledge`); `assumptions_check` proves it equal to the survey's list.

| row / item | source | Lean | status |
|---|---|---|---|
| result row, Algorithm 5 gathers for `n ≥ 7`, `f ≤ ⌊n/2⌋-2` | Thm 3 p. 8 | `RESULT_NOT_STATED` (claims file) | WITHHELD (movement ruling open; symmetric-family class A3 missing; proof disputed by [Cicerone2020Methodology]) |
| colours optimality (0 colours) | Thm 3 | `OPTIMALITY_NOT_STATED` (claims file) | WITHHELD with the result row |
| time optimality | unknown | comment in the claims file | text only |
| open question 0 | survey | `open_crash_async_restricted_gathering_0` | text only (a comment in the claims file) |
| model assumptions = survey assumptions | | `assumptions_check` | PROVED |
| every world has at least 7 robots and a legal start | Problem 2 | `seven_le_team`, `legal_start` | PROVED |
| every program admits every world; 0 colours per instance | | `admits_all`, `coloursAt_eq_zero` | PROVED |
| admitted worlds of 7 robots: spread on a parabola (distinct points), and a tower | Def. p. 3 | `spreadWorld`, `towerWorld`, `spread_injective` | PROVED |
| the idle program solves the tower, fails on the spread start (fair ASYNC_IC run, no crash, `rrRun_admitted`) | | `idle_solves_tower`, `idle_fails_spread`, `solver_and_failure` | PROVED |

Whether the spread start lies outside the four symmetric families of Sec. 6 is NOT FORMALISED
(A3). The ASYNC_IC policy is not vacuous and
differs from full ASYNC (`InstantComputeSchedule.rrRun_admitted`, `sepRun_admitted`).
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Crash faults, ASYNC, restricted start" of the family
`gathering`: the survey's `body = point`, `faults = crash`, `multiplicity = weak`,
`opacity = transparent`, `visibility = unlimited`, with the source's ASYNC scheduler (event runs,
restricted to ASYNC_IC by the readings). The budget fields are not read (`crashWith`). -/
def axes_crash_async_restricted : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .weak
  visibility := .unlimited
  opacity := .transparent
  faults := .crash
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 1
  crashAllButOne := false

/-- The **goal**: the correct robots meet at one point and remain there. -/
def goal_crash_async_restricted : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .threePlus
  gatheringKind := .correct

/-- The **meanings of the assumptions**, with the legal start (at most one multiplicity point). -/
noncomputable def parts_crash_async_restricted : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Weak.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning
    goal_crash_async_restricted
  startCondition := .atMostOneMultiplicity

/-- The **model** of the variant: the ASYNC_IC readings with the budget `⌊k/2⌋ - 2` and the team
guard `7 ≤ k` (`InstantComputeSchedule.composeICT`), the team from the instance, with the survey's
assumption list (the assembler has no `start` axis). -/
noncomputable def model_crash_async_restricted : Model :=
  { InstantComputeSchedule.composeICT axes_crash_async_restricted goal_crash_async_restricted
      parts_crash_async_restricted rfl with
    assumptions := insertAssumption ("start", "restricted")
      (axesToAssumptions axes_crash_async_restricted goal_crash_async_restricted) }

/-- **The team of a program on an instance is the instance's team.**  `teamAt` is the engine's
per-instance team measure (`Model.teamAt`), read by the `…T` shapes of
`Formalization/TeamFromInstance.lean`; this variant carries the team in the instance (gathering:
the robots are the points of the configuration), and `teamFromInstance` defines
`teamAt _ w := team w` (`TeamFromInstance/Construction.lean`).  So `teamAt u w = team w` holds
definitionally, for every program `u` and every instance `w`, and neither hypothesis is used.
Role: rewrite `teamAt u w` to `team w`, e.g. to read the team guard `7 ≤ k` (`seven_le_team`) as
a bound on `teamAt`. -/
theorem model_crash_async_restricted_teamAt (u : model_crash_async_restricted.Algo)
    (w : model_crash_async_restricted.World) :
    model_crash_async_restricted.teamAt u w = model_crash_async_restricted.team w := rfl

/-! ## The witness section

The instances and runs that show the model of the variant is not vacuous: the assumption check,
the short names used by the witnesses, the idle program with the computation rules of its runs,
the reflexive paths and the constant positions of an idle run, the fixed adversary, and the
spread and tower starts with the two runs of the idle program on them. -/
namespace CrashAsyncRestricted

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.InstantComputeSchedule

noncomputable section

/-- **The model's assumption list is the survey's list for this variant.**  `axesToAssumptions`
of the axes and the goal, with `("start", "restricted")` inserted, equals
`Claims.gathering.assumptions_crash_async_restricted` — decided by computation over the finitely
many axis values. -/
theorem assumptions_check : model_crash_async_restricted.assumptions =
    Claims.gathering.assumptions_crash_async_restricted := by
  decide

/-- The axes of the variant, under a short name for the witnesses below. -/
abbrev axs : PlaneAxes := axes_crash_async_restricted
/-- The goal of the variant, under a short name for the witnesses below. -/
abbrev gl : PlaneGoal := goal_crash_async_restricted
/-- The assumption meanings of the variant (its parts): point bodies, the ASYNC scheduler,
oblivious memory, no frames, non-rigid unit segment moves, weak multiplicity, unlimited
visibility, transparent opacity, crash faults, deterministic programs, anonymous ids, the
gathering goal for the correct robots, and the legal start (at most one multiplicity point). -/
abbrev prt : Parts := parts_crash_async_restricted
/-- The **ASYNC_IC readings** of the parts: their event runs restricted by the instant-compute
policy, with the crash budget `⌊k/2⌋ - 2` and the team guard `7 ≤ k`. -/
abbrev rd : Readings axs := icReadings prt axs gl

/-- The one-step event relation of the readings is the parts' event relation (`rfl` in both
components): the source readings restrict the admission of runs (the policy and the crash
budget), not the way one event is taken. -/
theorem rd_events : rd.events := ⟨rfl, rfl⟩

/-- The **idle program**: every robot stays where it is (`idlePlaneAlgo axs 0`), wrapped as a
model program.  It is admitted on every team the family allows (`Parts.admitsIdle`), because the
idle program meets the light constraint and does not read the light state. -/
def idleU : model_crash_async_restricted.Algo :=
  ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axs 0)),
    fun k hk => Parts.admitsIdle (withCrashBudget prt sourceBudget) axs gl rfl k hk⟩

/-- **The run of the idle program on the team `k`** is the declared program for `k` robots:
`uniformRun` takes the branch of the team guard `hk`, so the result is read off the definition. -/
theorem idleRun (k : ℕ) (hk : TeamOk gl.team k) :
    uniformRun axs gl rd
      (fun k hk => Parts.admitsIdle (withCrashBudget prt sourceBudget) axs gl rfl k hk)
      idleU () k =
    ⟨k, PlaneProgram.ofAlgo (idlePlaneAlgo axs k),
      Parts.admitsIdle (withCrashBudget prt sourceBudget) axs gl rfl k hk⟩ := by
  classical
  unfold uniformRun
  exact @dite_eq_left _ (Classical.propDecidable _) hk _ _ _

/-- **The run of a program `u` on the team `k`** is `⟨k, u.1.run k, u.2 k hk⟩`: the team-free
program run by `k` robots, with the admission that the type of programs carries.  This is the
computation rule of `uniformRun` whenever the team guard holds; `admits_all` reads `admits`
through it. -/
theorem uRun (u : model_crash_async_restricted.Algo) (k : ℕ) (hk : TeamOk gl.team k) :
    uniformRun axs gl rd
      (fun k hk => Parts.admitsIdle (withCrashBudget prt sourceBudget) axs gl rfl k hk)
      u () k = ⟨k, u.1.run k, u.2 k hk⟩ := by
  classical
  unfold uniformRun
  exact @dite_eq_left _ (Classical.propDecidable _) hk _ _ _

/-- The segment paths of any plane algorithm are **reflexive at a point**: a point on the
segment from `x` to `x` is `x` (`segment_same`).  Together with the program staying, this makes
the idle program's moves keep every robot in place. -/
theorem paths_self {k : ℕ} (alg : PlaneAlgo axs k) :
    ∀ x z, (MobilityMatters.Assemble.PlaneEvents.planePaths axs alg).on x x z → z = x := by
  intro x z h
  have h' : (show P from z) ∈ segment ℝ (show P from x) (show P from x) := h
  rw [segment_same] at h'
  exact h'

/-- In every event run of the idle program, **every robot is at every time where it started**:
the positions of the run are constant (`ERun.pos_const`, whose hypotheses are the idle program
staying and the point paths of `paths_self`). -/
theorem idle_pos {k : ℕ} (r : PlaneEventRun axs (idlePlaneAlgo axs k)) (t : ℕ) (i : Fin k) :
    r.posAt t i = r.posAt 0 i :=
  ((MobilityMatters.Assemble.PlaneEvents.ERun.pos_const r (idlePlaneAlgo_stay axs k)
    (paths_self _) t) i).1

/-- The **fixed adversary**: at every activation every robot reads the compass frame with unit
scale — one common, global, time-independent frame, which satisfies the `frames = none` guard
(`fixedAdv_frames`) and so lets `rrRun_admitted` exhibit an admitted run. -/
def fixedAdv (k : ℕ) : PlaneAdv k := ⟨fun _ => compassFrame, fun _ => 1⟩

/-- The fixed adversary **respects the `frames = none` guard** of the parts: its similarity is
the identity (`1`), which lies in the frame group at every activation (frame persistence), and
its scale is the unit scale.  This is the hypothesis of the round-robin run of `idle_fails_spread`. -/
theorem fixedAdv_frames {k : ℕ} (alg : PlaneAlgo axs k) :
    prt.framesOkRun axs alg (fun _ => fixedAdv k) := by
  apply PlaneUnit.withUnit_intro
  · apply Assumptions.Model.FramePersistence.guard_intro
    · intro t i
      change compassFrame.similarity ∈ prt.frames.group.frames
      have hidentity : compassFrame.similarity = 1 := rfl
      rw [hidentity]
      exact prt.frames.group.frames.one_mem
    · intro t i
      rfl
  · apply PlaneUnit.holds_of_one
    intro t i
    rfl

/-- The **spread start**: seven robots at the points `(i, i²)`, `i = 0,…,6`, on a parabola.  The
points are distinct (`spread_injective`), so the start has no multiplicity point and is legal.
It is the start on which the idle program is shown to fail. -/
def spread : Config 7 := fun i => !₂[(i.val : ℝ), (i.val : ℝ) ^ 2]

/-- The spread start is **injective**: equal points have equal first coordinates, hence equal
indices.  So its seven robots occupy distinct positions, and the start has at most one
multiplicity point (`DistinctStart.atMostOneMultiplicity`). -/
theorem spread_injective : Function.Injective spread := by
  intro i j h
  have h0 := congrArg (fun p : P => p 0) h
  simp [spread] at h0
  exact Fin.ext (by exact_mod_cast h0)

/-- The **tower start**: all seven robots at the origin — a single multiplicity point holding all
seven robots, still a legal start under weak multiplicity (at most one multiplicity point). -/
def tower : Config 7 := fun _ => 0

/-- The instance of seven robots at the spread start: team `7`, the world guards (`7 ≤ 7` by
`le_rfl`, the family's team condition `3 ≤ 7` by computation), and the legal start read from
`spread_injective`. -/
def spreadWorld : model_crash_async_restricted.World :=
  ⟨⟨7, ⟨spread, 0⟩⟩, ⟨le_rfl, (by decide : 3 ≤ 7), trivial,
    StartCondition.guard_intro (DistinctStart.atMostOneMultiplicity spread_injective) trivial⟩⟩

/-- The instance of seven robots at the tower start: all robots coincide, so the start condition
holds (`fun _ _ _ _ _ _ _ _ => rfl`, there is only one point). -/
def towerWorld : model_crash_async_restricted.World :=
  ⟨⟨7, ⟨tower, 0⟩⟩, ⟨le_rfl, (by decide : 3 ≤ 7), trivial,
    StartCondition.guard_intro (fun _ _ _ _ _ _ _ _ => rfl) trivial⟩⟩

/-- **Every instance has at least seven robots**: the team guard `7 ≤ k` built into the ASYNC_IC
readings (`icReadings`), carried in the instance itself.  This is the hypothesis `n ≥ 7` of
[Pattanayak2019Crash] Theorem 3. -/
theorem seven_le_team (w : model_crash_async_restricted.World) :
    7 ≤ model_crash_async_restricted.team w := w.2.1

/-- **Every instance starts from a legal start**: at most one multiplicity point
(`AtMostOneMultiplicity`), the start condition of the parts, read out of the instance's guard
(`StartCondition.guard_holds`). -/
theorem legal_start (w : model_crash_async_restricted.World) :
    AtMostOneMultiplicity w.1.2.start :=
  StartCondition.guard_holds w.2.2.2.2

/-- **Every program admits every instance**: `admits` reads the team only (`uRun`), and a program
run by the team it was written for is admitted.  So the model restricts programs by the team
they are built for, not by their behaviour, and its claims quantify over all programs. -/
theorem admits_all (u : model_crash_async_restricted.Algo) (w : model_crash_async_restricted.World) :
    model_crash_async_restricted.admits u w := by
  change (uniformRun axs gl rd
      (fun k hk => Parts.admitsIdle (withCrashBudget prt sourceBudget) axs gl rfl k hk)
      u () w.1.1).1 = w.1.1
  rw [uRun _ _ w.2.2.1]

/-- **No program uses a colour**: the assembled model declares no colours, so `coloursAt u w = 0`
by definition — the value the colours-optimality row of the variant is stated with. -/
theorem coloursAt_eq_zero (u : model_crash_async_restricted.Algo)
    (w : model_crash_async_restricted.World) : model_crash_async_restricted.coloursAt u w = 0 :=
  rfl

/-- **The idle program solves the tower instance**: the seven robots already coincide at the
origin and stay there (`idle_pos`), so the correct robots meet at one point and remain there. -/
theorem idle_solves_tower : model_crash_async_restricted.Solves idleU towerWorld := by
  change (modelOf axs gl rd).Solves (uniformRun axs gl rd
      (fun k hk => Parts.admitsIdle (withCrashBudget prt sourceBudget) axs gl rfl k hk)
      idleU () 7) towerWorld
  rw [idleRun 7 (by decide : 3 ≤ 7)]
  refine ⟨rfl, ?_⟩
  simp only [rd_events, ite_true]
  intro h r d hadm
  have hr0 := (Parts.eventAdmitted.core hadm.1).1
  refine ⟨0, (0 : P), fun t _ i _ => ?_⟩
  have h1 : r.posAt t i = r.posAt 0 i := idle_pos (k := 7) r t i
  rw [h1]
  change (r.c₀ i).1.1 = (0 : P)
  rw [hr0]
  rfl

/-- **The idle program fails on the spread instance**: its positions never change (`idle_pos`)
and robots `0` and `1` start at the distinct points `(0,0)` and `(1,1)`, so they never meet.  The
failing run is the round-robin run without crashes, fair and ASYNC_IC with the fixed adversary
(`rrRun_admitted`). -/
theorem idle_fails_spread : ¬ model_crash_async_restricted.Solves idleU spreadWorld := by
  change ¬ (modelOf axs gl rd).Solves (uniformRun axs gl rd
      (fun k hk => Parts.admitsIdle (withCrashBudget prt sourceBudget) axs gl rfl k hk)
      idleU () 7) spreadWorld
  rw [idleRun 7 (by decide : 3 ≤ 7)]
  rintro ⟨-, hs⟩
  simp only [rd_events, ite_true] at hs
  let c₀ := PlaneInstance.initialConf axs (idlePlaneAlgo axs 7) rfl spreadWorld.1.2
  let r : PlaneEventRun axs (idlePlaneAlgo axs 7) :=
    rrRun (alg := PlaneAlgo.algorithm axs (idlePlaneAlgo axs 7))
      (paths := MobilityMatters.Assemble.PlaneEvents.planePaths axs (idlePlaneAlgo axs 7))
      c₀ (fun _ => fixedAdv 7) (by norm_num)
  obtain ⟨hadm, hic⟩ := rrRun_admitted prt axs (alg := idlePlaneAlgo axs 7) (by norm_num)
    (PlaneAlgo.noHalt_of_axes _ rfl) c₀ (fun _ => fixedAdv 7) (fixedAdv_frames (idlePlaneAlgo axs 7)) sourceBudget
  obtain ⟨T, p, hp⟩ := hs rfl r (noCrash r) ⟨hadm, hic⟩
  have hpos (q : Fin 7) : r.posAt T q = spread q := by
    rw [idle_pos r T q]
    rfl
  have h0 := hp T le_rfl 0 (by simp [correctRobots, noCrash])
  have h1 := hp T le_rfl 1 (by simp [correctRobots, noCrash])
  have := spread_injective ((hpos 0).symm.trans (h0.trans (h1.symm.trans (hpos 1))))
  exact absurd this (by decide)

/-- **The model is not vacuous and its goal is not automatic**: the idle program is admitted on
both instances, solves the tower and fails on the spread start.  So an admitted instance exists
on which some program fails. -/
theorem solver_and_failure :
    model_crash_async_restricted.admits idleU towerWorld ∧
      model_crash_async_restricted.Solves idleU towerWorld ∧
      model_crash_async_restricted.admits idleU spreadWorld ∧
      ¬ model_crash_async_restricted.Solves idleU spreadWorld :=
  ⟨admits_all _ _, idle_solves_tower, admits_all _ _, idle_fails_spread⟩

end

end CrashAsyncRestricted

end MobilityMatters.Survey.Gathering.Models
