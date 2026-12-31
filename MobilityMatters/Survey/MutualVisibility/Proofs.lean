module

public import MobilityMatters.Survey.MutualVisibility.Readiness
public import MobilityMatters.Survey.MutualVisibility.PlaneTimeDiagnosis
public import MobilityMatters.Survey.PatternFormation.ExecutionFacts
public import MobilityMatters.Survey.MutualVisibility.Models.Byzantine
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.Byzantine
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# Mutual visibility: the rows proved over the generated models

The family `mutual-visibility` has a generated model since 5 Nov 2026
(`Survey/MutualVisibility/Models.lean`, assembled with the family
`PlaneFamily.mutualVisibility`, the opaque *Look* and distinct starts).  Since 6 Nov 2026 the
models are **`Assemble.Plane.assembleT`**: one program, uniform across teams, the team being
supplied by the instance; the generated obligations are stated with `ClaimT`, `QuestionOnT`
and `ColourComplexityIsT` on the team classes of their sources.  The tracker is
`verify/survey/mutual-visibility.md`.

| row(s) | obligation | Lean | status |
|---|---|---|---|
| 48 | `obligation_lb_Aljohani2018Faults_byzantine_0` | `proof_lb_Aljohani2018Faults_byzantine_0` | PROVED, with the non-vacuity witnesses below |
| 49 | `obligation_optimal_colours_byzantine` | `proof_optimal_colours_byzantine` | PROVED (the same statement) |
| 50 | `obligation_optimal_time_byzantine` | `proof_optimal_time_byzantine` | PROVED (the same statement) |

**The Byzantine impossibility** ([Aljohani2018Faults], `n = 3`, one Byzantine robot).  The
generated rows are `QuestionOnT M (fun _ => True) (Bound.exact 3) …`: no uniform program meets
the goal on every instance of team three.  For every program of three robots of the
fixed-team assembler `assemble axes_byzantine goal_byzantine`, the instance `byzWorld` starts
the robots `0` and `1` at `(0,0)` and `(2,0)`, and the robot `2` at their midpoint.  The run
`byzRun` is an actual run of the engine of `Common/Round.lean` with the system of the model
(the opaque *Look*): every round is fully synchronous (an SSYNC schedule), every frame is the
common compass frame (`compass`), the moves are rigid, the robots `0` and `1` follow the
program, and the robot `2` -- the one Byzantine robot -- jumps in every round to the midpoint
of the new positions of the other two.  So the robots `0` and `1` never see each other
(`Readiness.pair_never_sees_of_midpoint`), and the goal fails for the fault witness `{2}`
(`byzRun_not_goal`).  The uniform program, run by three robots, is such a program, so the
impossibility transfers (`Assemble.Plane.assembleT_questionOnT_of_fixed`).

**Non-vacuity** (the rule for lower bounds and `QuestionOnT` rows):
* the class is inhabited: some uniform program covers an instance of team three
  (`byzantine_three_inhabitedT`);
* the goal of the model is met: the uniformization of the idle program of **two** robots
  meets the goal on an admitted instance of team two, against every run the model admits,
  the Byzantine robot included (`byzantine_two_metT`).  The witness is degenerate as an
  algorithm (two robots always see each other), and it is used only to show that the goal of
  the model is reachable, not as a result of the family.

**What the fixed-team lemmas below are.**  `idle_two_solves_faultFree`,
`not_questionOn_one_colour`, `not_colourComplexity_two`, `not_needs_colours_two` and
`claim_finite_team_two` speak of the fixed-team assembler `Assemble.Plane.assemble`.  Before
6 Nov 2026 they refuted the generated one-colour lower bounds and colour-optimality rows, and
gave DEGENERATE (TEAM 2) witnesses of the finite-time result rows, **from the shape** of the
fixed-team model (the algorithm knew its team).  Over the uniform models these refutations do
not apply (one program must solve every team, the collinear starts of three robots included),
and the per-row theorems are removed; the lemmas are kept as building blocks.

**Legacy engine (16 Nov 2026, task 90).**  These lemmas are now stated over the composed model
of the parts of the axes, `compose axes goal (partsOf axes goal)`, and the Byzantine rows over
`compose axes_byzantine goal_byzantine parts_byzantine`; the file no longer imports the legacy
assembler.  Each generic lemma is proved equivalent to its legacy statement over
`Assemble.Plane.assemble` in `Assemble/Plane/RestateCheck.lean` (`Proofs.*_restate`); the
fixed-variant ones are the legacy ones by `rfl`.

[Aljohani2018Faults]: https://doi.org/10.15803/ijnc.8.1_32
[DiLuna2017Mutual]: https://doi.org/10.1016/j.ic.2016.09.005
-/

namespace MobilityMatters.Survey.MutualVisibility.Proofs

open MobilityMatters MobilityMatters.Formalization MobilityMatters.Assemble.Plane
  MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Assemble.Plane.Compose (compose composeT Parts compose_instances_exist
  composeT_admits composeT_met_exact_of_old composeT_questionOnT_of_fixed)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf bodyOf memoryOf memoryOf_access
  goalOf_mutualVisibility faultsOf_none)

noncomputable section

/-! ## Robots that stand still -/

/-- **Two robots that stand still at distinct points meet every reading of the goal**, on
every set of robots: no third robot can hide one from the other. -/
theorem mvFrom_two_still (r : VisibilityReading) (S : Finset (Fin 2)) (pos : ℕ → Config 2)
    (s : Config 2) (hs : Function.Injective s) (hfat : r = .fat → FatConfig s)
    (hpos : ∀ t, ∀ i ∈ S, pos t i = s i) : mutualVisibilityFrom r S pos 0 := by
  have hnc : ∀ t, NoCollisionOn S (pos t) := by
    intro t i hi j hj hij
    rw [hpos t i hi, hpos t j hj]
    exact fun h => hij (hs h)
  have hsee : ∀ t, SeeEachOtherOn S (pos t) := by
    intro t i _ j _ hij l hli hlj
    exfalso
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
  cases r with
  | goal => exact ⟨hnc, 0, le_rfl, hsee 0⟩
  | terminating =>
      refine ⟨hnc, fun i hi t _ => ?_, fun t _ => hsee t⟩
      rw [hpos t i hi, hpos 0 i hi]
  | permanent => exact ⟨hnc, fun t _ => hsee t⟩
  | fat =>
      refine ⟨fun t i hi j hj hij => ?_, 0, le_rfl, fun i _ j _ hij l hli hlj => ?_⟩
      · rw [hpos t i hi, hpos t j hj]
        exact hfat rfl i j hij
      · exfalso
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all

/-- **The idle program keeps every robot that follows it where it started.** -/
theorem idle_pos_const (axes : PlaneAxes) {k : ℕ} (e : PlaneRun axes (idlePlaneAlgo axes k))
    (i : Fin k) (hfol : ∀ t, e.FollowsStep t i) (t : ℕ) :
    (e.conf t i).1.1 = (e.conf 0 i).1.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [hfol t]
      exact (Survey.PatternFormation.Scope.idle_step_pos axes (e.sched t) (e.adv t)
        (e.conf t) i).trans ih

/-- The idle program of `k` robots, as an algorithm of the composed model of the parts of the
axes (restated 16 Nov 2026, task 90: the legacy `assemble axes goal` became
`compose axes goal (partsOf axes goal)`; `Assemble/Plane/RestateCheck.lean`). -/
def idleAlgo (axes : PlaneAxes) (goal : PlaneGoal) (k : ℕ) (hk : TeamOk goal.team k) :
    (compose axes goal (partsOf axes goal)).Algo :=
  ⟨k, PlaneProgram.ofAlgo (idlePlaneAlgo axes k),
    let h := (partsOf axes goal).idle_algoAdmissible (memoryOf_access _) hk
    Parts.admissible_ofAlgo _ _ h.1 h.2.1 h.2.2⟩

/-- The team condition `TeamOk Team.any 2` holds: two robots meet the bound `2 ≤ 2`.  It is the proof of
admissibility passed to `idleAlgo` (as `hteam ▸ teamOk_two`) to build the idle program of two
robots in the lemmas below. -/
theorem teamOk_two : TeamOk Team.any 2 := show 2 ≤ 2 from le_rfl

/-- The colours of the idle program of two robots, read by the memory of the axes. -/
theorem idle_colours_eq (axes : PlaneAxes) (goal : PlaneGoal) (hteam : goal.team = .any) :
    (compose axes goal (partsOf axes goal)).colours (idleAlgo axes goal 2 (hteam ▸ teamOk_two)) =
      if axes.memory = .oblivious then 0 else 1 := by
  show (memoryOf axes.memory).colours (idlePlaneAlgo axes 2).c = _
  cases axes.memory <;> rfl

/-! ## The fault-free models: the idle program of two robots -/

/-- **In every fault-free model of the family, the idle program of two robots meets the goal
in every admitted instance of its team** (a fact of the fixed-team assembler): two robots
at distinct points always see each other. -/
theorem idle_two_solves_faultFree (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .mutualVisibility)
    (hteam : goal.team = .any)
    (hfat : goal.visibilityReading = .fat → axes.body = .fat)
    (w : (compose axes goal (partsOf axes goal)).World) (hw : w.1.1 = 2) :
    (compose axes goal (partsOf axes goal)).Solves (idleAlgo axes goal 2 (hteam ▸ teamOk_two))
      w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  simp only at hw
  subst hw
  have hg : (partsOf axes goal).goal = Assumptions.Family.MutualVisibility.Goal.meaning goal :=
    goalOf_mutualVisibility hfam
  have hf : (partsOf axes goal).faults = Assumptions.Model.Faults.None.meaning :=
    faultsOf_none hfl
  have hinj : Function.Injective inst.start := by
    have h3 : (partsOf axes goal).goal.start axes (partsOf axes goal).visibility ⟨2, inst⟩ :=
      hwf.2.2
    rw [hg] at h3
    exact h3
  have hfc : goal.visibilityReading = .fat → FatConfig inst.start := fun hr => by
    have h2 : (bodyOf axes.body).holds inst.start := hwf.2.1
    rw [hfat hr] at h2
    exact h2
  refine ⟨rfl, ?_⟩
  by_cases hev : ((partsOf axes goal).readings axes goal).events
  · -- event runs (11 Nov 2026): the idle program never moves
    rw [if_pos hev]
    intro h r d hadmE
    obtain ⟨hr0, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadmE
    have hpos : ∀ t, ∀ i ∈ (Finset.univ : Finset (Fin 2)), r.posAt t i = inst.start i := by
      intro t i _
      have h1 : r.posAt t i = r.posAt 0 i := Compose.idle_event_pos axes (k := 2) r t i
      rw [h1]
      show ((r.c₀ i).1.1 : P) = _
      rw [hr0]
      rfl
    have hmv := mvFrom_two_still goal.visibilityReading Finset.univ r.posAt inst.start hinj
      hfc hpos
    show (partsOf axes goal).goal.holdsEv (partsOf axes goal).faults r.posAt d.crashed d.crashAt
      inst.pattern
    rw [hg, hf]
    exact mutualVisibilityFrom_univ hmv
  rw [if_neg hev]
  intro h e he0 _ _ hfe
  have hnf : NoFaults e := ((partsOf axes goal).none_holdsRun e hf).1 hfe
  have hpos : ∀ t, ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      (fun t i => (e.conf t i).1.1 : ℕ → Config 2) t i = inst.start i := by
    intro t i _
    show (e.conf t i).1.1 = inst.start i
    rw [idle_pos_const axes e i (fun t => hnf t i) t, he0]
    rfl
  have hmv := mvFrom_two_still goal.visibilityReading Finset.univ
    (fun t i => (e.conf t i).1.1) inst.start hinj hfc hpos
  show (partsOf axes goal).goal.holdsRun (partsOf axes goal).faults e inst.pattern
  rw [hg, hf]
  exact mutualVisibilityFrom_univ hmv

/-- **The fixed-team assembler has a degenerate claim**: in every fault-free fixed-team model
of the family with lights, the idle program of two robots, with one colour, meets the goal in
every instance it admits, in finite time.  **DEGENERATE (TEAM 2)**; it does not prove the
uniform generated rows (6 Nov 2026). -/
theorem claim_team_two (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .mutualVisibility)
    (hteam : goal.team = .any)
    (hfat : goal.visibilityReading = .fat → axes.body = .fat) :
    ∃ alg : (compose axes goal (partsOf axes goal)).Algo,
      (compose axes goal (partsOf axes goal)).agents alg = 2 ∧
      (compose axes goal (partsOf axes goal)).colours alg ≤ 1 ∧
      ∀ w, (compose axes goal (partsOf axes goal)).admits alg w →
        (compose axes goal (partsOf axes goal)).Solves alg w := by
  refine ⟨idleAlgo axes goal 2 (hteam ▸ teamOk_two), rfl, ?_, fun w hw =>
    idle_two_solves_faultFree axes goal hfl hfam hteam hfat w hw.symm⟩
  rw [idle_colours_eq axes goal hteam]
  split_ifs <;> omega

/-- The idle program of two robots has one colour in a model with lights. -/
theorem idle_colours (axes : PlaneAxes) (goal : PlaneGoal) (hteam : goal.team = .any)
    (hm : axes.memory ≠ .oblivious) :
    (compose axes goal (partsOf axes goal)).colours
      (idleAlgo axes goal 2 (hteam ▸ teamOk_two)) = 1 := by
  rw [idle_colours_eq axes goal hteam, if_neg hm]

/-- The instance of two robots on a line, admitted by every model of the
family (`Compose.compose_instances_exist`). -/
theorem exists_world_two (axes : PlaneAxes) (goal : PlaneGoal) (hteam : goal.team = .any) :
    ∃ w : (compose axes goal (partsOf axes goal)).World, w.1.1 = 2 := by
  obtain ⟨w, hw, -⟩ := compose_instances_exist axes goal 2 (hteam ▸ teamOk_two)
  exact ⟨w, hw⟩

/-- **A one-colour lower bound is false in the fixed-team assembler**: the algorithm knows its
team, so `n` is known, and two robots with one colour need not move.  A fact of the former
shape, **not a result**, and not about the uniform generated rows (6 Nov 2026): the survey's
bound is for `n` unknown ([DiLuna2017Mutual] §7). -/
theorem not_questionOn_one_colour (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .mutualVisibility)
    (hteam : goal.team = .any) (hm : axes.memory ≠ .oblivious)
    (hfat : goal.visibilityReading = .fat → axes.body = .fat) :
    ¬ QuestionOn (compose axes goal (partsOf axes goal)) (fun _ => True) Bound.finite
      (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite := by
  intro h
  obtain ⟨w, hw⟩ := exists_world_two axes goal hteam
  exact h ⟨idleAlgo axes goal 2 (hteam ▸ teamOk_two), trivial,
    fun _ => (idle_colours axes goal hteam hm).le, trivial, trivial,
    ⟨w, hw.symm, trivial⟩,
    fun w' hw' _ => idle_two_solves_faultFree axes goal hfl hfam hteam hfat w' hw'.symm⟩

/-- **A colour complexity `2` is false in the fixed-team assembler**: the idle program of two
robots with one colour meets the goal in every instance it admits.  A fact of the former
shape, **not a result**. -/
theorem not_colourComplexity_two (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .mutualVisibility)
    (hteam : goal.team = .any) (hm : axes.memory ≠ .oblivious)
    (hfat : goal.visibilityReading = .fat → axes.body = .fat) :
    ¬ ColourComplexityIs (compose axes goal (partsOf axes goal)) 2 := by
  rintro ⟨-, hlow⟩
  have := hlow (idleAlgo axes goal 2 (hteam ▸ teamOk_two))
    (fun w hw => idle_two_solves_faultFree axes goal hfl hfam hteam hfat w hw.symm)
  rw [idle_colours axes goal hteam hm] at this
  omega

/-- **A per-instance colour bound `2` is false in the fixed-team assembler** (`Needs`, the
shape of rows 11 and 45 before 6 Nov 2026): the idle program of two robots with one colour
meets the goal in an admitted instance.  Not a result. -/
theorem not_needs_colours_two (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .mutualVisibility)
    (hteam : goal.team = .any) (hm : axes.memory ≠ .oblivious)
    (hfat : goal.visibilityReading = .fat → axes.body = .fat) :
    ¬ Needs (compose axes goal (partsOf axes goal))
      (fun alg _ => (compose axes goal (partsOf axes goal)).colours alg) 2 := by
  intro h
  obtain ⟨w, hw⟩ := exists_world_two axes goal hteam
  exact h (idleAlgo axes goal 2 (hteam ▸ teamOk_two)) w hw.symm
    (by
      show (compose axes goal (partsOf axes goal)).colours
        (idleAlgo axes goal 2 (hteam ▸ teamOk_two)) < 2
      rw [idle_colours axes goal hteam hm]; omega)
    (idle_two_solves_faultFree axes goal hfl hfam hteam hfat w hw)

/-- **The degenerate team-2 claim with at most `c ≥ 1` colours and finite time**, in the
fixed-team assembler: **DEGENERATE (TEAM 2)**, not booked. -/
theorem claim_finite_team_two (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .mutualVisibility)
    (hteam : goal.team = .any) (hm : axes.memory ≠ .oblivious)
    (hfat : goal.visibilityReading = .fat → axes.body = .fat) (c : ℕ) (hc : 1 ≤ c) :
    Claim (compose axes goal (partsOf axes goal)) Bound.finite (Bound.atMost (fun _ => c))
      Bound.finite Bound.finite :=
  ⟨idleAlgo axes goal 2 (hteam ▸ teamOk_two), trivial,
    fun _ => (idle_colours axes goal hteam hm).le.trans hc, trivial, trivial,
    (let ⟨w, hw⟩ := exists_world_two axes goal hteam; ⟨w, hw.symm⟩),
    fun w hw => idle_two_solves_faultFree axes goal hfl hfam hteam hfat w hw.symm⟩

/-! ## The Byzantine impossibility ([Aljohani2018Faults], rows 48–50) -/

/-- The robots `0` and `1` start at `(0,0)` and `(2,0)`. -/
def byzP : P := !₂[0, 0]
def byzQ : P := !₂[2, 0]

/-- The points `byzP = (0,0)` and `byzQ = (2,0)` are distinct (their first coordinates differ).  Used
in `byzStart_injective` to show that the start of `byzInstance` has pairwise distinct positions. -/
theorem byzP_ne_byzQ : byzP ≠ byzQ := by
  intro h
  have := congrArg (fun x : P => x 0) h
  simp [byzP, byzQ] at this

/-- The start of the instance: the robot `2` -- the Byzantine one -- at the midpoint of the
other two. -/
def byzStart : Config 3 := ![byzP, byzQ, _root_.midpoint ℝ byzP byzQ]

/-- The start `byzStart` of the Byzantine instance is injective: the three robots begin at pairwise
distinct points (`byzP`, `byzQ` and their midpoint).  It is the distinct-starts part of
`byzInstance_wellFormed`. -/
theorem byzStart_injective : Function.Injective byzStart := by
  intro i j hij
  have h1 : byzP ≠ _root_.midpoint ℝ byzP byzQ :=
    fun h => byzP_ne_byzQ ((left_eq_midpoint_iff ℝ).mp h)
  have h2 : byzQ ≠ _root_.midpoint ℝ byzP byzQ :=
    fun h => byzP_ne_byzQ ((right_eq_midpoint_iff ℝ).mp h)
  fin_cases i <;> fin_cases j <;> simp_all [byzStart, byzP_ne_byzQ, byzP_ne_byzQ.symm]

/-- The **instance** of team 3 with the Byzantine robot at the midpoint. -/
def byzInstance : PlaneInstance 3 := ⟨byzStart, 0⟩

/-- The instance `byzInstance` is well formed for the Byzantine model: three robots satisfy the team
condition `2 ≤ 3`, the body condition holds trivially, and the start is injective
(`byzStart_injective`).  It makes `byzInstance` a world of the model (`byzWorld`). -/
theorem byzInstance_wellFormed :
    parts_byzantine.WellFormed axes_byzantine goal_byzantine ⟨3, byzInstance⟩ :=
  ⟨show 2 ≤ 3 by omega, trivial, byzStart_injective⟩

/-- The instance, as a world of the model. -/
def byzWorld : (Compose.compose axes_byzantine goal_byzantine parts_byzantine).World := ⟨⟨3,
    byzInstance⟩, byzInstance_wellFormed⟩

/-- The midpoint of two points of the plane (a name, so that the engine's position type
unfolds to `P` before the midpoint is taken). -/
def pmid (a b : P) : P := _root_.midpoint ℝ a b

section Run

variable (alg : PlaneAlgo axes_byzantine 3)

/-- The configurations of the run: the robots `0` and `1` follow the program in every round
(all the robots are activated, with the compass frame and rigid moves), and the robot `2`
jumps to the midpoint of their new positions. -/
def byzConf (c0 : Configuration (PlaneAlgo.system axes_byzantine alg)
    (planeState axes_byzantine.memory)) :
    ℕ → Configuration (PlaneAlgo.system axes_byzantine alg) (planeState axes_byzantine.memory)
  | 0 => c0
  | t + 1 =>
      let s := step (PlaneAlgo.system axes_byzantine alg) (PlaneAlgo.algorithm axes_byzantine alg)
        Set.univ (Compose.compassAdv 3) (byzConf c0 t)
      fun i => if i = 2 then
          ((pmid (s 0).1.1 (s 1).1.1, (s 2).1.2), (s 2).2)
        else s i

/-- The **run**: the relaxed execution of the engine with the configurations `byzConf`. -/
def byzRun (c0 : Configuration (PlaneAlgo.system axes_byzantine alg)
    (planeState axes_byzantine.memory)) : PlaneRun axes_byzantine alg where
  conf := byzConf alg c0
  sched := fun _ => Set.univ
  adv := fun _ => Compose.compassAdv 3

variable (c0 : Configuration (PlaneAlgo.system axes_byzantine alg)
  (planeState axes_byzantine.memory))

/-- The positions of the run. -/
def byzPos : ℕ → Config 3 := fun t i => ((byzRun alg c0).conf t i).1.1

/-- The round of the engine from the configuration of round `t`. -/
def byzStep (t : ℕ) :
    Configuration (PlaneAlgo.system axes_byzantine alg) (planeState axes_byzantine.memory) :=
  step (PlaneAlgo.system axes_byzantine alg) (PlaneAlgo.algorithm axes_byzantine alg)
    Set.univ (Compose.compassAdv 3) (byzConf alg c0 t)

/-- One-round unfolding of `byzConf`: at round `t + 1` the robot `2` is at the midpoint
(`pmid`) of the positions of the robots `0` and `1` after the engine round `byzStep alg c0 t`
(keeping its own colour and state from that round), and every other robot is as in that round.
Proved by `rfl`; used by `byzRun_follows` and `byzPos_midpoint`. -/
theorem byzConf_succ (t : ℕ) (i : Fin 3) :
    byzConf alg c0 (t + 1) i = if i = 2 then
      ((pmid (byzStep alg c0 t 0).1.1 (byzStep alg c0 t 1).1.1, (byzStep alg c0 t 2).1.2),
        (byzStep alg c0 t 2).2)
      else byzStep alg c0 t i := by
  rfl

/-- **The robots `0` and `1` follow the program** in every round. -/
theorem byzRun_follows (t : ℕ) (i : Fin 3) (hi : i ≠ 2) :
    (byzRun alg c0).FollowsStep t i := by
  show byzConf alg c0 (t + 1) i = byzStep alg c0 t i
  exact (byzConf_succ alg c0 t i).trans (ite_eq_right hi)

/-- **One Byzantine robot**: the fault set `{2}` has one robot, and every other robot
follows the program. -/
theorem byzRun_byzantine : Byzantine 1 (byzRun alg c0) :=
  ⟨{2}, ⟨Set.finite_singleton _, by simp⟩, fun t i hi => byzRun_follows alg c0 t i hi⟩

/-- **The robot `2` stands at the midpoint of the robots `0` and `1`** in every round. -/
theorem byzPos_midpoint (hc0 : ∀ i, (c0 i).1.1 = byzStart i) (t : ℕ) :
    byzPos alg c0 t 2 = _root_.midpoint ℝ (byzPos alg c0 t 0) (byzPos alg c0 t 1) := by
  cases t with
  | zero =>
      show (c0 2).1.1 = pmid (c0 0).1.1 (c0 1).1.1
      rw [hc0, hc0, hc0]
      rfl
  | succ t =>
      show (byzConf alg c0 (t + 1) 2).1.1 =
        pmid (byzConf alg c0 (t + 1) 0).1.1 (byzConf alg c0 (t + 1) 1).1.1
      have e2 := (byzConf_succ alg c0 t 2).trans (ite_eq_left rfl)
      have e0 := (byzConf_succ alg c0 t 0).trans (ite_eq_right (by decide))
      have e1 := (byzConf_succ alg c0 t 1).trans (ite_eq_right (by decide))
      rw [e2, e0, e1]

/-- **The run is admitted**: it starts at the instance, its schedule is SSYNC (every robot
in every round), its frames are the common compass frame, and it has one Byzantine robot. -/
theorem byzRun_admitted :
    (parts_byzantine.readings axes_byzantine goal_byzantine).sched _ _ (byzRun alg c0) ∧
      (parts_byzantine.readings axes_byzantine goal_byzantine).frames _ _ (byzRun alg c0) ∧
      (parts_byzantine.readings axes_byzantine goal_byzantine).faults _ _ (byzRun alg c0) := by
  refine ⟨?_, parts_byzantine.frames_of_one
    (fun _ _ => Compose.framesOf_compassFrame_mem axes_byzantine.frames) (fun _ _ => rfl),
    byzRun_byzantine alg c0⟩
  show IsSSync (fun _ => (Set.univ : Set (Fin 3)))
  exact IsFSync.isSSync (fun _ => rfl)

end Run

/-- **The goal fails on the run** from the instance `byzWorld`: for the fault witness `{2}`
(which the goal must accept) the robots `0` and `1` never see each other. -/
theorem byzRun_not_goal (alg : PlaneAlgo axes_byzantine 3) :
    ¬ (parts_byzantine.readings axes_byzantine goal_byzantine).goalRun _ _
      (byzRun alg (PlaneInstance.initialConf axes_byzantine alg rfl byzInstance)) 0 := by
  intro h
  set c0 := PlaneInstance.initialConf axes_byzantine alg rfl byzInstance
  have hmid := byzPos_midpoint alg c0 (fun i => rfl)
  have h' : ∀ F : Set (Fin 3), AtMostFaulty 1 F →
      (∀ t i, i ∉ F → (byzRun alg c0).FollowsStep t i) →
      ∃ T, mutualVisibilityFrom .terminating (correctRobots F) (byzPos alg c0) T := h
  obtain ⟨T, -, -, hsee⟩ := h' {2} ⟨Set.finite_singleton _, by simp⟩
    (fun t i hi => byzRun_follows alg c0 t i hi)
  have h0 : (0 : Fin 3) ∈ correctRobots ({2} : Set (Fin 3)) := by
    simp [correctRobots]
  have h1 : (1 : Fin 3) ∈ correctRobots ({2} : Set (Fin 3)) := by
    simp [correctRobots]
  exact Readiness.pair_never_sees_of_midpoint (byzPos alg c0) hmid T
    (hsee T le_rfl 0 h0 1 h1 (by decide))

/-- **No program of three robots meets the goal in the instance `byzWorld`.** -/
theorem byzantine_not_solves (alg : (Compose.compose axes_byzantine goal_byzantine
    parts_byzantine).Algo)
    (hk : alg.1 = 3) : ¬ (Compose.compose axes_byzantine goal_byzantine parts_byzantine).Solves
        alg byzWorld := by
  obtain ⟨k, prog, hadm⟩ := alg
  simp only at hk
  subst hk
  rintro ⟨-, hs⟩
  have hadm' := byzRun_admitted (prog.at 0)
    (PlaneInstance.initialConf axes_byzantine (prog.at 0) rfl byzInstance)
  exact byzRun_not_goal (prog.at 0)
    (hs rfl _ rfl hadm'.1 hadm'.2.1 hadm'.2.2)

/-- **The impossibility on the class of three robots, fixed-team form**
([Aljohani2018Faults]): no program of the fixed-team assembler that admits an instance of
team 3 meets the goal in every such instance. -/
theorem byzantine_question_fixed :
    QuestionOn (Compose.compose axes_byzantine goal_byzantine parts_byzantine)
      (fun w => (Compose.compose axes_byzantine goal_byzantine parts_byzantine).team w =
          3) Bound.finite
      Bound.finite Bound.finite Bound.finite := by
  apply QuestionOn.of_forall
  rintro alg ⟨w, hw, hp⟩
  have hk : alg.1 = 3 := hw.trans hp
  exact ⟨byzWorld, hk.trans rfl, rfl, byzantine_not_solves alg hk⟩

/-- **The impossibility for uniform programs on the exact team three**: the generated
statement of rows 48–50.  A uniform program run by three robots is a program of three robots
of the fixed-team assembler, which fails on `byzWorld`. -/
theorem byzantine_questionT :
    QuestionOnT model_byzantine (fun _ => True) (Bound.exact 3)
      Bound.finite Bound.finite Bound.finite := by
  apply composeT_questionOnT_of_fixed parts_byzantine rfl (fun _ => True) 3
  intro alg hk _
  exact ⟨byzWorld, hk, trivial, byzantine_not_solves alg hk⟩

/-- **Row 48 — PROVED.** -/
theorem proof_lb_Aljohani2018Faults_byzantine_0 :
    Claims.mutual_visibility.obligation_lb_Aljohani2018Faults_byzantine_0 model_byzantine
      model_byzantine_assumptions :=
  byzantine_questionT

/-- **Row 49 — PROVED** (the same statement as row 48). -/
theorem proof_optimal_colours_byzantine :
    Claims.mutual_visibility.obligation_optimal_colours_byzantine model_byzantine
      model_byzantine_assumptions :=
  byzantine_questionT

/-- **Row 50 — PROVED** (the same statement as row 48). -/
theorem proof_optimal_time_byzantine :
    Claims.mutual_visibility.obligation_optimal_time_byzantine model_byzantine
      model_byzantine_assumptions :=
  byzantine_questionT

/-! ### Non-vacuity of the Byzantine rows -/

/-- **The class is inhabited**: every program of three robots admits the instance
`byzWorld`, and the model has programs of three robots (the idle one). -/
theorem byzantine_inhabited :
    QuestionOn.Inhabited (Compose.compose axes_byzantine goal_byzantine parts_byzantine)
      (fun w => (Compose.compose axes_byzantine goal_byzantine parts_byzantine).team w = 3) :=
  ⟨idleAlgo axes_byzantine goal_byzantine 3 (show 2 ≤ 3 by omega), byzWorld, rfl, rfl⟩

/-- **The model has a solver**: the idle program of two robots meets the goal in every
admitted instance of team 2, against every admitted run -- with one Byzantine robot or none.
For every fault witness the correct robots never move, so they never collide, they stand
still, and two robots always see each other. -/
theorem byzantine_idle_two_solves (w : (Compose.compose axes_byzantine goal_byzantine
    parts_byzantine).World)
    (hw : w.1.1 = 2) :
    (Compose.compose axes_byzantine goal_byzantine parts_byzantine).Solves
      (idleAlgo axes_byzantine goal_byzantine 2 teamOk_two) w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  simp only at hw
  subst hw
  refine ⟨rfl, fun h e he0 _ _ _ => ?_⟩
  have hinj : Function.Injective inst.start := hwf.2.2
  show ∀ F : Set (Fin 2), AtMostFaulty 1 F → (∀ t i, i ∉ F → e.FollowsStep t i) →
    ∃ T, mutualVisibilityFrom .terminating (correctRobots F) (fun t i => (e.conf t i).1.1) T
  intro F _ hfol
  refine ⟨0, mvFrom_two_still .terminating _ _ inst.start hinj (fun h => nomatch h) ?_⟩
  intro t i hi
  have hiF : i ∉ F := by simpa [correctRobots] using hi
  show (e.conf t i).1.1 = inst.start i
  rw [idle_pos_const axes_byzantine e i (fun t => hfol t i hiF) t, he0]
  rfl

/-- **The goal of the fixed-team model is met in an admitted instance** (on the class of
two robots). -/
theorem byzantine_met_team_two :
    QuestionOn.Met (Compose.compose axes_byzantine goal_byzantine parts_byzantine)
      (fun w => (Compose.compose axes_byzantine goal_byzantine parts_byzantine).team w = 2) := by
  obtain ⟨w, hw⟩ := exists_world_two axes_byzantine goal_byzantine rfl
  exact ⟨idleAlgo axes_byzantine goal_byzantine 2 teamOk_two, w, hw.symm, hw,
    byzantine_idle_two_solves w hw⟩

/-- **The class of rows 48–50 is inhabited** in the generated (uniform) model: a uniform
program covers the instance `byzWorld` of team three. -/
theorem byzantine_three_inhabitedT :
    QuestionOnT.Inhabited model_byzantine (fun _ => True) (Bound.exact 3) := by
  obtain ⟨alg, w, hw, h3⟩ := byzantine_inhabited
  let u : model_byzantine.Algo := parts_byzantine.uniformOf rfl alg
  exact ⟨u, 0, w, ⟨composeT_admits parts_byzantine rfl u w, h3⟩, trivial⟩

/-- **The goal of the generated (uniform) model is met** on a covered instance of team two:
the uniformization of the idle program of two robots. -/
theorem byzantine_two_metT :
    QuestionOnT.Met model_byzantine (fun _ => True) (Bound.exact 2) := by
  obtain ⟨alg, w, hw, h2, hs⟩ := byzantine_met_team_two
  have ha : alg.1 = 2 := hw.trans h2
  obtain ⟨u, C, w', hc, _, hs'⟩ := composeT_met_exact_of_old parts_byzantine rfl alg w hw hs
  exact ⟨u, C, w', ⟨hc.1, hc.2.trans ha⟩, trivial, hs'⟩

/-- **Row 48 with its non-vacuity witnesses**: the impossibility on the exact team three, the
class inhabited, and the goal of the model met on team two. -/
theorem byzantine_row_with_witnesses :
    Claims.mutual_visibility.obligation_lb_Aljohani2018Faults_byzantine_0 model_byzantine
      model_byzantine_assumptions ∧
    QuestionOnT.Inhabited model_byzantine (fun _ => True) (Bound.exact 3) ∧
    QuestionOnT.Met model_byzantine (fun _ => True) (Bound.exact 2) :=
  ⟨proof_lb_Aljohani2018Faults_byzantine_0, byzantine_three_inhabitedT, byzantine_two_metT⟩

end

end MobilityMatters.Survey.MutualVisibility.Proofs
