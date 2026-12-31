module

public import MobilityMatters.Survey.UniformCircleFormation.ExecutionFacts
public import MobilityMatters.Survey.UniformCircleFormation.Geometry
public import MobilityMatters.Survey.PatternFormation.Scope
public import MobilityMatters.Survey.UniformCircleFormation.Models.Async
public import MobilityMatters.Assemble.Plane.Compose

@[expose] public section

/-!
# Uniform circle formation: what is proved over the generated models

The family `uniform-circle-formation` has generated models since 5 Nov 2026
(`Survey/UniformCircleFormation/Models.lean`: the plane assembler with the family
`PlaneFamily.uniformCircle`, the goal of `Survey/UniformCircleFormation/Goal.lean`, and
**distinct** starts, [Flocchini2017Uniform] §2).  The tracker is
`verify/survey/uniform-circle-formation.md`.

What this file proves:

1. **The survey's impossibility, with the paper's adversary** (`colocated_unsolvable`,
   `async_colocated_unsolvable`).  "If two robots are initially coincident, the scheduler
   can force them to remain coincident for the entire execution (by giving them the same
   coordinate system and activating them synchronously)" ([Flocchini2017Uniform] §2).  For
   every program of every team `k ≥ 2` of the ASYNC variant -- in fact of every transparent,
   fault-free ASYNC plane model of the family -- the start with all the robots on one point
   has an **admitted** run (the FSYNC run with equal frames, the trace of a fair
   asynchronous execution, `Scope.homeExec_admitted`) in which no regular `k`-gon is ever
   formed.  The start is not an instance of the model, whose starts are distinct
   (`colocated_not_wellFormed`), so this is **not** a discharge of the generated row
   `obligation_lb_Flocchini2017Uniform_async_0`; it is the survey's claim itself, over the
   engine of the model.
2. **The degenerate witness of team 2** (`isRegularPolygon_two`, `idle_two_solves`,
   `idle_two_timeBound`): two robots on two distinct points already stand on the vertices
   of a regular 2-gon, so the idle program of two robots solves every admitted instance of
   its team, in time `0`.  The sources ignore this case as trivial ([Dieudonne2008Circle]
   §2: "We ignore the trivial cases `n ≤ 2`"), and since 5 Nov 2026 so do the generated
   models (team `n ≥ 3`, `generated_team_three_plus`): the witness is generic in the axes and
   the goal and is no longer an instance of the generated models, so the diagnostics that
   read it on the generated rows are withdrawn.

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

**Legacy engine (16 Nov 2026, task 90).**  This file no longer imports the legacy assembler
`Assemble/Plane.lean`: its generic statements are stated over the composed model of the parts of
the axes, `compose axes goal (partsOf axes goal)` (the legacy `assemble axes goal`), with the parts'
readings (`partsOf`, `bodyOf`, `framesOf`, …), and the fixed-variant ones over the generated
parts; each changed statement is proved equivalent to its legacy form in
`Assemble/Plane/RestateCheck.lean`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Proofs

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane MobilityMatters.Specs
open MobilityMatters.Survey.UniformCircleFormation
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.PatternFormation
open MobilityMatters.Assemble.Plane.Compose (compose Parts Admitted TimeBound leastBound
  idle_event_pos compose_admits_instance)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf memoryOf memoryOf_access
  goalOf_uniformCircle faultsOf_none)

/-! ## The impossibility from a co-located start ([Flocchini2017Uniform] §2) -/

/-- The **co-located instance** of `k` robots: all of them at the origin.  The family
reads no pattern; the instance carries the empty one. -/
noncomputable def colocatedInst (k : ℕ) : PlaneInstance k :=
  ⟨fun _ => !₂[0, 0], 0⟩

/-- **The co-located start is no instance** of a uniform-circle model: the robots of a
well-formed instance start on distinct points. -/
theorem colocated_not_wellFormed (axes : PlaneAxes) (goal : PlaneGoal)
    (hfam : goal.family = .uniformCircle) {k : ℕ} (hk : 2 ≤ k) :
    ¬ (partsOf axes goal).WellFormed axes goal ⟨k, colocatedInst k⟩ := by
  intro hwf
  have h : Function.Injective (colocatedInst k).start := by
    have h0 : (partsOf axes goal).goal.start axes (partsOf axes goal).visibility
        ⟨k, colocatedInst k⟩ := hwf.2.2
    rw [show (partsOf axes goal).goal = _ from goalOf_uniformCircle hfam] at h0
    exact h0
  have h01 := h (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) rfl
  exact absurd (congrArg Fin.val h01) (by simp)

/-- **[Flocchini2017Uniform] §2, the impossibility, in the engine of the model.**  In
every transparent, fault-free ASYNC plane model of the family, for every program of every
team `k ≥ 2`, the start with all the robots on one point has an **admitted** run -- it
starts at the instance's configuration, it is the trace of a fair asynchronous execution,
its frames are allowed and it has no fault -- in which the goal of the family fails.  The
adversary is the one of the paper: the same frame for every robot, and every robot
activated in every round. -/
theorem colocated_unsolvable (axes : PlaneAxes) (goal : PlaneGoal)
    (hfam : goal.family = .uniformCircle) (ho : axes.opacity = .transparent)
    (hsch : axes.scheduler = .async) (hfl : axes.faults = .none) {k : ℕ} (hk : 2 ≤ k)
    (prog : PlaneProgram axes k) :
    ∃ e : PlaneRun axes (prog.at (colocatedInst k).pattern),
      Admitted ((partsOf axes goal).readings axes goal) prog rfl (colocatedInst k) e ∧
        ¬ ((partsOf axes goal).readings axes goal).goalRun _ _ e (colocatedInst k).pattern := by
  let c0 := PlaneInstance.initialConf axes (prog.at (colocatedInst k).pattern) rfl
    (colocatedInst k)
  refine ⟨(Scope.homeExec axes _ c0).toRun, ⟨rfl, Scope.homeExec_admitted axes _
    (by omega) hsch hfl c0 goal⟩, ?_⟩
  have h0 : ∀ i j, c0 i = c0 j := fun _ _ => rfl
  show ¬ (partsOf axes goal).goal.holdsRun (partsOf axes goal).faults _ _
  rw [show (partsOf axes goal).goal = _ from goalOf_uniformCircle hfam,
    show (partsOf axes goal).faults = _ from faultsOf_none hfl]
  exact home_never_forms axes ho hk _ c0 h0

/-- Every uniform program, run by any team `k ≥ 3`, fails on an admitted run from the
co-located start. This start is outside the generated model's instance class. -/
theorem async_colocated_unsolvable (alg : model_async.Algo) (k : ℕ) (hk : 3 ≤ k) :
    ∃ e : PlaneRun axes_async ((alg.1.run k).at (colocatedInst k).pattern),
      Admitted (parts_async.readings axes_async goal_async) (alg.1.run k) rfl (colocatedInst k) e ∧
        ¬ (parts_async.readings axes_async goal_async).goalRun _ _ e (colocatedInst k).pattern :=
  colocated_unsolvable axes_async goal_async rfl rfl rfl rfl
    (by omega) (alg.1.run k)

/-- The same, in the shape of the survey: **no algorithm of the variant `async` meets the
goal in every admitted run from the co-located start of its team**. -/
theorem async_colocated_not_solved (alg : model_async.Algo) (k : ℕ) (hk : 3 ≤ k) :
    ¬ ∀ e : PlaneRun axes_async ((alg.1.run k).at (colocatedInst k).pattern),
      Admitted (parts_async.readings axes_async goal_async) (alg.1.run k) rfl (colocatedInst k) e →
        (parts_async.readings axes_async goal_async).goalRun _ _ e (colocatedInst k).pattern := by
  intro h
  obtain ⟨e, he, hne⟩ := async_colocated_unsolvable alg k hk
  exact hne (h e he)

/-! ## The degenerate witness of team 2 (a flag, not a result) -/

/-- The idle program of two robots, as an algorithm of the composed model of the parts of the
axes (restated 16 Nov 2026, task 90, from the legacy `assemble axes goal`). -/
noncomputable def idleTwo (axes : PlaneAxes) (goal : PlaneGoal) (hT : TeamOk goal.team 2) :
    (compose axes goal (partsOf axes goal)).Algo :=
  ⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo axes 2),
    (partsOf axes goal).admitsIdle axes goal (memoryOf_access _) 2 hT⟩

/-- The least bound is at most every bound (the legacy `planeTime_le`). -/
theorem leastBound_le {B : ℕ → Prop} {m : ℕ} (h : B m) : leastBound B ≤ m := by
  classical
  unfold leastBound
  rw [dif_pos ⟨m, h⟩]
  exact Nat.find_min' _ h

/-- The goal part of a uniform-circle goal record, and the no-fault part. -/
theorem parts_goal_faults {axes : PlaneAxes} {goal : PlaneGoal} (hfl : axes.faults = .none)
    (hfam : goal.family = .uniformCircle) :
    (partsOf axes goal).goal = Assumptions.Family.UniformCircleFormation.Goal.meaning goal ∧
      (partsOf axes goal).faults = Assumptions.Model.Faults.None.meaning :=
  ⟨goalOf_uniformCircle hfam, faultsOf_none hfl⟩

/-- In a fault-free run of the idle program of two robots from a well-formed instance of
the family, the task is **finished in every round**: the two robots never move, and two
distinct points are a regular 2-gon. -/
theorem idle_two_finished (axes : PlaneAxes) (goal : PlaneGoal)
    (hfam : goal.family = .uniformCircle) (inst : PlaneInstance 2)
    (hwf : (partsOf axes goal).WellFormed axes goal ⟨2, inst⟩)
    (e : PlaneRun axes (idlePlaneAlgo axes 2)) (hnf : NoFaults e)
    (he0 : e.conf 0 = PlaneInstance.initialConf axes (idlePlaneAlgo axes 2) rfl inst)
    (T : ℕ) : FinishedAt (fun t i => (e.conf t i).1.1 : ℕ → Config 2) T := by
  have hinj : Function.Injective inst.start := by
    have h : (partsOf axes goal).goal.start axes (partsOf axes goal).visibility ⟨2, inst⟩ :=
      hwf.2.2
    rw [show (partsOf axes goal).goal = _ from goalOf_uniformCircle hfam] at h
    exact h
  have hpos : ∀ t, (fun i => (e.conf t i).1.1 : Config 2) = inst.start := by
    intro t; funext i
    rw [Scope.idle_positions_const axes e hnf t i, he0]
    rfl
  refine ⟨?_, fun t _ => ?_⟩
  · show IsRegularPolygon (fun i => (e.conf T i).1.1)
    rw [hpos T]
    exact isRegularPolygon_of_two (fun h => absurd (hinj h) (by decide))
  · show (fun i => (e.conf t i).1.1) = (fun i => (e.conf T i).1.1)
    rw [hpos t, hpos T]

/-- Two robots that never leave two distinct points have finished the task at every time. -/
theorem finished_of_const (inst : PlaneInstance 2) (hinj : Function.Injective inst.start)
    (pos : ℕ → Config 2) (hpos : ∀ t, pos t = inst.start) (T : ℕ) : FinishedAt pos T := by
  refine ⟨?_, fun t _ => ?_⟩
  · rw [hpos T]
    exact isRegularPolygon_of_two (fun h => absurd (hinj h) (by decide))
  · rw [hpos t, hpos T]

/-- In an event run of the idle program of two robots from a well-formed instance, the robots
stay at the start (11 Nov 2026: the ASYNC runs are event runs). -/
theorem idle_two_event_pos (axes : PlaneAxes) (inst : PlaneInstance 2)
    (r : PlaneEventRun axes (idlePlaneAlgo axes 2))
    (hr0 : r.c₀ = PlaneInstance.initialConf axes (idlePlaneAlgo axes 2) rfl inst) (t : ℕ) :
    r.posAt t = inst.start := by
  funext i
  have h1 : r.posAt t i = r.posAt 0 i := idle_event_pos axes (k := 2) r t i
  rw [h1]
  show ((r.c₀ i).1.1 : P) = _
  rw [hr0]
  rfl

/-- **The idle program of two robots solves every admitted instance of its team**, in
every fault-free model of the family that admits two robots. -/
theorem idle_two_solves (axes : PlaneAxes) (goal : PlaneGoal) (hfl : axes.faults = .none)
    (hfam : goal.family = .uniformCircle) (hT : TeamOk goal.team 2)
    (w : (compose axes goal (partsOf axes goal)).World)
    (hw : (compose axes goal (partsOf axes goal)).admits (idleTwo axes goal hT) w) :
    (compose axes goal (partsOf axes goal)).Solves (idleTwo axes goal hT) w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  change 2 = k at hw
  subst hw
  obtain ⟨hg, hf⟩ := parts_goal_faults hfl hfam
  refine ⟨rfl, ?_⟩
  by_cases hev : ((partsOf axes goal).readings axes goal).events
  · rw [if_pos hev]
    intro h r d hadmE
    obtain ⟨hr0, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadmE
    have hinj : Function.Injective inst.start := by
      have h : (partsOf axes goal).goal.start axes (partsOf axes goal).visibility ⟨2, inst⟩ :=
        hwf.2.2
      rw [hg] at h
      exact h
    show (partsOf axes goal).goal.holdsEv (partsOf axes goal).faults r.posAt d.crashed d.crashAt
      inst.pattern
    rw [hg, hf]
    exact (goal_iff_finishedAt).2 ⟨0, finished_of_const inst hinj _
      (idle_two_event_pos axes inst r hr0) 0⟩
  rw [if_neg hev]
  intro h e he0 _ _ hfl'
  have hnf : NoFaults e := ((partsOf axes goal).none_holdsRun e hf).1 hfl'
  show (partsOf axes goal).goal.holdsRun (partsOf axes goal).faults e inst.pattern
  rw [hg, hf]
  exact (goal_iff_finishedAt).2 ⟨0, idle_two_finished axes goal hfam inst hwf e hnf he0 0⟩

/-- **The idle program of two robots is done within `0` epochs** on every admitted
instance of its team: its time is `0`, and it is a uniform bound. -/
theorem idle_two_timeBound (axes : PlaneAxes) (goal : PlaneGoal) (hfl : axes.faults = .none)
    (hfam : goal.family = .uniformCircle) (hT : TeamOk goal.team 2)
    (w : (compose axes goal (partsOf axes goal)).World)
    (hw : (compose axes goal (partsOf axes goal)).admits (idleTwo axes goal hT) w) :
    TimeBound ((partsOf axes goal).readings axes goal)
      (PlaneProgram.ofAlgo (idlePlaneAlgo axes 2)) w.1 0 := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  change 2 = k at hw
  subst hw
  obtain ⟨hg, hf⟩ := parts_goal_faults hfl hfam
  intro h e he T _
  have hnf : NoFaults e := ((partsOf axes goal).none_holdsRun e hf).1 he.2.2.2
  have hfin := idle_two_finished axes goal hfam inst hwf e hnf he.1 T
  show (partsOf axes goal).goal.holdsRunFrom (partsOf axes goal).faults e inst.pattern T
  rw [hg, hf]
  exact hfin

/-- The time bound `0` holds on **every** instance: on the instances of another team the
bound is vacuous. -/
theorem idle_two_timeBound_all (axes : PlaneAxes) (goal : PlaneGoal) (hfl : axes.faults = .none)
    (hfam : goal.family = .uniformCircle) (hT : TeamOk goal.team 2)
    (w : (compose axes goal (partsOf axes goal)).World) :
    TimeBound ((partsOf axes goal).readings axes goal)
      (PlaneProgram.ofAlgo (idlePlaneAlgo axes 2)) w.1 0 := by
  by_cases hw : (compose axes goal (partsOf axes goal)).admits (idleTwo axes goal hT) w
  · exact idle_two_timeBound axes goal hfl hfam hT w hw
  · intro h
    exact absurd h.symm hw

/-- The event form of `idle_two_timeBound` (the `async` scheduler, 11 Nov 2026). -/
theorem idle_two_eventTimeBound_all (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .uniformCircle)
    (w : (compose axes goal (partsOf axes goal)).World) :
    ((partsOf axes goal).readings axes goal).ev.timeBound 2
      (PlaneProgram.ofAlgo (idlePlaneAlgo axes 2)) w.1 0 := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  obtain ⟨hg, hf⟩ := parts_goal_faults hfl hfam
  intro h r d hd T _
  simp only at h
  subst h
  have hinj : Function.Injective inst.start := by
    have h : (partsOf axes goal).goal.start axes (partsOf axes goal).visibility ⟨2, inst⟩ :=
      hwf.2.2
    rw [hg] at h
    exact h
  show (partsOf axes goal).goal.holdsEvFrom (partsOf axes goal).faults r.posAt d.crashed
    d.crashAt inst.pattern T
  rw [hg, hf]
  exact finished_of_const inst hinj _ (idle_two_event_pos axes inst r (MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hd).1) T

/-- The time of the idle program of two robots is `0`, and it is bounded. -/
theorem idle_two_time (axes : PlaneAxes) (goal : PlaneGoal) (hfl : axes.faults = .none)
    (hfam : goal.family = .uniformCircle) (hT : TeamOk goal.team 2)
    (w : (compose axes goal (partsOf axes goal)).World)
    (hw : (compose axes goal (partsOf axes goal)).admits (idleTwo axes goal hT) w) :
    (compose axes goal (partsOf axes goal)).time (idleTwo axes goal hT) w = 0 ∧
      (compose axes goal (partsOf axes goal)).timeBounded (idleTwo axes goal hT) w :=
  by
    show (if ((partsOf axes goal).readings axes goal).events then _ else _) = 0 ∧
      (if ((partsOf axes goal).readings axes goal).events then _ else _)
    split_ifs
    · exact ⟨Nat.le_zero.1 (leastBound_le (idle_two_eventTimeBound_all axes goal hfl hfam w)),
        ⟨0, idle_two_eventTimeBound_all axes goal hfl hfam w⟩⟩
    · exact ⟨Nat.le_zero.1 (leastBound_le (idle_two_timeBound axes goal hfl hfam hT w hw)),
        ⟨0, idle_two_timeBound axes goal hfl hfam hT w hw⟩⟩

/-- **The degenerate claim**: in every fault-free model of the family, the idle program of
two robots meets the goal in every instance it admits, with at most one colour (none for
oblivious robots) and time `0`. -/
theorem degenerate_claim (axes : PlaneAxes) (goal : PlaneGoal) (hfl : axes.faults = .none)
    (hfam : goal.family = .uniformCircle) (hT : TeamOk goal.team 2)
    (c t : Bound (compose axes goal (partsOf axes goal)).World)
    (hc : Bound.holds c
      (fun _ => (compose axes goal (partsOf axes goal)).colours (idleTwo axes goal hT)))
    (ht : Bound.holds t (fun _ => 0)) :
    Claim (compose axes goal (partsOf axes goal)) Bound.finite c Bound.finite t := by
  refine ⟨idleTwo axes goal hT, trivial, hc, trivial, ?_, compose_admits_instance _ _ _,
    idle_two_solves axes goal hfl hfam hT⟩
  cases t with
  | finite => trivial
  | _ =>
    refine ⟨?_, fun w hw => (idle_two_time axes goal hfl hfam hT w hw).2⟩
    have hall : (fun w => (compose axes goal (partsOf axes goal)).time (idleTwo axes goal hT) w) =
        fun _ => 0 := by
      funext w
      show (if ((partsOf axes goal).readings axes goal).events then _ else _) = 0
      split_ifs
      · exact Nat.le_zero.1 (leastBound_le (idle_two_eventTimeBound_all axes goal hfl hfam w))
      · exact Nat.le_zero.1 (leastBound_le (idle_two_timeBound_all axes goal hfl hfam hT w))
    rw [hall]; exact ht

/-- The idle program carries no colour in an oblivious model. -/
theorem idleTwo_colours_oblivious (axes : PlaneAxes) (goal : PlaneGoal)
    (hm : axes.memory = .oblivious) (hT : TeamOk goal.team 2) :
    (compose axes goal (partsOf axes goal)).colours (idleTwo axes goal hT) = 0 := by
  show (memoryOf axes.memory).colours (idlePlaneAlgo axes 2).c = 0
  rw [hm]
  rfl

/-- The idle program carries one colour in a luminous model. -/
theorem idleTwo_colours_le_one (axes : PlaneAxes) (goal : PlaneGoal) (hT : TeamOk goal.team 2) :
    (compose axes goal (partsOf axes goal)).colours (idleTwo axes goal hT) ≤ 1 := by
  show (memoryOf axes.memory).colours (idlePlaneAlgo axes 2).c ≤ 1
  cases axes.memory
  · exact Nat.zero_le _
  all_goals exact Nat.le_refl _

theorem teamOk_any_two : TeamOk Team.any 2 := by
  simp [TeamOk, MobilityMatters.Problems.GatherAny]

/-- The colour optimality of an oblivious model, from the degenerate witness: every
algorithm of an oblivious model carries `0` colours. -/
theorem colourComplexity_zero_degenerate (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hm : axes.memory = .oblivious)
    (hfam : goal.family = .uniformCircle) (hT : TeamOk goal.team 2) :
    ColourComplexityIs (compose axes goal (partsOf axes goal)) 0 :=
  ⟨⟨idleTwo axes goal hT, (idleTwo_colours_oblivious axes goal hm hT).le,
    compose_admits_instance _ _ _, idle_two_solves axes goal hfl hfam hT⟩,
    fun _ _ => Nat.zero_le _⟩

/-- The colour bound `O(1)` holds of the idle program. -/
theorem idleTwo_colours_bigO (axes : PlaneAxes) (goal : PlaneGoal) (hT : TeamOk goal.team 2) :
    Bound.holds (Bound.bigO (fun _ => 1))
      (fun _ : (compose axes goal (partsOf axes goal)).World =>
        (compose axes goal (partsOf axes goal)).colours (idleTwo axes goal hT)) :=
  ⟨1, fun _ => by
    have := idleTwo_colours_le_one axes goal hT
    show (compose axes goal (partsOf axes goal)).colours (idleTwo axes goal hT) ≤ 1 * 1 + 1
    omega⟩

/-- The instances an algorithm of a model of the family admits have as many distinct
points as its team. -/
theorem size_of_admits (axes : PlaneAxes) (goal : PlaneGoal)
    (hfam : goal.family = .uniformCircle) (alg : (compose axes goal (partsOf axes goal)).Algo)
    (w : (compose axes goal (partsOf axes goal)).World)
    (hw : (compose axes goal (partsOf axes goal)).admits alg w) :
    (compose axes goal (partsOf axes goal)).size w = alg.1 := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  change alg.1 = k at hw
  subst hw
  have hinj : Function.Injective inst.start := by
    have h : (partsOf axes goal).goal.start axes (partsOf axes goal).visibility ⟨alg.1, inst⟩ :=
      hwf.2.2
    rw [show (partsOf axes goal).goal = _ from goalOf_uniformCircle hfam] at h
    exact h
  show (Finset.univ.image inst.start).card = alg.1
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-! ### The source exclusion: the generated models have no team of two

The generator gives the family the team `n ≥ 3` (`PLANE_TEAM_EXCLUSIONS` of
`scripts/generate_models.py`, 5 Nov 2026): every source treats `n ≥ 3`, and two distinct points
are already a regular 2-gon. The fixed-team witness above has no team-two instance in the
generated models -- every instance has three robots or more -- and the rows it made
true (the former `obligation_…_degenerate`) or false by the shape (the former
`not_obligation_…_shape`) are open again; those diagnostics are withdrawn. -/

/-- Every instance of a generated model of the family has at least three robots. -/
theorem generated_team_three_plus (w : model_async.World) : 3 ≤ model_async.team w :=
  w.2.1

/-- The team of two required by the degenerate witness is not admitted. -/
theorem generated_no_team_two : ¬ TeamOk goal_async.team 2 := by
  simp [goal_async, TeamOk, MobilityMatters.Problems.GatherThreePlus]

end MobilityMatters.Survey.UniformCircleFormation.Proofs
