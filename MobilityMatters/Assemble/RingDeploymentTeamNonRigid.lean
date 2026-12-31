module

public import MobilityMatters.Assemble.RingDeploymentTeam

@[expose] public section

/-!
# Ring deployment with non-rigid moves, beside `circleSystemRel` (task #726, audit #312 C6)

`Assemble/RingDeploymentTeam.lean` moves a robot **rigidly**: `circleSystemRel` has
`Adv := Unit`, and a robot told to move by `x` lands at its position plus `x`.  This file adds,
**without changing any existing declaration**, the non-rigid reading of the movement axis
(`movement := .nonRigid`, recorded by the variant `Survey/RingDeployment/Models/Oriented.lean`),
so that the generated `model_oriented` and the proof of task 119
(`Survey/RingDeployment/ExactProtocol.lean`) are untouched until the follow-up proof task.

## The source

[Flocchini2008Deployment] §2, p. 70: "A move may stop before the robot reaches its
destination"; assumption (A2), p. 70: "The distance traveled by a sensor in a cycle is not
infinite, nor infinitesimally small (unless it brings the sensor to its destination)".

## The reading of `δ`

This is the reading of `Plane.NonRigidMove` / `Plane.stopPoint` (`Plane/Robots.lean`,
`Plane/LCM.lean`) transposed to the circle `AddCircle L`: a robot told to move by the
displacement `x : ℝ` (clockwise when `x > 0`) travels in the direction of `x` a distance `s`
with `min δ |x| ≤ s ≤ |x|`, so it reaches its destination whenever `|x| ≤ δ`.  The adversary
chooses, per round and per robot, the fraction `τ` of the path where the move stops
(`Adv := Fin n → ℝ`, as `PlaneAdv.travel`); the distance travelled is
`nrDist δ τ x = max (min δ |x|) (clamp₀₁ τ · |x|)`, and `τ = 1` (`reachAdv`) lets every robot
reach its destination.

`δ > 0` is the adversary's: the task `circleTeamTaskNR` quantifies over **every** `δ > 0`, and
the rule is not told `δ` (its Compute reads only `L`, the team and its view, as in
`circleTeamTask`).  Every other field of the models is that of `circleTeamModel` / `assembleT`.

## Results

| Statement | Lean | Status |
|---|---|---|
| the non-rigid circle system | `circleSystemNR`, `nrDist`, `nrDisp`, `reachAdv` | definition |
| task, per-team model, lifted model | `circleTeamTaskNRAt`, `circleTeamTaskNR`, `circleTeamModelNR`, `assembleTNR` | definition |
| (a) a move travels at least `min δ |x|`, at most `|x|`, in the direction of `x` | `move_nonRigid`, `move_reach_of_le` | PROVED |
| (b) the adversary `τ = 1` reproduces the rigid step | `move_reachAdv`, `step_reachAdv`, `execToNR`, `asyncRun_toNR` | PROVED |
| (c) the non-rigid task implies the rigid one | `circleTeamTaskNRAt.toRigid`, `circleTeamTaskNR.toRigid`, `assembleTNR_solves_imp` | PROVED |
| (d) the rule that never moves solves every instance of one robot | `idle_solves_team_one_NR`, `claimTNR_exact_one` | PROVED |
| (e) shape facts | `assembleTNR_teamAt`, `assembleTNR_admits`, `assembleTNR_solves`, `assembleTNR_coloursAt`, `assembleTNR_coloursAt_oblivious` | PROVED |

Not here (follow-up tasks): the proof of Theorem 2 of [Flocchini2008Deployment] over
`assembleTNR`, and the generator switch of `model_oriented` (coordinator).
-/

namespace MobilityMatters.Assemble.RingDeploymentTeamNonRigid

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.RingDeploymentTeam

/-! ## The distance travelled -/

/-- **The distance a robot travels** when told the displacement `x`, the adversary stopping it
at the fraction `τ` of its path, with the minimum distance `δ` (`Plane.stopPoint` on a line). -/
noncomputable def nrDist (δ τ x : ℝ) : ℝ := max (min δ |x|) (max 0 (min 1 τ) * |x|)

/-- **The displacement a robot makes**: the distance `nrDist δ τ x`, in the direction of `x`. -/
noncomputable def nrDisp (δ τ x : ℝ) : ℝ := if 0 ≤ x then nrDist δ τ x else -nrDist δ τ x

theorem nrDist_nonneg (δ τ x : ℝ) : 0 ≤ nrDist δ τ x :=
  le_max_of_le_right (mul_nonneg (le_max_left _ _) (abs_nonneg x))

theorem min_le_nrDist (δ τ x : ℝ) : min δ |x| ≤ nrDist δ τ x := le_max_left _ _

theorem nrDist_le (δ τ x : ℝ) : nrDist δ τ x ≤ |x| :=
  max_le (min_le_right _ _)
    (mul_le_of_le_one_left (abs_nonneg x) (max_le zero_le_one (min_le_left _ _)))

theorem nrDist_one (δ x : ℝ) : nrDist δ 1 x = |x| := by
  refine le_antisymm (nrDist_le δ 1 x) ?_
  unfold nrDist
  rw [min_self, max_eq_right zero_le_one, one_mul]
  exact le_max_right _ _

theorem nrDist_of_le {δ x : ℝ} (τ : ℝ) (h : |x| ≤ δ) : nrDist δ τ x = |x| :=
  le_antisymm (nrDist_le δ τ x) ((min_eq_right h).symm.le.trans (le_max_left _ _))

theorem abs_nrDisp (δ τ x : ℝ) : |nrDisp δ τ x| = nrDist δ τ x := by
  unfold nrDisp
  split_ifs
  · exact abs_of_nonneg (nrDist_nonneg δ τ x)
  · rw [abs_neg]; exact abs_of_nonneg (nrDist_nonneg δ τ x)

theorem nrDisp_mul_nonneg (δ τ x : ℝ) : 0 ≤ nrDisp δ τ x * x := by
  have h0 := nrDist_nonneg δ τ x
  unfold nrDisp
  split_ifs with h
  · exact mul_nonneg h0 h
  · nlinarith [not_le.mp h]

theorem nrDisp_of_dist {δ τ x : ℝ} (h : nrDist δ τ x = |x|) : nrDisp δ τ x = x := by
  unfold nrDisp
  split_ifs with hx
  · rw [h, abs_of_nonneg hx]
  · rw [h, abs_of_neg (not_le.mp hx), neg_neg]

theorem nrDisp_one (δ x : ℝ) : nrDisp δ 1 x = x := nrDisp_of_dist (nrDist_one δ x)

theorem nrDisp_zero (δ τ : ℝ) : nrDisp δ τ 0 = 0 := by
  have h := nrDist_le δ τ 0
  rw [abs_zero, ← abs_nrDisp] at h
  exact abs_nonpos_iff.mp h

/-! ## The system -/

/-- **The robots on an oriented circle with non-rigid moves**: `Pos`, `Light`, `Snap`, `Act`
and `look` are those of `circleSystemRel`; the adversary chooses, per robot, the fraction `τ`
of the path where its move stops, and a robot told to move by `x` travels `nrDisp δ τ x`. -/
noncomputable def circleSystemNR (L δ : ℝ) (n : ℕ) (C : Type*) : System (Fin n) where
  Pos := AddCircle L
  Light := C
  Snap := CircleRelView L
  Act := ℝ
  Adv := Fin n → ℝ
  look := fun _ c i => Set.range (fun j => (c j).1 - (c i).1)
  move := fun τ c i x => (c i).1 + ((nrDisp δ (τ i) x : ℝ) : AddCircle L)

/-- **The adversary that lets every robot reach its destination.** -/
def reachAdv (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- **(a) A non-rigid move** goes in the direction of `x` by a distance between `min δ |x|`
and `|x|`. -/
theorem move_nonRigid {L δ : ℝ} {n : ℕ} {C : Type*} (τ : Fin n → ℝ)
    (c : Fin n → AddCircle L × C) (i : Fin n) (x : ℝ) :
    ∃ s : ℝ, (circleSystemNR L δ n C).move τ c i x = (c i).1 + (s : AddCircle L) ∧
      0 ≤ s * x ∧ min δ |x| ≤ |s| ∧ |s| ≤ |x| :=
  ⟨nrDisp δ (τ i) x, rfl, nrDisp_mul_nonneg _ _ _,
    (abs_nrDisp δ (τ i) x).symm ▸ min_le_nrDist _ _ _,
    (abs_nrDisp δ (τ i) x).symm ▸ nrDist_le _ _ _⟩

/-- **A move of at most `δ` reaches its destination**, whatever the adversary does. -/
theorem move_reach_of_le {L δ : ℝ} {n : ℕ} {C : Type*} (τ : Fin n → ℝ)
    (c : Fin n → AddCircle L × C) (i : Fin n) {x : ℝ} (h : |x| ≤ δ) :
    (circleSystemNR L δ n C).move τ c i x = (circleSystemRel L n C).move () c i x := by
  show (c i).1 + ((nrDisp δ (τ i) x : ℝ) : AddCircle L) = (c i).1 + ((x : ℝ) : AddCircle L)
  rw [nrDisp_of_dist (nrDist_of_le _ h)]

/-- **(b) Under `reachAdv` a move is rigid.** -/
theorem move_reachAdv {L δ : ℝ} {n : ℕ} {C : Type*} (c : Fin n → AddCircle L × C) (i : Fin n)
    (x : ℝ) :
    (circleSystemNR L δ n C).move (reachAdv n) c i x = (circleSystemRel L n C).move () c i x := by
  show (c i).1 + ((nrDisp δ 1 x : ℝ) : AddCircle L) = (c i).1 + ((x : ℝ) : AddCircle L)
  rw [nrDisp_one]

/-- An algorithm of the rigid system, run in the non-rigid one (the same Compute). -/
def toNR (δ : ℝ) {L : ℝ} {n : ℕ} {C S : Type*} (alg : Algorithm (circleSystemRel L n C) S) :
    Algorithm (circleSystemNR L δ n C) S where
  init := alg.init
  initLight := alg.initLight
  compute := alg.compute

/-- **(b) The adversary `reachAdv` reproduces the rigid round exactly.** -/
theorem step_reachAdv {L δ : ℝ} {n : ℕ} {C S : Type*}
    (alg : Algorithm (circleSystemRel L n C) S) (A : Set (Fin n))
    (c : Configuration (circleSystemRel L n C) S) :
    step (circleSystemNR L δ n C) (toNR δ alg) A (reachAdv n) c =
      step (circleSystemRel L n C) alg A () c := by
  funext i
  by_cases hi : i ∈ A
  · refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact (step_active_position _ _ _ _ _ hi).trans
        ((move_reachAdv _ _ _).trans (step_active_position _ _ _ _ _ hi).symm)
    · exact (step_active_light _ _ _ _ _ hi).trans
        (step_active_light (circleSystemRel L n C) alg A () c hi).symm
    · exact (step_active _ _ _ _ _ hi).trans (step_active (circleSystemRel L n C) alg A () c hi).symm
  · exact (step_inactive _ _ _ _ _ hi).trans (step_inactive _ _ _ _ _ hi).symm

/-- **A rigid execution is a non-rigid execution** under the adversary `reachAdv`. -/
noncomputable def execToNR (δ : ℝ) {L : ℝ} {n : ℕ} {C S : Type*}
    {alg : Algorithm (circleSystemRel L n C) S} (e : Execution (circleSystemRel L n C) alg) :
    Execution (circleSystemNR L δ n C) (toNR δ alg) where
  conf := e.conf
  sched := e.sched
  adv := fun _ => reachAdv n
  step_eq := fun t => (e.step_eq t).trans (step_reachAdv alg (e.sched t) (e.conf t)).symm

/-- An asynchronous state of the rigid system, read in the non-rigid one. -/
def stateNR (δ : ℝ) {L : ℝ} {n : ℕ} {C S : Type*} (s : Async.AState (circleSystemRel L n C) S) :
    Async.AState (circleSystemNR L δ n C) S :=
  ⟨s.conf, s.snap, s.act, s.seen⟩

/-- **(b) The asynchronous events under `reachAdv` are the rigid ones.** -/
theorem run_reachAdv {L δ : ℝ} {n : ℕ} {C S : Type*} (alg : Algorithm (circleSystemRel L n C) S)
    (s : Async.AState (circleSystemRel L n C) S) (ev : Async.Event (Fin n)) :
    (stateNR δ s).run (toNR δ alg) (reachAdv n) ev = stateNR δ (s.run alg () ev) := by
  cases ev with
  | idle => rfl
  | look i => rfl
  | compute i =>
    simp only [Async.AState.run, stateNR]
    cases s.snap i <;> rfl
  | move i =>
    simp only [Async.AState.run, stateNR]
    cases s.act i <;> cases s.seen i
    · rfl
    · rfl
    · rfl
    · rename_i a cf
      have hm : (circleSystemNR L δ n C).move (reachAdv n) cf i a =
          (circleSystemRel L n C).move () cf i a := move_reachAdv cf i a
      dsimp only
      erw [hm]
      rfl

/-- **The asynchronous constraint transfers** to the execution under `reachAdv`. -/
theorem asyncRun_toNR (δ : ℝ) {L : ℝ} {n : ℕ} {C S : Type*}
    {alg : Algorithm (circleSystemRel L n C) S} (e : Execution (circleSystemRel L n C) alg)
    (h : AsyncRun e) : AsyncRun (execToNR δ e) := by
  obtain ⟨ae, hf, hc⟩ := h
  let ae' : Async.AsyncExecution (circleSystemNR L δ n C) (toNR δ alg) :=
    ⟨ae.c₀, ae.ev, fun _ => reachAdv n⟩
  have hs : ∀ t, ae'.state t = stateNR δ (ae.state t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show (ae'.state t).run (toNR δ alg) (reachAdv n) (ae.ev t) =
        stateNR δ ((ae.state t).run alg (ae.adv t) (ae.ev t))
      rw [ih, run_reachAdv]
      rfl
  refine ⟨ae', hf, fun t => ?_⟩
  rw [hs]
  exact hc t

/-- **The scheduler constraint transfers** to the execution under `reachAdv`. -/
theorem holds_toNR (δ : ℝ) {L : ℝ} {n : ℕ} {C S : Type*}
    {alg : Algorithm (circleSystemRel L n C) S} (e : Execution (circleSystemRel L n C) alg)
    (s : Scheduler) (h : s.holds e) : s.holds (execToNR δ e) := by
  cases s with
  | fsync => exact h
  | ssync => exact h
  | sequential => exact h
  | async => exact ⟨h.1, asyncRun_toNR δ e h.2⟩

/-! ## The task and the models -/

/-- The Look–Compute–Move algorithm of a rule in the non-rigid system (not told `δ`). -/
def toAlgorithmNR (u : CircleUniformAlgorithm) (L δ : ℝ) (n x : ℕ) :
    Algorithm (circleSystemNR L δ n (Fin u.colours)) (Fin u.states) :=
  toNR δ (u.toAlgorithm L n x)

/-- **The task for one minimum distance `δ`**: every execution of the rule, told `x`, by the
team of the instance, from its start, under the scheduler of the axes and every choice of the
stopping points, meets the goal. -/
def circleTeamTaskNRAt (axes : GraphRobotAxes) (δ : ℝ) (u : CircleUniformAlgorithm) (x : ℕ)
    (w : CircleTeamInstance) : Prop :=
  ∀ e : Common.Execution (circleSystemNR w.L δ w.k (Fin u.colours)) (toAlgorithmNR u w.L δ w.k x),
    e.conf 0 = initialConfiguration _ (toAlgorithmNR u w.L δ w.k x) w.start →
    Scheduler.holds axes.scheduler e →
      circleGoal e w.L rfl

/-- **The task with non-rigid moves**: the rule meets the goal for **every** minimum distance
`δ > 0` (the adversary's, not told to the rule). -/
def circleTeamTaskNR (axes : GraphRobotAxes) (u : CircleUniformAlgorithm) (x : ℕ)
    (w : CircleTeamInstance) : Prop :=
  ∀ δ : ℝ, 0 < δ → circleTeamTaskNRAt axes δ u x w

/-- **(c) A rule that copes with non-rigid moves copes with rigid ones** (for each `δ`). -/
theorem circleTeamTaskNRAt.toRigid {axes : GraphRobotAxes} {δ : ℝ} {u : CircleUniformAlgorithm}
    {x : ℕ} {w : CircleTeamInstance} (h : circleTeamTaskNRAt axes δ u x w) :
    circleTeamTask axes u x w := by
  intro e h0 hs
  exact h (execToNR δ e) h0 (holds_toNR δ e _ hs)

/-- **(c)** `circleTeamTaskNR axes u x w → circleTeamTask axes u x w`. -/
theorem circleTeamTaskNR.toRigid {axes : GraphRobotAxes} {u : CircleUniformAlgorithm} {x : ℕ}
    {w : CircleTeamInstance} (h : circleTeamTaskNR axes u x w) : circleTeamTask axes u x w :=
  (h 1 one_pos).toRigid

/-- **The per-team model with non-rigid moves**: as `circleTeamModel`, with the task
`circleTeamTaskNR`. -/
noncomputable def circleTeamModelNR (axes : GraphRobotAxes) (goal : GraphRobotGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := CircleTeamInstance
  Algo := CircleTeamAlgorithm axes
  goal a w := w.k = a.robots ∧ circleTeamTaskNR axes a.rule.1 a.robots w
  Solves a w := w.k = a.robots ∧ circleTeamTaskNR axes a.rule.1 a.robots w
  team w := w.k
  size _ := 0
  edges _ := 0
  degree _ := 2
  agents a := a.robots
  colours a := Survey.RingDeployment.Colours (LightAccess.toPlane axes.memory) a.rule.1.colours
  bits a _ := bits (S := Fin a.rule.1.states)
  time _ _ := 0
  admits a w := w.k = a.robots ∧ axes.start.ok w.start

/-- **The model of `ring-deployment` with the team in the instance and non-rigid moves**. -/
noncomputable def assembleTNR (axes : GraphRobotAxes) (goal : GraphRobotGoal) : Model :=
  (circleTeamModelNR axes goal).teamFromInstance (UniformCircleAlgorithm axes)
    (Knowledge.team _) (fun u x k => uniformRun u x k)

@[simp] theorem assembleTNR_assumptions (axes : GraphRobotAxes) (goal : GraphRobotGoal) :
    (assembleTNR axes goal).assumptions = axesToAssumptions axes goal := rfl

/-- **(e) The team of the run is the team of the instance.** -/
theorem assembleTNR_teamAt (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (u : (assembleTNR axes goal).Algo) (w : (assembleTNR axes goal).World) :
    (assembleTNR axes goal).teamAt u w = (assembleTNR axes goal).team w := rfl

@[simp] theorem assembleTNR_team (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (w : CircleTeamInstance) : (assembleTNR axes goal).team w = w.k := rfl

/-- **(e) Admission does not depend on the rule.** -/
theorem assembleTNR_admits (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (u : UniformCircleAlgorithm axes) (w : CircleTeamInstance) :
    (assembleTNR axes goal).admits u w ↔ axes.start.ok w.start :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- **(e) The rule meets the goal on `w`** under every non-rigid adversary. -/
theorem assembleTNR_solves (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (u : UniformCircleAlgorithm axes) (w : CircleTeamInstance) :
    (assembleTNR axes goal).Solves u w ↔ circleTeamTaskNR axes u.1 w.k w :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- **(c) A solution in the non-rigid model is a solution in the rigid model.** -/
theorem assembleTNR_solves_imp (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (u : UniformCircleAlgorithm axes) (w : CircleTeamInstance)
    (h : (assembleTNR axes goal).Solves u w) : (assembleT axes goal).Solves u w :=
  (assembleT_solves axes goal u w).2 ((assembleTNR_solves axes goal u w).1 h).toRigid

/-- **(e) The colours of a rule do not depend on the instance.** -/
theorem assembleTNR_coloursAt (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (u : UniformCircleAlgorithm axes) (w : CircleTeamInstance) :
    (assembleTNR axes goal).coloursAt u w =
      Survey.RingDeployment.Colours (LightAccess.toPlane axes.memory) u.1.colours := rfl

/-- **(e) Oblivious robots carry no light.** -/
theorem assembleTNR_coloursAt_oblivious (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (hm : axes.memory = .none) (u : UniformCircleAlgorithm axes) (w : CircleTeamInstance) :
    (assembleTNR axes goal).coloursAt u w = 0 := by
  rw [assembleTNR_coloursAt, hm]
  rfl

/-! ## (d) The team of one -/

/-- A round of the rule that never moves changes nothing, whatever the stopping points. -/
theorem idle_stepNR {L δ : ℝ} {n x : ℕ} (active : Set (Fin n)) (τ : Fin n → ℝ)
    (c : Configuration (circleSystemNR L δ n (Fin idleRule.colours)) (Fin idleRule.states)) :
    step (circleSystemNR L δ n (Fin idleRule.colours)) (toAlgorithmNR idleRule L δ n x) active τ c
      = c := by
  funext i
  unfold step
  by_cases hi : i ∈ active
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
    have h1 : ∀ a b : Fin 1, a = b := fun a b => Subsingleton.elim a b
    refine Prod.ext (Prod.ext ?_ (h1 _ _)) (h1 _ _)
    exact (congrArg (fun r : ℝ => (show AddCircle L from (c i).1.1) + (r : AddCircle L))
      (nrDisp_zero δ (τ i))).trans (by rw [AddCircle.coe_zero, add_zero])
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]

/-- **(d) The rule that never moves meets the goal on every instance of one robot**, under
non-rigid moves. -/
theorem idle_solves_team_one_NR (axes : GraphRobotAxes) (w : CircleTeamInstance) (hw : w.k = 1) :
    circleTeamTaskNR axes idleRule w.k w := by
  intro δ _ e _ _
  have hconst : ∀ t, e.conf t = e.conf 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [e.step_eq t]
      exact (idle_stepNR (n := w.k) (x := w.k) _ _ _).trans ih
  have h0 : (0 : ℕ) < w.k := by omega
  let i0 : Fin w.k := ⟨0, h0⟩
  refine ⟨0, (e.conf 0 i0).1.1, Equiv.refl _, ?_, ?_⟩
  · intro t _
    funext i
    exact congrArg (fun x => (x i).1.1) (hconst t)
  · intro i
    have hi : i = i0 := Fin.ext (by have := i.isLt; simp [i0]; omega)
    subst hi
    simp only [i0, Equiv.refl_apply, Nat.cast_zero, zero_mul, AddCircle.coe_zero]
    exact (add_zero (show AddCircle w.L from (e.conf 0 ⟨0, h0⟩).1.1)).symm

/-- **(d) The sub-family claim on the team class `exact 1`** over `assembleTNR` (degenerate,
not a discharge of any row). -/
theorem claimTNR_exact_one (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (hstart : ∀ s : Fin 1 → AddCircle (1 : ℝ), axes.start.ok s) :
    ClaimT (assembleTNR axes goal) (Bound.exact 1) .finite .finite .finite := by
  refine ⟨⟨idleRule, idleRule_admissible axes⟩, 0,
    ⟨⟨1, one_pos, 1, le_rfl, fun _ => 0⟩, ⟨rfl, hstart _⟩, rfl⟩, trivial, trivial, trivial, ?_⟩
  intro w hw
  exact ⟨rfl, idle_solves_team_one_NR axes w hw.2⟩

end MobilityMatters.Assemble.RingDeploymentTeamNonRigid
