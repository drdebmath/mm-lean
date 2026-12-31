module

public import MobilityMatters.Assemble.GraphRobots
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# Ring deployment with the team in the instance (lane L6 of `proof/team-from-instance-plan.md`)

The circle model of `Assemble/GraphRobots.lean` (`circleModel`) reads the team as a measure of
the algorithm: a `CircleProgram` declares `robots`, and an instance carries a start for every
team size.  This file gives the family `ring-deployment` the **input** reading (option A): the
instance carries the team `k` and its start, and an algorithm is **one** rule, run by the team
of the instance (`Model.teamFromInstance`).

## What the robots see and know ([Flocchini2008Deployment], §2 and §4)

* **Locate in the robot's own frame** (the repair of item 9 of
  `proof/next-targets-2026-11-06.md`, self-position sensing).  The source: "It determines, in
  its own coordinate system, the positions of the other sensors" (§2), and the protocol
  *Uniform Known* measures the distance to the clockwise neighbour of the robot itself (§4.1).
  The legacy `circleSystem` gives every robot the same indexed configuration, so a robot does
  not know which point is its own (`Survey/RingDeployment/Proofs.lean`, `circleView_blind`).
  Here the view is the **set of occupied points translated so that the robot stands at `0`**
  (`circleSystemRel`): the ring is oriented (`frames = chirality`), so the frames agree up to
  translation, and the set (not a multiset, not an indexed family) is the view of the
  multiplicity axis `none`: neither indices nor the team size can be read off it.
* **Knowledge of `d`.**  Theorem 2 assumes that the sensors know `d = L/k` ("the desired final
  distance `d` is known or computable (e.g., both the number of sensors and the length of the
  ring are known)", §4).  The rule is told the team `k` (`Knowledge.team`), and the length `L`
  is the parameter of its view, so it knows `d`.  The legacy model told the same (`compute L n`).
* **The start** is the adversary's, for the team of the instance (`CircleTeamInstance.start`).
  The source's exclusion "initially no two sensors are placed at the same location" (§3) is a
  source exclusion of the generator (`SOURCE_EXCLUSIONS`, `startDistinct`), not part of the
  assembler.

## What is not repaired here (listed in the tracker)

* the **unoriented** ring (`frames = none`) of the lower bound row ([Flocchini2008Deployment]
  Theorem 1): the family has one variant, the oriented one, and no frames axis to vary;
* the **non-rigid** moves of the movement axis and the **limited** visibility `2d` of
  Theorem 2 (the variant records unlimited visibility, which is stronger for an algorithm);
* the measured **time** (the model's time is `0`) and the protocol itself.

## What is proved

* `assembleT_teamAt`, `assembleT_admits`, `assembleT_solves`, `assembleT_coloursAt`: the shape
  facts of the lifted model;
* `uniform_run_transfer`: on each instance the lifted model is the per-team model run by the
  team of the instance, with every measure;
* `questionOnT_exact_of_per_team`: per-team impossibilities lift;
* `idle_solves_team_one`, `claimT_exact_one`: the team class `exact 1` is met by the rule that
  never moves (a **sub-family** statement, and the only degenerate one: the full rows ask for
  one rule for **every** team, so the one-robot witness of the legacy model no longer
  discharges them).
-/

namespace MobilityMatters.Assemble.RingDeploymentTeam

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots

/-! ## Instances and the view -/

/-- An **instance** of `ring-deployment` with the team in it: a circle of length `L`, a team of
`k ≥ 1` robots, and the start the adversary chooses for them. -/
structure CircleTeamInstance where
  /-- the length of the circle -/
  L : ℝ
  /-- the circle is not degenerate -/
  hL : 0 < L
  /-- the team of the instance -/
  k : ℕ
  /-- the team is not empty -/
  hk : 1 ≤ k
  /-- the start of the robots of the team -/
  start : Fin k → AddCircle L

/-- **The view of a robot**: the occupied points of the circle, in the robot's own frame (the
robot stands at `0`; the clockwise orientation is common). -/
abbrev CircleRelView (L : ℝ) := Set (AddCircle L)

/-- **The system of the robots on an oriented circle, with Locate in the robot's frame**: the
view of robot `i` is the set of the points `c j - c i`; the move is a displacement clockwise. -/
def circleSystemRel (L : ℝ) (n : ℕ) (C : Type*) : System (Fin n) where
  Pos := AddCircle L
  Light := C
  Snap := CircleRelView L
  Act := ℝ
  Adv := Unit
  look := fun _ c i => Set.range (fun j => (c j).1 - (c i).1)
  move := fun _ c i δ => (c i).1 + ((δ : ℝ) : AddCircle L)

/-- **The robot stands at the origin of its own view.** -/
theorem zero_mem_look {L : ℝ} {n : ℕ} {C : Type*} (adv : Unit) (c : Fin n → AddCircle L × C)
    (i : Fin n) :
    (0 : AddCircle L) ∈ (show Set (AddCircle L) from (circleSystemRel L n C).look adv c i) :=
  ⟨i, sub_self _⟩

/-- **Co-located robots see the same view** (the view depends on the position only). -/
theorem look_of_same_pos {L : ℝ} {n : ℕ} {C : Type*} (adv : Unit) (c : Fin n → AddCircle L × C)
    (i i' : Fin n) (h : (c i).1 = (c i').1) :
    (circleSystemRel L n C).look adv c i = (circleSystemRel L n C).look adv c i' := by
  simp only [circleSystemRel, h]

/-! ## Uniform rules -/

/-- **A rule** of the robots on a circle, with `c` colours and `K` states, for every team: its
Compute reads the length `L`, the team `k` it is told, its state and its view. -/
structure CircleUniformProgram (c K : ℕ) where
  init : Fin K
  initLight : Fin c
  compute : ∀ (L : ℝ), ℕ → Fin K → CircleRelView L → Fin K × Fin c × ℝ
  stopped : Fin K → Prop
  staysWhenStopped : ∀ (L : ℝ) (x : ℕ) (s : Fin K) (v : CircleRelView L),
    stopped s → (compute L x s v).1 = s ∧ (compute L x s v).2.2 = 0

/-- **A uniform algorithm**: the alphabet sizes and the rule. -/
structure CircleUniformAlgorithm where
  colours : ℕ
  states : ℕ
  program : CircleUniformProgram colours states

/-- The memory axis, as for the legacy circle algorithms (`CircleAlgorithm.Admissible`). -/
def CircleUniformAlgorithm.Admissible (axes : GraphRobotAxes) (u : CircleUniformAlgorithm) :
    Prop :=
  (axes.memory = .none → u.colours = 1 ∧ u.states = 1) ∧
    (axes.memory = .both → 1 ≤ u.colours)

/-- The rules admissible for the axes. -/
abbrev UniformCircleAlgorithm (axes : GraphRobotAxes) :=
  {u : CircleUniformAlgorithm // u.Admissible axes}

/-- **The Look–Compute–Move algorithm of a rule** on a circle of length `L`, for `n` robots,
told `x`. -/
def CircleUniformAlgorithm.toAlgorithm (u : CircleUniformAlgorithm) (L : ℝ) (n x : ℕ) :
    Algorithm (circleSystemRel L n (Fin u.colours)) (Fin u.states) where
  init := u.program.init
  initLight := u.program.initLight
  compute := fun s v => u.program.compute L x s v

/-- **The task**: every execution of the rule, told `x`, by the team of the instance, from the
instance's start, under the scheduler of the axes, meets the goal of the family. -/
def circleTeamTask (axes : GraphRobotAxes) (u : CircleUniformAlgorithm) (x : ℕ)
    (w : CircleTeamInstance) : Prop :=
  ∀ e : Common.Execution (circleSystemRel w.L w.k (Fin u.colours)) (u.toAlgorithm w.L w.k x),
    e.conf 0 = initialConfiguration _ (u.toAlgorithm w.L w.k x) w.start →
    Scheduler.holds axes.scheduler e →
      circleGoal e w.L rfl

/-! ## The per-team model, and the lifted model -/

/-- **A program written for a team**: the rule, and the team it is run by (and told). -/
structure CircleTeamAlgorithm (axes : GraphRobotAxes) where
  robots : ℕ
  rule : UniformCircleAlgorithm axes

/-- **The per-team model**: an algorithm is a rule run by the team it declares, admitted on the
instances of that team.  This is the fixed-team reading the lifted model is built from. -/
noncomputable def circleTeamModel (axes : GraphRobotAxes) (goal : GraphRobotGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := CircleTeamInstance
  Algo := CircleTeamAlgorithm axes
  goal a w := w.k = a.robots ∧ circleTeamTask axes a.rule.1 a.robots w
  Solves a w := w.k = a.robots ∧ circleTeamTask axes a.rule.1 a.robots w
  team w := w.k
  size _ := 0
  edges _ := 0
  degree _ := 2
  agents a := a.robots
  colours a := Survey.RingDeployment.Colours (LightAccess.toPlane axes.memory) a.rule.1.colours
  bits a _ := bits (S := Fin a.rule.1.states)
  time _ _ := 0
  admits a w := w.k = a.robots ∧ axes.start.ok w.start

/-- `run u x k`: the rule `u` run by `k` robots (told `k`, the knowledge `team`). -/
def uniformRun {axes : GraphRobotAxes} (u : UniformCircleAlgorithm axes) (_ : ℕ) (k : ℕ) :
    CircleTeamAlgorithm axes :=
  ⟨k, u⟩

/-- **The model of `ring-deployment` with the team in the instance**: one rule, run by the
team of the instance, told the team (so `d = L/k` is known). -/
noncomputable def assembleT (axes : GraphRobotAxes) (goal : GraphRobotGoal) : Model :=
  (circleTeamModel axes goal).teamFromInstance (UniformCircleAlgorithm axes)
    (Knowledge.team _) (fun u x k => uniformRun u x k)

@[simp] theorem assembleT_assumptions (axes : GraphRobotAxes) (goal : GraphRobotGoal) :
    (assembleT axes goal).assumptions = axesToAssumptions axes goal := rfl

/-- **The shape fact**: the team of the run is the team of the instance. -/
theorem assembleT_teamAt (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (u : (assembleT axes goal).Algo) (w : (assembleT axes goal).World) :
    (assembleT axes goal).teamAt u w = (assembleT axes goal).team w := rfl

@[simp] theorem assembleT_team (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (w : CircleTeamInstance) : (assembleT axes goal).team w = w.k := rfl

/-- **Admission does not depend on the rule**: the start fits the start policy. -/
theorem assembleT_admits (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (u : UniformCircleAlgorithm axes) (w : CircleTeamInstance) :
    (assembleT axes goal).admits u w ↔ axes.start.ok w.start :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- **The rule meets the goal on `w`**: its run by the team of `w`, told that team. -/
theorem assembleT_solves (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (u : UniformCircleAlgorithm axes) (w : CircleTeamInstance) :
    (assembleT axes goal).Solves u w ↔ circleTeamTask axes u.1 w.k w :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- **The colours of a rule do not depend on the instance**. -/
theorem assembleT_coloursAt (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (u : UniformCircleAlgorithm axes) (w : CircleTeamInstance) :
    (assembleT axes goal).coloursAt u w =
      Survey.RingDeployment.Colours (LightAccess.toPlane axes.memory) u.1.colours := rfl

/-- **Oblivious robots carry no light**: the colour measure is `0`. -/
theorem assembleT_coloursAt_oblivious (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (hm : axes.memory = .none) (u : UniformCircleAlgorithm axes) (w : CircleTeamInstance) :
    (assembleT axes goal).coloursAt u w = 0 := by
  rw [assembleT_coloursAt, hm]
  rfl

/-- **On each instance the lifted model is the per-team model run by the team of the
instance**, with every measure. -/
theorem uniform_run_transfer (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (u : UniformCircleAlgorithm axes) (w : CircleTeamInstance) :
    ((assembleT axes goal).admits u w ↔ (circleTeamModel axes goal).admits ⟨w.k, u⟩ w) ∧
    ((assembleT axes goal).Solves u w ↔ (circleTeamModel axes goal).Solves ⟨w.k, u⟩ w) ∧
    (assembleT axes goal).time u w = (circleTeamModel axes goal).time ⟨w.k, u⟩ w ∧
    (assembleT axes goal).bits u w = (circleTeamModel axes goal).bits ⟨w.k, u⟩ w ∧
    (assembleT axes goal).coloursAt u w = (circleTeamModel axes goal).colours ⟨w.k, u⟩ :=
  ⟨Iff.rfl, Iff.rfl, rfl, rfl, rfl⟩

/-- **Per-team impossibilities lift**: if every program written for the team `j` that is
admitted on an instance of `P` fails on one, no rule meets the goal on the team class
`exact j`. -/
theorem questionOnT_exact_of_per_team (axes : GraphRobotAxes) (goal : GraphRobotGoal) (j : ℕ)
    (P : CircleTeamInstance → Prop) (c b t : Bound CircleTeamInstance)
    (h : ∀ a : (circleTeamModel axes goal).Algo, (circleTeamModel axes goal).agents a = j →
      (∃ w, (circleTeamModel axes goal).admits a w ∧ P w) →
      ∃ w, (circleTeamModel axes goal).admits a w ∧ P w ∧
        ¬ (circleTeamModel axes goal).Solves a w) :
    QuestionOnT (assembleT axes goal) P (Bound.exact j) c b t :=
  teamFromInstance_questionOnT_of_fixed (M := circleTeamModel axes goal)
    (κ := Knowledge.team _) id (fun _ => rfl) (fun _ _ h => h.1) (fun _ _ _ => rfl) h

/-! ## The team of one: the only degenerate sub-family -/

/-- **The rule that never moves** (oblivious: one colour, one state). -/
def idleRule : CircleUniformAlgorithm where
  colours := 1
  states := 1
  program :=
    { init := 0
      initLight := 0
      compute := fun _ _ _ _ => (0, 0, 0)
      stopped := fun _ => True
      staysWhenStopped := fun _ _ s _ _ => ⟨Fin.ext (by omega), rfl⟩ }

theorem idleRule_admissible (axes : GraphRobotAxes) : idleRule.Admissible axes :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => le_rfl⟩

/-- A round of the rule that never moves changes nothing. -/
theorem idle_step {L : ℝ} {n x : ℕ} (active : Set (Fin n)) (adv : Unit)
    (c : Configuration (circleSystemRel L n (Fin idleRule.colours)) (Fin idleRule.states)) :
    step (circleSystemRel L n (Fin idleRule.colours)) (idleRule.toAlgorithm L n x) active adv c
      = c := by
  funext i
  unfold step
  by_cases hi : i ∈ active
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
    have h1 : ∀ a b : Fin 1, a = b := fun a b => Subsingleton.elim a b
    refine Prod.ext (Prod.ext ?_ (h1 _ _)) (h1 _ _)
    simp [circleSystemRel, CircleUniformAlgorithm.toAlgorithm, idleRule]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]

/-- **The rule that never moves meets the goal on every instance of one robot.** -/
theorem idle_solves_team_one (axes : GraphRobotAxes) (w : CircleTeamInstance) (hw : w.k = 1) :
    circleTeamTask axes idleRule w.k w := by
  intro e _ _
  have hconst : ∀ t, e.conf t = e.conf 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [e.step_eq t]
      exact (idle_step (n := w.k) (x := w.k) _ _ _).trans ih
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

/-- **The sub-family claim on the team class `exact 1`** (degenerate, not a discharge of any
row): the rule that never moves meets the goal on every admitted instance of one robot. -/
theorem claimT_exact_one (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (hstart : ∀ s : Fin 1 → AddCircle (1 : ℝ), axes.start.ok s) :
    ClaimT (assembleT axes goal) (Bound.exact 1) .finite .finite .finite := by
  refine ⟨⟨idleRule, idleRule_admissible axes⟩, 0,
    ⟨⟨1, one_pos, 1, le_rfl, fun _ => 0⟩, ⟨rfl, hstart _⟩, rfl⟩, trivial, trivial, trivial, ?_⟩
  intro w hw
  exact ⟨rfl, idle_solves_team_one axes w hw.2⟩

end MobilityMatters.Assemble.RingDeploymentTeam
