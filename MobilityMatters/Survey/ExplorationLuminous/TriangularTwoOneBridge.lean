module

public import MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOneGame
public import MobilityMatters.Survey.ExplorationLuminous.Models.TriangularFsyncPerpetual

@[expose] public section

/-!
# Two robots, one colour, `φ = 1`: the adversary in the generated model

Stub of hub task #904.  For a program of two robots, one colour and one state, on any triangular
grid instance, the adversary builds a run of `model_triangular_fsync_perpetual` (FSYNC, no
fault, every frame a rotation, so every mirror bit `false` and kept: `frameConsistency =
perRobot`) whose positions follow the abstract rounds `AStep R` for the rules `R` read off the
program in the frozen views of a complete node:
* lone view (complete node, partner out of sight): `R.lone` iff the program steps to a unit
  vector; the adversary's frame sends that step to `down x` (`frameFor`, as in
  `TriangularOneRobot.chosen`);
* tower on a complete node: the same with `R.tower`; both robots get the same frame;
* partner on a neighbour, robot on a complete node: the adversary's frame names the partner
  `(1, 0)`; a unit step `triRot^[k] (1,0)` gives `R.pair = some k`, else `none`;
* border node: the identity frame (any move is allowed by `AStep`).
The views of a complete node do not depend on anything else (`TriangularOneRobot.visible_eq`,
`look_frozen`); the light is constant (one colour) and the state is constant (one state).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOne

open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- Whether an action is a step to a unit vector. -/
def brUnitStep : RobotAct (ℤ × ℤ) → Bool
  | .stay => false
  | .step δ => decide (hexNorm δ = 1)

/-- The relative rule of an action taken in the frame that names the partner `(1, 0)`. -/
noncomputable def brPairOf : RobotAct (ℤ × ℤ) → Option (Fin 6)
  | .stay => none
  | .step δ =>
    if h : hexNorm δ = 1 then some (Classical.choose (TriangularOneRobot.unit_eq_rot δ h))
    else none

/-- A frozen view of a complete node for `φ = 1`: every name of norm at most one is visible,
and `m δ` robots of the colour `c0` stand on the node named `δ`. -/
def brView {C : Type*} (c0 : C) (m : ℤ × ℤ → ℕ) : HopView (ℤ × ℤ) C where
  visible := {δ | hexNorm δ ≤ 1}
  colours := fun δ => Multiset.replicate (m δ) c0
  origin := 0

/-- The counts of the lone view. -/
def brLone (δ : ℤ × ℤ) : ℕ := if δ = 0 then 1 else 0

/-- The counts of the tower view. -/
def brTower (δ : ℤ × ℤ) : ℕ := if δ = 0 then 2 else 0

/-- The counts of the view with the partner named `(1, 0)`. -/
def brPair (δ : ℤ × ℤ) : ℕ := if δ = 0 then 1 else if δ = (1, 0) then 1 else 0

/-- The action of the program (one state) in a frozen view. -/
noncomputable def brAct (alg : TriRobotAlgorithm) (w : TriRobotInstance) (m : ℤ × ℤ → ℕ) :
    RobotAct (ℤ × ℤ) :=
  (alg.program.compute w.a w.b alg.program.init (brView alg.program.initLight m)).2.2

/-- The rules of the abstract game read off the program.

Status table of this file (hub task #3360, for [Das2025Triangular] Theorem 3.2, p. 251, row
`obligation_lb_Das2025Triangular_triangular_fsync_perpetual_1`):
source → Lean name → status
* the adversary of the abstract game is a run of `model_triangular_fsync_perpetual`
  (FSYNC, no fault, rotations only, every mirror bit `false`) → `bridge` → PROVED
  (axioms: propext, Classical.choice, Quot.sound).
* one robot, one round → `br_robot_move`, `br_round` → PROVED (helpers).
The adversary uses rotations only, so it is valid for robots that keep their chirality: the
proof does not rest on a model stronger than the source (task #97, finding b). -/
noncomputable def brRules (alg : TriRobotAlgorithm) (w : TriRobotInstance) : Rules where
  lone := brUnitStep (brAct alg w brLone)
  tower := brUnitStep (brAct alg w brTower)
  pair := brPairOf (brAct alg w brPair)

/-- The rotation that sends the step of the action to the displacement to `q`. -/
noncomputable def brToward {a b : ℕ} (x q : Fin a × Fin b) : RobotAct (ℤ × ℤ) → TriFrame
  | .stay => TriFrame.identity
  | .step δ => TriangularOneRobot.frameFor (triAxial q - triAxial x) δ

open Classical in
/-- **The adversary's frame** for the robot at `x` whose partner is at `y`. -/
noncomputable def brFrame (alg : TriRobotAlgorithm) (w : TriRobotInstance)
    (x y : Fin w.a × Fin w.b) : TriFrame :=
  if depth x = 0 then TriFrame.identity
  else if x = y then brToward x (down x) (brAct alg w brTower)
  else if (triGraph w.a w.b).Adj x y then
    TriangularOneRobot.frameFor (triAxial y - triAxial x) (1, 0)
  else brToward x (down x) (brAct alg w brLone)

/-- The partner of a robot. -/
def brOth (alg : TriRobotAlgorithm) (hk : alg.program.robots = 2) (i : Fin alg.program.robots) :
    Fin alg.program.robots :=
  ⟨1 - i.val, by have := i.isLt; omega⟩

/-- The adversary's frames in a configuration. -/
noncomputable def brAdv (alg : TriRobotAlgorithm) (hk : alg.program.robots = 2)
    (w : TriRobotInstance)
    (cfg : Configuration (Assemble.GraphRobots.triSystem w.a w.b 1 (Fin alg.colours)
      alg.program.robots) (Fin alg.states)) (i : Fin alg.program.robots) : TriFrame :=
  brFrame alg w (cfg i).1.1 (cfg (brOth alg hk i)).1.1

/-- **The run of the adversary.** -/
noncomputable def brConf (alg : TriRobotAlgorithm) (hk : alg.program.robots = 2)
    (w : TriRobotInstance) :
    ℕ → Configuration (Assemble.GraphRobots.triSystem w.a w.b 1 (Fin alg.colours)
      alg.program.robots) (Fin alg.states)
  | 0 => initialConfiguration _ (alg.program.toAlgorithm w.a w.b 1)
      (alg.program.initPos w.a w.b w.ha w.hb)
  | t + 1 => step _ (alg.program.toAlgorithm w.a w.b 1) Set.univ
      (brAdv alg hk w (brConf alg hk w t)) (brConf alg hk w t)

theorem brAdv_eq (alg : TriRobotAlgorithm) (hk : alg.program.robots = 2) (w : TriRobotInstance)
    (cfg : Configuration (Assemble.GraphRobots.triSystem w.a w.b 1 (Fin alg.colours)
      alg.program.robots) (Fin alg.states)) (i : Fin alg.program.robots) :
    brAdv alg hk w cfg i = brFrame alg w (cfg i).1.1 (cfg (brOth alg hk i)).1.1 := rfl

theorem brToward_mirror {a b : ℕ} (x q : Fin a × Fin b) (A : RobotAct (ℤ × ℤ)) :
    (brToward x q A).mirror = false := by
  cases A with
  | stay => rfl
  | step δ => exact TriangularOneRobot.frameFor_oriented _ _

theorem brFrame_mirror (alg : TriRobotAlgorithm) (w : TriRobotInstance)
    (x y : Fin w.a × Fin w.b) : (brFrame alg w x y).mirror = false := by
  unfold brFrame
  split_ifs <;> first
    | rfl
    | exact brToward_mirror _ _ _
    | exact TriangularOneRobot.frameFor_oriented _ _

/-- A rotation commutes with the rotations. -/
theorem br_fwd_iterate (f : TriFrame) (hf : f.mirror = false) (n : ℕ) (v : ℤ × ℤ) :
    f.fwd (triRot^[n] v) = triRot^[n] (f.fwd v) := by
  simp only [TriFrame.fwd, hf, Bool.false_eq_true, ↓reduceIte]
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

/-- An FSYNC round moves robot `i` as the engine's `move` of its computed action. -/
theorem br_step_pos (alg : TriRobotAlgorithm) (w : TriRobotInstance)
    (adv : Fin alg.program.robots → TriFrame)
    (cfg : Configuration (Assemble.GraphRobots.triSystem w.a w.b 1 (Fin alg.colours)
      alg.program.robots) (Fin alg.states)) (i : Fin alg.program.robots) :
    (step _ (alg.program.toAlgorithm w.a w.b 1) Set.univ adv cfg i).1.1 =
      (Graphs.triSystem w.a w.b 1 (Fin alg.colours) alg.program.robots).move adv
        (fun j => (cfg j).1) i
        (alg.program.compute w.a w.b (cfg i).2
          (triView w.a w.b 1 adv (fun j => (cfg j).1) i)).2.2 := by
  simp only [step, Set.mem_univ, ↓reduceIte]
  rfl

/-- Counting over two robots. -/
theorem br_card_two {k : ℕ} (i o : Fin k) (hio : i ≠ o) (hall : ∀ j, j = i ∨ j = o)
    (P : Fin k → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (if P i then 1 else 0) + (if P o then 1 else 0) := by
  have hu : (Finset.univ : Finset (Fin k)) = {i, o} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall j
  rw [Finset.card_filter, hu, Finset.sum_pair hio]

/-- The view on a complete node is the frozen view with the counts of the robots. -/
theorem br_view_eq {a b k : ℕ} {C : Type*} (ha : 1 ≤ a) (hb : 1 ≤ b) (c0 : C)
    (adv : Fin k → TriFrame) (c : Fin k → (Fin a × Fin b) × C) (hl : ∀ j, (c j).2 = c0)
    (i : Fin k) (hp : TriangularOneRobot.Complete a b 1 (c i).1) (m : ℤ × ℤ → ℕ)
    (hm : ∀ δ, (Finset.univ.filter (fun j =>
      hexNorm (triAxial (c j).1 - triAxial (c i).1) ≤ 1 ∧
        (adv i).fwd (triAxial (c j).1 - triAxial (c i).1) = δ)).card = m δ) :
    triView a b 1 adv c i = brView c0 m := by
  have hd : ∀ j, (triGraph a b).dist (c i).1 (c j).1 ≤ 1 ↔
      hexNorm (triAxial (c j).1 - triAxial (c i).1) ≤ 1 :=
    fun j => TriangularOneRobot.dist_le_iff ha hb (by norm_num) hp (c j).1
  unfold triView brView
  congr 1
  · exact TriangularOneRobot.visible_eq ha hb (by norm_num) hp (adv i)
  · funext δ
    rw [Multiset.eq_replicate]
    constructor
    · rw [Multiset.card_map, ← hm δ, Finset.filter_congr (fun j _ => and_congr_left' (hd j))]
      rfl
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
      exact hl j

/-- A robot whose frame sends its action to a neighbour `q` arrives there when the action is a
unit step, and stays otherwise. -/
theorem br_toward_move {a b k : ℕ} {C : Type*} (adv : Fin k → TriFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (q : Fin a × Fin b)
    (hq : (triGraph a b).Adj (c i).1 q) (A : RobotAct (ℤ × ℤ))
    (hadv : adv i = brToward (c i).1 q A) :
    (Graphs.triSystem a b 1 C k).move adv c i A = if brUnitStep A then q else (c i).1 := by
  cases A with
  | stay => rfl
  | step δ =>
    by_cases h : hexNorm δ = 1
    · have hu : brUnitStep (.step δ) = true := by simp [brUnitStep, h]
      rw [hu, ite_eq_left rfl]
      apply TriangularOneRobot.move_target adv c i δ q hq
      rw [hadv]
      exact TriangularOneRobot.frameFor_fwd _ _ hq h
    · have hu : brUnitStep (.step δ) = false := by simp [brUnitStep, h]
      rw [hu, ite_eq_right (by decide)]
      by_contra hne
      obtain ⟨δ', he, hn⟩ := TriangularOneRobot.move_unit adv c i _ hne
      cases he
      exact h hn

/-- A robot on a complete node whose frame names its neighbouring partner `(1, 0)` moves by the
relative rule of its action. -/
theorem br_pair_move {a b k : ℕ} {C : Type*} (adv : Fin k → TriFrame)
    (c : Fin k → (Fin a × Fin b) × C) (i : Fin k) (y : Fin a × Fin b)
    (hy : (triGraph a b).Adj (c i).1 y) (hp : TriangularOneRobot.Complete a b 1 (c i).1)
    (A : RobotAct (ℤ × ℤ))
    (hadv : adv i = TriangularOneRobot.frameFor (triAxial y - triAxial (c i).1) (1, 0)) :
    PairMove (brPairOf A) (c i).1 y ((Graphs.triSystem a b 1 C k).move adv c i A) := by
  cases A with
  | stay => rfl
  | step δ =>
    by_cases h : hexNorm δ = 1
    · have hkδ : triRot^[(Classical.choose (TriangularOneRobot.unit_eq_rot δ h)).val] (1, 0) = δ :=
        Classical.choose_spec (TriangularOneRobot.unit_eq_rot δ h)
      have hpo : brPairOf (.step δ) =
          some (Classical.choose (TriangularOneRobot.unit_eq_rot δ h)) := dite_eq_left h
      rw [hpo]
      generalize Classical.choose (TriangularOneRobot.unit_eq_rot δ h) = k6 at hkδ
      show triAxial _ = _
      have hv1 : hexNorm (triAxial y - triAxial (c i).1) = 1 := hy
      have hu1 : hexNorm (triRot^[k6.val] (triAxial y - triAxial (c i).1)) = 1 :=
        (TriFrame.hexNorm_fwd ⟨k6, false⟩ _).trans hv1
      obtain ⟨q, hq⟩ := hp _ hu1.le
      have hqa : (triGraph a b).Adj (c i).1 q := by
        show hexNorm (triAxial q - triAxial (c i).1) = 1
        rw [hq, add_sub_cancel_left]; exact hu1
      have hf : (adv i).fwd (triAxial q - triAxial (c i).1) = δ := by
        rw [hq, add_sub_cancel_left, hadv,
          br_fwd_iterate _ (TriangularOneRobot.frameFor_oriented _ _),
          TriangularOneRobot.frameFor_fwd _ _ hv1 (by decide), hkδ]
      rw [TriangularOneRobot.move_target adv c i δ q hqa hf, hq]
    · have hpo : brPairOf (.step δ) = none := dite_eq_right h
      rw [hpo]
      show _ = _
      by_contra hne
      obtain ⟨δ', he, hn⟩ := TriangularOneRobot.move_unit adv c i _ hne
      cases he
      exact h hn

/-- **One robot in one round**: its move is an abstract move of the game. -/
theorem br_robot_move (alg : TriRobotAlgorithm) (hc : alg.colours = 1) (hs : alg.states = 1)
    (w : TriRobotInstance) (adv : Fin alg.program.robots → TriFrame)
    (c : Fin alg.program.robots → (Fin w.a × Fin w.b) × Fin alg.colours)
    (i o : Fin alg.program.robots) (hio : i ≠ o) (hall : ∀ j, j = i ∨ j = o)
    (hadv : adv i = brFrame alg w (c i).1 (c o).1) (s : Fin alg.states) :
    RMove (brRules alg w) (c i).1 (c o).1
      ((Graphs.triSystem w.a w.b 1 (Fin alg.colours) alg.program.robots).move adv c i
        (alg.program.compute w.a w.b s (triView w.a w.b 1 adv c i)).2.2) := by
  have ha : 1 ≤ w.a := le_trans (by norm_num) w.ha
  have hb : 1 ≤ w.b := le_trans (by norm_num) w.hb
  have hs0 : s = alg.program.init :=
    Fin.ext (by have := s.isLt; have := alg.program.init.isLt; omega)
  have hl : ∀ j, (c j).2 = alg.program.initLight := fun j =>
    Fin.ext (by have := (c j).2.isLt; have := alg.program.initLight.isLt; omega)
  subst hs0
  have h0 : hexNorm (0 : ℤ × ℤ) = 0 := (TriangularOneRobot.hexNorm_zero_iff 0).2 rfl
  have hPi : ∀ δ, (hexNorm (triAxial (c i).1 - triAxial (c i).1) ≤ 1 ∧
      (adv i).fwd (triAxial (c i).1 - triAxial (c i).1) = δ) ↔ δ = 0 := by
    intro δ
    rw [sub_self, TriFrame.fwd_zero, h0]
    exact ⟨fun h => h.2.symm, fun h => ⟨zero_le_one, h.symm⟩⟩
  refine ⟨fun _ => TriangularOneRobot.move_cases adv c i _, ?_, ?_, ?_⟩
  · -- a tower on a complete node
    intro hd hxy
    have hcomp : TriangularOneRobot.Complete w.a w.b 1 (c i).1 := (complete_one_iff _).2 hd
    have hf : adv i = brToward (c i).1 (down (c i).1) (brAct alg w brTower) := by
      rw [hadv]; unfold brFrame; rw [ite_eq_right (by omega), ite_eq_left hxy]
    have hv : triView w.a w.b 1 adv c i = brView alg.program.initLight brTower := by
      apply br_view_eq ha hb _ adv c hl i hcomp
      intro δ
      rw [br_card_two i o hio hall]
      have hPo : (hexNorm (triAxial (c o).1 - triAxial (c i).1) ≤ 1 ∧
          (adv i).fwd (triAxial (c o).1 - triAxial (c i).1) = δ) ↔ δ = 0 := by
        rw [← hxy]; exact hPi δ
      unfold brTower
      by_cases hδ : δ = 0
      · rw [ite_eq_left ((hPi δ).2 hδ), ite_eq_left (hPo.2 hδ), ite_eq_left hδ]
      · rw [ite_eq_right (fun h => hδ ((hPi δ).1 h)), ite_eq_right (fun h => hδ (hPo.1 h)), ite_eq_right hδ]
    rw [hv]
    exact br_toward_move adv c i _ (down_spec _ hd).1 _ hf
  · -- the partner on a neighbour
    intro hd hadj
    have hcomp : TriangularOneRobot.Complete w.a w.b 1 (c i).1 := (complete_one_iff _).2 hd
    have hf : adv i = TriangularOneRobot.frameFor (triAxial (c o).1 - triAxial (c i).1) (1, 0) := by
      rw [hadv]; unfold brFrame; rw [ite_eq_right (by omega), ite_eq_right hadj.ne, ite_eq_left hadj]
    have hn1 : hexNorm (triAxial (c o).1 - triAxial (c i).1) = 1 := hadj
    have hfo : (adv i).fwd (triAxial (c o).1 - triAxial (c i).1) = (1, 0) := by
      rw [hf]; exact TriangularOneRobot.frameFor_fwd _ _ hn1 (by decide)
    have hv : triView w.a w.b 1 adv c i = brView alg.program.initLight brPair := by
      apply br_view_eq ha hb _ adv c hl i hcomp
      intro δ
      rw [br_card_two i o hio hall]
      have hPo : (hexNorm (triAxial (c o).1 - triAxial (c i).1) ≤ 1 ∧
          (adv i).fwd (triAxial (c o).1 - triAxial (c i).1) = δ) ↔ δ = (1, 0) := by
        rw [hfo, hn1]; exact ⟨fun h => h.2.symm, fun h => ⟨le_rfl, h.symm⟩⟩
      unfold brPair
      by_cases hδ : δ = 0
      · have h1 : δ ≠ (1, 0) := by rw [hδ]; decide
        rw [ite_eq_left ((hPi δ).2 hδ), ite_eq_right (fun h => h1 (hPo.1 h)), ite_eq_left hδ]
      · rw [ite_eq_right (fun h => hδ ((hPi δ).1 h)), ite_eq_right hδ]
        by_cases h1 : δ = (1, 0)
        · rw [ite_eq_left (hPo.2 h1), ite_eq_left h1]
        · rw [ite_eq_right (fun h => h1 (hPo.1 h)), ite_eq_right h1]
    rw [hv]
    exact br_pair_move adv c i (c o).1 hadj hcomp _ hf
  · -- a lone robot on a complete node
    intro hd hne hnadj
    have hcomp : TriangularOneRobot.Complete w.a w.b 1 (c i).1 := (complete_one_iff _).2 hd
    have hf : adv i = brToward (c i).1 (down (c i).1) (brAct alg w brLone) := by
      rw [hadv]; unfold brFrame; rw [ite_eq_right (by omega), ite_eq_right hne, ite_eq_right hnadj]
    have hPo : ¬ (hexNorm (triAxial (c o).1 - triAxial (c i).1) ≤ 1 ∧
        (adv i).fwd (triAxial (c o).1 - triAxial (c i).1) = (0 : ℤ × ℤ)) ∧
        ∀ δ, ¬ (hexNorm (triAxial (c o).1 - triAxial (c i).1) ≤ 1 ∧
          (adv i).fwd (triAxial (c o).1 - triAxial (c i).1) = δ) := by
      have key : ¬ hexNorm (triAxial (c o).1 - triAxial (c i).1) ≤ 1 := by
        intro h1
        rcases (show hexNorm (triAxial (c o).1 - triAxial (c i).1) = 0 ∨
            hexNorm (triAxial (c o).1 - triAxial (c i).1) = 1 by omega) with h | h
        · have := (TriangularOneRobot.hexNorm_zero_iff _).1 h
          exact hne (triAxial_injective w.a w.b (sub_eq_zero.1 this)).symm
        · exact hnadj h
      exact ⟨fun h => key h.1, fun δ h => key h.1⟩
    have hv : triView w.a w.b 1 adv c i = brView alg.program.initLight brLone := by
      apply br_view_eq ha hb _ adv c hl i hcomp
      intro δ
      rw [br_card_two i o hio hall, ite_eq_right (hPo.2 δ)]
      unfold brLone
      by_cases hδ : δ = 0
      · rw [ite_eq_left ((hPi δ).2 hδ), ite_eq_left hδ]
      · rw [ite_eq_right (fun h => hδ ((hPi δ).1 h)), ite_eq_right hδ]
    rw [hv]
    exact br_toward_move adv c i _ (down_spec _ hd).1 _ hf

/-- **One round of the run** is an abstract move of robot `i` with partner `o`. -/
theorem br_round (alg : TriRobotAlgorithm) (hk : alg.program.robots = 2) (hc : alg.colours = 1)
    (hs : alg.states = 1) (w : TriRobotInstance) (t : ℕ) (i o : Fin alg.program.robots)
    (hio : i ≠ o) (hall : ∀ j, j = i ∨ j = o) (hoth : brOth alg hk i = o) :
    RMove (brRules alg w) (brConf alg hk w t i).1.1 (brConf alg hk w t o).1.1
      (brConf alg hk w (t + 1) i).1.1 := by
  have hstep : (brConf alg hk w (t + 1) i).1.1 = _ :=
    br_step_pos alg w (brAdv alg hk w (brConf alg hk w t)) (brConf alg hk w t) i
  rw [hstep]
  exact br_robot_move alg hc hs w _ (fun j => (brConf alg hk w t j).1) i o hio hall
    (by rw [brAdv_eq, hoth]) _

/-- **The adversary of the abstract game is a run of the generated model.** -/
theorem bridge (alg : TriRobotAlgorithm) (hk : alg.program.robots = 2) (hc : alg.colours = 1)
    (hs : alg.states = 1) (w : TriRobotInstance) :
    ∃ R : Rules, ∃ e : TriRobotProgram.Run alg.program w.a w.b w.ha w.hb
        parts_triangular_fsync_perpetual.visibility.range,
      e.conf 0 = initialConfiguration
        (Assemble.GraphRobots.triSystem w.a w.b parts_triangular_fsync_perpetual.visibility.range (Fin alg.colours)
          alg.program.robots)
        (alg.program.toAlgorithm w.a w.b parts_triangular_fsync_perpetual.visibility.range)
        (parts_triangular_fsync_perpetual.start.pick (alg.program.initPos w.a w.b w.ha w.hb)
          (w.start alg.program.robots)) ∧
      Assumptions.Model.Topology.Triangular.env parts_triangular_fsync_perpetual e ∧
      parts_triangular_fsync_perpetual.scheduler.run e ∧
      ∀ t, AStep R ((e.conf t ⟨0, by omega⟩).1.1, (e.conf t ⟨1, by omega⟩).1.1)
        ((e.conf (t + 1) ⟨0, by omega⟩).1.1, (e.conf (t + 1) ⟨1, by omega⟩).1.1) := by
  let e : TriRobotProgram.Run alg.program w.a w.b w.ha w.hb
      parts_triangular_fsync_perpetual.visibility.range :=
    { conf := brConf alg hk w
      sched := fun _ => Set.univ
      adv := fun t => brAdv alg hk w (brConf alg hk w t) }
  have hfol : ∀ t i, e.FollowsStep t i := fun _ _ => rfl
  have hor : ∀ t i, (e.adv t i).mirror = false := fun _ _ => brFrame_mirror _ _ _ _
  let i0 : Fin alg.program.robots := ⟨0, by omega⟩
  let i1 : Fin alg.program.robots := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)
  have hall : ∀ j, j = i0 ∨ j = i1 := by
    intro j
    rcases j with ⟨v, hv⟩
    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨brRules alg w, e, rfl, ?_, fun _ => rfl, ?_⟩
  · exact ⟨fun _ _ h => False.elim h, trivial, hfol, trivial, trivial, trivial,
      fun _ t i => (hor t i).trans (hor 0 i).symm⟩
  · intro t
    exact ⟨br_round alg hk hc hs w t i0 i1 h01 hall (Fin.ext rfl),
      br_round alg hk hc hs w t i1 i0 h01.symm (fun j => (hall j).symm) (Fin.ext rfl)⟩

end MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOne
