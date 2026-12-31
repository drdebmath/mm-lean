module

public import MobilityMatters.Assemble.LuminousGridPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.GeneratedGrid

@[expose] public section

/-!
# Luminous grid exploration with stop: one robot does not suffice (6 Nov 2026)

Two rows of the family `exploration-luminous` [Bramas2023Chirality], both of the shape
`QuestionOn M (fun _ => True) (Bound.atMost 1) …`: no algorithm with at most one robot explores
every grid and terminates.

* `obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0` (FSYNC, chirality, `φ = 1`,
  `model_grid_fsync_stop_chirality`).  On the `4 × 4` grid the adversary keeps a lone interior
  robot in its row pair `{(r,1), (r,2)}`, `r ∈ {1, 2}`: a lone interior robot sees four empty
  neighbours, so every rotation realises its view, and the adversary picks the rotation that
  turns the robot's move east on `(r,1)` and west on `(r,2)`.  Whichever of `(1,1)`, `(2,1)` is
  visited first traps the robot in its row, so the other is never visited.  (The `3 × 4` grid of
  the perpetual theorem `one_robot_fails_C` has a single interior pair, which a terminating
  robot can visit last.)
* `obligation_lb_Bramas2023Chirality_grid_fsync_stop_phi2_0` (FSYNC, no chirality, `φ = 2`,
  `model_grid_fsync_stop_phi2`).  The same adversary on the `6 × 6` grid: a robot in the core
  `{2,3}²` sees no wall and no robot at distance two, so every one of the eight symmetries
  realises its view (`ok2_of_free`).

This is the argument of Theorem 1 of [Bramas2023Chirality], which the survey applies to
terminating exploration [Nagahama2022Grid].

Non-vacuity: `GeneratedGrid.result_chirality` and `GeneratedGrid.result_phi2` (three robots with
two colours explore every admitted grid and stop) give `QuestionOn.Met` for both models
(`…_chirality_0_met`, `…_phi2_0_met`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridStopOneRobot

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot syms nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid
  (GCell GView GBot GConfig countG contentG nbhdG GridAlgo StartOnGrid GridWorld)
open MobilityMatters.Assemble.LuminousGridVariants
open MobilityMatters.Assemble.LuminousGridPerpetual
open MobilityMatters.Survey.ExplorationLuminous.Models

/-! ## FSYNC, chirality, `φ = 1` -/

namespace Chirality

/-- The interior nodes of the `4 × 4` grid, as row pairs. -/
def inRow (r : ℕ) (p : ℕ × ℕ) : Prop := p = (r, 1) ∨ p = (r, 2)

/-- The adversary of one robot on the `4 × 4` grid: in the interior, keep it in its row pair. -/
def stratC (alg : GridAlgo) :
    ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir := fun _ c i =>
  if (c i).pos = (1, 1) ∨ (c i).pos = (2, 1) then frameFor (alg.rule (viewR 4 4 c i)).2 1
  else if (c i).pos = (1, 2) ∨ (c i).pos = (2, 2) then frameFor (alg.rule (viewR 4 4 c i)).2 3
  else canonFrameR (nbhdG 4 4 c (c i).pos)

lemma stratC_ok (alg : GridAlgo) (h1 : alg.robots ≤ 1) :
    ∀ t c i, OkC 4 4 c i (stratC alg t c i) := by
  intro t c i
  have hlone : ∀ p, (c i).pos = p → (∀ d, ∃ q, nbrPos 4 4 p d = some q ∧ q ≠ p) →
      nbhdG 4 4 c p = fun _ => emptyG alg.colours := by
    intro p hp hin
    apply nbhdG_lone
    intro d
    obtain ⟨q, hq, hne⟩ := hin d
    refine ⟨q, hq, fun j hj => hne ?_⟩
    rw [← hj, one_robot_eq h1 j i, hp]
  unfold stratC
  split_ifs with ha hb
  · refine okC_of_const 4 4 c i _ (frameFor_mem _ _) _ (hlone _ rfl ?_)
    rcases ha with h | h <;> rw [h] <;> decide
  · refine okC_of_const 4 4 c i _ (frameFor_mem _ _) _ (hlone _ rfl ?_)
    rcases hb with h | h <;> rw [h] <;> decide
  · exact canonFrameR_ok 4 4 c i

lemma stratC_row (alg : GridAlgo) (i : Fin alg.robots) (t r : ℕ) (hr : r = 1 ∨ r = 2)
    (h : inRow r (srunC alg 4 4 (stratC alg) t i).pos) :
    inRow r (srunC alg 4 4 (stratC alg) (t + 1) i).pos := by
  set c := srunC alg 4 4 (stratC alg) t with hc
  show inRow r (moveG 4 4 (c i).pos (alg.rule (viewR 4 4 c i)) (stratC alg t c i)).pos
  rcases h with h | h
  · have hS : stratC alg t c i = frameFor (alg.rule (viewR 4 4 c i)).2 1 := by
      simp only [stratC, h]; rcases hr with rfl | rfl <;> simp
    rw [hS, h]
    rcases move_from 4 4 (r, 1) (r, 2) 1 (by rcases hr with rfl | rfl <;> decide) _ with e | e
    · exact Or.inl e
    · exact Or.inr e
  · have hS : stratC alg t c i = frameFor (alg.rule (viewR 4 4 c i)).2 3 := by
      simp only [stratC, h]; rcases hr with rfl | rfl <;> simp
    rw [hS, h]
    rcases move_from 4 4 (r, 2) (r, 1) 3 (by rcases hr with rfl | rfl <;> decide) _ with e | e
    · exact Or.inr e
    · exact Or.inl e

lemma stratC_stay (alg : GridAlgo) (i : Fin alg.robots) (t0 r : ℕ) (hr : r = 1 ∨ r = 2)
    (h : inRow r (srunC alg 4 4 (stratC alg) t0 i).pos) :
    ∀ s, inRow r (srunC alg 4 4 (stratC alg) (t0 + s) i).pos := by
  intro s
  induction s with
  | zero => exact h
  | succ s ih => exact stratC_row alg i (t0 + s) r hr ih

/-- **One robot does not explore the `4 × 4` grid and terminate** (FSYNC, chirality, `φ = 1`). -/
theorem one_robot_not_stop_C (alg : GridAlgo) (h1 : alg.robots ≤ 1) : ¬ SolvesC alg 4 4 := by
  rintro ⟨-, hall⟩
  obtain ⟨T, -, hvis⟩ := hall _ (admissible_srunC alg 4 4 (stratC alg) (stratC_ok alg h1))
  set R := srunC alg 4 4 (stratC alg) with hR
  have hmem : ∀ u ∈ allNodes 4 4, ∃ t i, (R t i).pos = u := by
    intro u hu
    have := hvis hu
    simp only [visitedC, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_range] at this
    obtain ⟨t, -, i, hi⟩ := this
    rw [show runC alg 4 4 _ = R from funext (runC_srun alg 4 4 (stratC alg))] at hi
    exact ⟨t, i, hi⟩
  obtain ⟨ta, ia, ha⟩ := hmem (1, 1) (by decide)
  obtain ⟨tb, ib, hb⟩ := hmem (2, 1) (by decide)
  rw [one_robot_eq h1 ib ia] at hb
  rcases le_total ta tb with hab | hab
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hab
    have := stratC_stay alg ia ta 1 (Or.inl rfl) (Or.inl ha) s
    rw [hb] at this
    rcases this with e | e <;> simp at e
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hab
    have := stratC_stay alg ia tb 2 (Or.inr rfl) (Or.inl hb) s
    rw [ha] at this
    rcases this with e | e <;> simp at e

def w44 : GridWorld := ⟨(4, 4), Or.inl ⟨by norm_num, by norm_num⟩⟩

theorem obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0 :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0
      model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have h1 : (alg : GridAlgo).robots ≤ 1 := ha w44
  exact one_robot_not_stop_C alg h1 (hall w44 trivial trivial)

/-- **Non-vacuity**: three robots with two colours meet the goal on an admitted grid. -/
theorem obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0_met :
    QuestionOn.Met model_grid_fsync_stop_chirality (fun _ => True) := by
  obtain ⟨alg, -, -, -, -, ⟨w, hw⟩, hall⟩ :=
    MobilityMatters.Survey.ExplorationLuminous.GeneratedGrid.result_chirality
  exact ⟨alg, w, hw, trivial, hall w hw⟩

end Chirality

/-! ## FSYNC, no chirality, `φ = 2` -/

namespace Phi2

/-- The execution of a `φ = 2` algorithm under a strategy. -/
def srun2 (alg : GridAlgo2) (m n : ℕ)
    (S : ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir) :
    ℕ → GConfig alg.colours alg.robots
  | 0 => alg.start m n
  | t + 1 => step2G alg m n (S t (srun2 alg m n S t)) (srun2 alg m n S t)

lemma run2G_srun (alg : GridAlgo2) (m n : ℕ)
    (S : ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir) :
    ∀ t, run2G alg m n (fun t => S t (srun2 alg m n S t)) t = srun2 alg m n S t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show step2G alg m n _ (run2G alg m n _ t) = _
    rw [ih]; rfl

def Ok2 {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) (ρ : Dir → Dir) : Prop :=
  ρ ∈ syms ∧ ∀ o ∈ offs, nbhd2G m n c (c i).pos (hat ρ o) = canon2 (nbhd2G m n c (c i).pos) o

lemma admissible_srun2 (alg : GridAlgo2) (m n : ℕ)
    (S : ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir)
    (hS : ∀ t c i, Ok2 m n c i (S t c i)) :
    Admissible2G alg m n (fun t => S t (srun2 alg m n S t)) := by
  intro t i
  rw [run2G_srun]
  exact hS t _ i

lemma canon_ok2 {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) :
    Ok2 m n c i (canonFrame2 (nbhd2G m n c (c i).pos)) :=
  ⟨(canonFrame2_spec _).1, fun o _ => (canonFrame2_spec _).2 o⟩

/-- A lone robot that sees no wall at distance two: every symmetry realises its view. -/
lemma ok2_of_free {k r : ℕ} (m n : ℕ) (c : GConfig k r) (i : Fin r) (ρ : Dir → Dir)
    (hρ : ρ ∈ syms)
    (hfree : ∀ o ∈ offs, cellAt m n c (((c i).pos.1 : ℤ) + o.1) (((c i).pos.2 : ℤ) + o.2) =
      emptyG k) : Ok2 m n c i ρ := by
  refine ⟨hρ, fun o ho => ?_⟩
  set V := nbhd2G m n c (c i).pos
  have hV : ∀ o ∈ offs, V o = emptyG k := fun o ho => by
    simp only [V, nbhd2G, ho, ite_true]; exact hfree o ho
  obtain ⟨hg, hg'⟩ := canonFrame2_spec V
  rw [← hg' o, hV _ (hat_offs _ hρ o ho), hV _ (hat_offs _ hg o ho)]

def inRow (r : ℕ) (p : ℕ × ℕ) : Prop := p = (r, 2) ∨ p = (r, 3)

/-- The adversary of one robot on the `6 × 6` grid: in the core, keep it in its row pair. -/
def strat2 (alg : GridAlgo2) :
    ℕ → GConfig alg.colours alg.robots → Fin alg.robots → Dir → Dir := fun _ c i =>
  if (c i).pos = (2, 2) ∨ (c i).pos = (3, 2) then frameFor (alg.rule (view2 6 6 c i)).2 1
  else if (c i).pos = (2, 3) ∨ (c i).pos = (3, 3) then frameFor (alg.rule (view2 6 6 c i)).2 3
  else canonFrame2 (nbhd2G 6 6 c (c i).pos)

lemma core66 : ∀ p ∈ ({(2, 2), (2, 3), (3, 2), (3, 3)} : Finset (ℕ × ℕ)), ∀ o ∈ offs,
    (0 ≤ (p.1 : ℤ) + o.1 ∧ (p.1 : ℤ) + o.1 < (6 : ℕ) ∧ 0 ≤ (p.2 : ℤ) + o.2 ∧
      (p.2 : ℤ) + o.2 < (6 : ℕ)) ∧ ((((p.1 : ℤ) + o.1).toNat, ((p.2 : ℤ) + o.2).toNat) ≠ p) := by
  decide

lemma strat2_ok (alg : GridAlgo2) (h1 : alg.robots ≤ 1) :
    ∀ t c i, Ok2 6 6 c i (strat2 alg t c i) := by
  intro t c i
  have hcore : (c i).pos ∈ ({(2, 2), (2, 3), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) →
      ∀ ρ ∈ syms, Ok2 6 6 c i ρ := by
    intro hp ρ hρ
    refine ok2_of_free 6 6 c i ρ hρ ?_
    intro o ho
    obtain ⟨hin, hne⟩ := core66 _ hp o ho
    refine cellAt_empty 6 6 c _ _ hin (fun j hj => hne ?_)
    have e := hj
    rw [one_robot_eq h1 j i] at e
    exact e.symm
  unfold strat2
  split_ifs with ha hb
  · exact hcore (by rcases ha with h | h <;> rw [h] <;> decide) _ (rots_sub _ (frameFor_mem _ _))
  · exact hcore (by rcases hb with h | h <;> rw [h] <;> decide) _ (rots_sub _ (frameFor_mem _ _))
  · exact canon_ok2 6 6 c i

lemma strat2_row (alg : GridAlgo2) (i : Fin alg.robots) (t r : ℕ) (hr : r = 2 ∨ r = 3)
    (h : inRow r (srun2 alg 6 6 (strat2 alg) t i).pos) :
    inRow r (srun2 alg 6 6 (strat2 alg) (t + 1) i).pos := by
  set c := srun2 alg 6 6 (strat2 alg) t with hc
  show inRow r (moveG 6 6 (c i).pos (alg.rule (view2 6 6 c i)) (strat2 alg t c i)).pos
  rcases h with h | h
  · have hS : strat2 alg t c i = frameFor (alg.rule (view2 6 6 c i)).2 1 := by
      simp only [strat2, h]; rcases hr with rfl | rfl <;> simp
    rw [hS, h]
    rcases move_from 6 6 (r, 2) (r, 3) 1 (by rcases hr with rfl | rfl <;> decide) _ with e | e
    · exact Or.inl e
    · exact Or.inr e
  · have hS : strat2 alg t c i = frameFor (alg.rule (view2 6 6 c i)).2 3 := by
      simp only [strat2, h]; rcases hr with rfl | rfl <;> simp
    rw [hS, h]
    rcases move_from 6 6 (r, 3) (r, 2) 3 (by rcases hr with rfl | rfl <;> decide) _ with e | e
    · exact Or.inr e
    · exact Or.inl e

lemma strat2_stay (alg : GridAlgo2) (i : Fin alg.robots) (t0 r : ℕ) (hr : r = 2 ∨ r = 3)
    (h : inRow r (srun2 alg 6 6 (strat2 alg) t0 i).pos) :
    ∀ s, inRow r (srun2 alg 6 6 (strat2 alg) (t0 + s) i).pos := by
  intro s
  induction s with
  | zero => exact h
  | succ s ih => exact strat2_row alg i (t0 + s) r hr ih

/-- **One robot does not explore the `6 × 6` grid and terminate** (FSYNC, `φ = 2`, no
chirality). -/
theorem one_robot_not_stop_2 (alg : GridAlgo2) (h1 : alg.robots ≤ 1) : ¬ Solves2G alg 6 6 := by
  rintro ⟨-, hall⟩
  obtain ⟨T, -, hvis⟩ := hall _ (admissible_srun2 alg 6 6 (strat2 alg) (strat2_ok alg h1))
  set R := srun2 alg 6 6 (strat2 alg) with hR
  have hmem : ∀ u ∈ allNodes 6 6, ∃ t i, (R t i).pos = u := by
    intro u hu
    have := hvis hu
    simp only [visited2G, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_range] at this
    obtain ⟨t, -, i, hi⟩ := this
    rw [show run2G alg 6 6 _ = R from funext (run2G_srun alg 6 6 (strat2 alg))] at hi
    exact ⟨t, i, hi⟩
  obtain ⟨ta, ia, ha⟩ := hmem (2, 2) (by decide)
  obtain ⟨tb, ib, hb⟩ := hmem (3, 2) (by decide)
  rw [one_robot_eq h1 ib ia] at hb
  rcases le_total ta tb with hab | hab
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hab
    have := strat2_stay alg ia ta 2 (Or.inl rfl) (Or.inl ha) s
    rw [hb] at this
    rcases this with e | e <;> simp at e
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hab
    have := strat2_stay alg ia tb 3 (Or.inr rfl) (Or.inl hb) s
    rw [ha] at this
    rcases this with e | e <;> simp at e

def w66 : GridWorld := ⟨(6, 6), Or.inl ⟨by norm_num, by norm_num⟩⟩

theorem obligation_lb_Bramas2023Chirality_grid_fsync_stop_phi2_0 :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_phi2_0
      model_grid_fsync_stop_phi2 model_grid_fsync_stop_phi2_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have h1 : (alg : GridAlgo2).robots ≤ 1 := ha w66
  exact one_robot_not_stop_2 alg h1 (hall w66 trivial trivial)

/-- **Non-vacuity**: three robots with two colours meet the goal on an admitted grid. -/
theorem obligation_lb_Bramas2023Chirality_grid_fsync_stop_phi2_0_met :
    QuestionOn.Met model_grid_fsync_stop_phi2 (fun _ => True) := by
  obtain ⟨alg, -, -, -, -, ⟨w, hw⟩, hall⟩ :=
    MobilityMatters.Survey.ExplorationLuminous.GeneratedGrid.result_phi2
  exact ⟨alg, w, hw, trivial, hall w hw⟩

end Phi2

#print axioms Chirality.obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0
#print axioms Chirality.obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_0_met
#print axioms Phi2.obligation_lb_Bramas2023Chirality_grid_fsync_stop_phi2_0
#print axioms Phi2.obligation_lb_Bramas2023Chirality_grid_fsync_stop_phi2_0_met

end MobilityMatters.Survey.ExplorationLuminous.GridStopOneRobot
