module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClasses

@[expose] public section

/-!
# Mamino square plans: Flowing priorities

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §4, Flowing, p. 4 | `flowing_plan_exists` | PROVED |

Its conclusion is the corresponding plan of `AsyncSquarePlans.lean`, unfolded; that file imports this one.
In a square labelling a robot is `Finished` exactly when it is at its vertex target, so not all
four robots are finished (otherwise the diagonals would be perpendicular).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePlans

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses

/-- The cross product in the frame of a direction `W`. -/
theorem flowing_frame_cross (W u v : P) :
    sqDot W W * sqCross u v =
      sqDot u W * sqDot v (quarterTurn W) - sqDot u (quarterTurn W) * sqDot v W := by
  unfold sqCross
  simp only [dot_eq, qt0, qt1]
  ring

/-- The dot product in the frame of a direction `W`. -/
theorem flowing_frame_dot (W u v : P) :
    sqDot W W * sqDot u v =
      sqDot u W * sqDot v W + sqDot u (quarterTurn W) * sqDot v (quarterTurn W) := by
  simp only [dot_eq, qt0, qt1]
  ring

/-- In a square labelling the four robots are not all finished. -/
theorem flowing_not_all_finished {x : Config 4} (hs : SquareLabelling x)
    (h0 : Finished x 0) (h1 : Finished x 1) (h2 : Finished x 2) (h3 : Finished x 3) :
    False := by
  have hW := W_ne hs
  have hWW : 0 < sqDot (W x) (W x) := dot_self_pos hW
  obtain ⟨c1, c2, v01, v02, v11, v12, v21, v22, v31, v32⟩ := vt_dots hW
  have hb := b02_ne hs
  have ha : sqDot (x 1) (W x) - sqDot (x 3) (W x) ≠ 0 := by
    rw [a13_eq]; exact hs.2
  have key : ∀ i : Fin 4, Finished x i →
      sqDot (x i - targetCentre x) (W x) *
          sqDot (vertexTarget x i - targetCentre x) (quarterTurn (W x)) -
        sqDot (x i - targetCentre x) (quarterTurn (W x)) *
          sqDot (vertexTarget x i - targetCentre x) (W x) = 0 := by
    intro i hi
    rw [← flowing_frame_cross]
    unfold Finished signedDistance at hi
    rw [hi, mul_zero]
  have e0 := key 0 h0
  have e1 := key 1 h1
  have e2 := key 2 h2
  have e3 := key 3 h3
  have hd := flowing_frame_dot (W x) (x 2 - x 0) (x 3 - x 1)
  simp only [dot_sub, c1, c2, v01, v02, v11, v12, v21, v22, v31, v32] at e0 e1 e2 e3 hd
  set a0 := sqDot (x 0) (W x)
  set a1 := sqDot (x 1) (W x)
  set a2 := sqDot (x 2) (W x)
  set a3 := sqDot (x 3) (W x)
  set b0 := sqDot (x 0) (quarterTurn (W x))
  set b1 := sqDot (x 1) (quarterTurn (W x))
  set b2 := sqDot (x 2) (quarterTurn (W x))
  set b3 := sqDot (x 3) (quarterTurn (W x))
  have f0 : (a0 - (a1 + a3) / 2) * (b0 - b2) = 0 := by linear_combination 2 * e0
  have f1 : (b1 - (b0 + b2) / 2) * (a1 - a3) = 0 := by linear_combination -2 * e1
  have f2 : (a2 - (a1 + a3) / 2) * (b0 - b2) = 0 := by linear_combination -2 * e2
  have f3 : (b3 - (b0 + b2) / 2) * (a1 - a3) = 0 := by linear_combination 2 * e3
  have g0 := (mul_eq_zero.1 f0).resolve_right hb
  have g1 := (mul_eq_zero.1 f1).resolve_right ha
  have g2 := (mul_eq_zero.1 f2).resolve_right hb
  have g3 := (mul_eq_zero.1 f3).resolve_right ha
  have hz : sqDot (W x) (W x) * sqDot (x 2 - x 0) (x 3 - x 1) = 0 := by
    rw [dot_sub]
    linear_combination hd + (a3 - a1) * (g2 - g0) + (b2 - b0) * (g3 - g1)
  exact hs.2 ((mul_eq_zero.1 hz).resolve_left hWW.ne')

open Classical in
theorem flowing_plan_exists {x : Config 4} (hx : Function.Injective x)
    (h : LabelledClass 6 x) :
    ∃ d : Config 4,
      if (Finished x 0 ∧ Finished x 2) ∨ (Finished x 1 ∧ Finished x 3) then
        ∃ i : Fin 4, ¬ Finished x i ∧
          (∀ k, ¬ Finished x k →
            dist (x i) (vertexTarget x i) ≤ dist (x k) (vertexTarget x k)) ∧
          (d i = vertexTarget x i ∧ ∀ j ≠ i, d j = x j)
      else if Finished x 0 then (d 2 = vertexTarget x 2 ∧ ∀ j ≠ 2, d j = x j)
      else if Finished x 1 then (d 3 = vertexTarget x 3 ∧ ∀ j ≠ 3, d j = x j)
      else (d 2 = vertexTarget x 2 ∧ d 3 = vertexTarget x 3 ∧
        ∀ k, k ≠ 2 → k ≠ 3 → d k = x k) := by
  have _hx := hx
  have hs : SquareLabelling x := h.1
  by_cases hc : (Finished x 0 ∧ Finished x 2) ∨ (Finished x 1 ∧ Finished x 3)
  · have hne : (Finset.univ.filter fun k : Fin 4 => ¬ Finished x k).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hn
      exact flowing_not_all_finished hs (not_not.1 (hn (Finset.mem_univ 0)))
        (not_not.1 (hn (Finset.mem_univ 1))) (not_not.1 (hn (Finset.mem_univ 2)))
        (not_not.1 (hn (Finset.mem_univ 3)))
    obtain ⟨i, hi, hmin⟩ :=
      Finset.exists_min_image _ (fun k => dist (x k) (vertexTarget x k)) hne
    refine ⟨Function.update x i (vertexTarget x i), ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact ⟨i, (Finset.mem_filter.1 hi).2,
      fun k hk => hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩),
      by simp, fun j hj => by simp [hj]⟩
  · by_cases h0 : Finished x 0
    · refine ⟨Function.update x 2 (vertexTarget x 2), ?_⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_left_of_eq_true _ _ (eq_true h0)]
      exact ⟨by simp, fun j hj => by simp [hj]⟩
    · by_cases h1 : Finished x 1
      · refine ⟨Function.update x 3 (vertexTarget x 3), ?_⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_left_of_eq_true _ _ (eq_true h1)]
        exact ⟨by simp, fun j hj => by simp [hj]⟩
      · refine ⟨Function.update (Function.update x 2 (vertexTarget x 2)) 3
          (vertexTarget x 3), ?_⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
        exact ⟨by simp, by simp,
          fun k hk2 hk3 => by simp [hk2, hk3]⟩

end MobilityMatters.Survey.UniformCircleFormation.SquarePlans
