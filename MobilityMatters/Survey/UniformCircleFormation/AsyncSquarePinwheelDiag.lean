module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClasses

@[expose] public section

/-!
# Mamino Pinwheel: the diagonals have different lengths

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §4 p. 4, Lemmas 4–7 pp. 5–6 | `pinwheel_diag_ne` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePlans

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses

/-- Lagrange-type identity in the frame given by `w` and its quarter turn: for any `w` and `u`, the product of the squared norms `|w|² |u|²` equals the sum of the squares of the components of `u` along `w` and along `quarterTurn w`. -/
private theorem pinwheel_diag_frame_norm (w u : P) :
    sqDot w w * sqDot u u =
      sqDot u w ^ 2 + sqDot u (quarterTurn w) ^ 2 := by
  simp only [dot_eq, qt0, qt1]
  ring

/-- Real-number lemma: if `d² = e²`, `h ≠ 0` and `(d·h)(e·h) ≥ 0`, then `d = e`. The case `e = -d` forces `d·h = 0`, hence `d = 0 = e`. -/
private theorem pinwheel_diag_eq_of_scaled_product {d e h : ℝ} (hh : h ≠ 0)
    (hsq : d ^ 2 = e ^ 2) (hprod : 0 ≤ (d * h) * (e * h)) : d = e := by
  have hfactor : (d - e) * (d + e) = 0 := by
    calc
      (d - e) * (d + e) = d ^ 2 - e ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  rcases mul_eq_zero.mp hfactor with hdiff | hsum
  · exact sub_eq_zero.mp hdiff
  · have he : e = -d := by linarith only [hsum]
    have hneg : (d * h) * (e * h) = -((d * h) ^ 2) := by
      rw [he]
      ring
    rw [hneg] at hprod
    have hz : (d * h) ^ 2 = 0 :=
      le_antisymm (neg_nonneg.mp hprod) (sq_nonneg _)
    have hm : (d * h) * (d * h) = 0 := by
      simpa only [pow_two] using hz
    have hd : d * h = 0 := (mul_eq_zero.mp hm).elim id id
    have hd0 : d = 0 := (mul_eq_zero.mp hd).resolve_right hh
    linarith only [he, hd0]

/-- In a Pinwheel (class 4) labelling the two diagonals have different lengths. -/
theorem pinwheel_diag_ne {y : Config 4} (hy : LabelledClass 4 y) :
    dist (y 0) (y 2) ≠ dist (y 1) (y 3) := by
  change SquareLabelling y ∧ (∀ i j, Concordant y i j) at hy
  obtain ⟨hlab, hcon⟩ := hy
  intro hdist
  let w := W y
  let a (i : Fin 4) := sqDot (y i) w
  let b (i : Fin 4) := sqDot (y i) (quarterTurn w)
  let A := (a 1 + a 3) / 2
  let B := (b 0 + b 2) / 2
  let N := sqDot w w
  let s (i : Fin 4) := signedDistance y i
  have hw : W y ≠ 0 := W_ne hlab
  have hN : 0 < N := dot_self_pos hw
  have hbne : b 0 - b 2 ≠ 0 := b02_ne hlab
  obtain ⟨hcA, hcB, ht0A, ht0B, ht1A, ht1B, ht2A, ht2B, _⟩ := vt_dots hw
  change sqDot (targetCentre y) w = A at hcA
  change sqDot (targetCentre y) (quarterTurn w) = B at hcB
  change sqDot (vertexTarget y 0) w = A at ht0A
  change sqDot (vertexTarget y 0) (quarterTurn w) = b 0 at ht0B
  change sqDot (vertexTarget y 1) w = a 1 at ht1A
  change sqDot (vertexTarget y 1) (quarterTurn w) = B at ht1B
  change sqDot (vertexTarget y 2) w = A at ht2A
  change sqDot (vertexTarget y 2) (quarterTurn w) = b 2 at ht2B
  have hmid := (cyc_centre_mid hlab).2
  have ht3A : sqDot (vertexTarget y 3) w = a 3 := by
    have hm : sqDot (targetCentre y) w =
        sqDot (midpoint ℝ (vertexTarget y 1) (vertexTarget y 3)) w :=
      congrArg (fun z : P => sqDot z w) hmid
    rw [hcA, dot_mid, ht1A] at hm
    change (a 1 + a 3) / 2 = (a 1 + sqDot (vertexTarget y 3) w) / 2 at hm
    linarith only [hm]
  have ht3B : sqDot (vertexTarget y 3) (quarterTurn w) = B := by
    have hm : sqDot (targetCentre y) (quarterTurn w) =
        sqDot (midpoint ℝ (vertexTarget y 1) (vertexTarget y 3)) (quarterTurn w) :=
      congrArg (fun z : P => sqDot z (quarterTurn w)) hmid
    rw [hcB, dot_mid, ht1B] at hm
    linarith only [hm]
  have hspin (i : Fin 4) :
      N * s i =
        (a i - A) * (sqDot (vertexTarget y i) (quarterTurn w) - B) -
        (b i - B) * (sqDot (vertexTarget y i) w - A) := by
    simpa only [N, s, signedDistance, a, b, dot_sub, hcA, hcB] using
      cyc_cross_frame (y i - targetCentre y) (vertexTarget y i - targetCentre y) w
  have heven : 2 * (N * (s 0 + s 2)) = (a 0 - a 2) * (b 0 - b 2) := by
    rw [mul_add N, hspin 0, hspin 2, ht0A, ht0B, ht2A, ht2B]
    dsimp only [B]
    ring
  have hodd : 2 * (N * (s 1 + s 3)) = (b 1 - b 3) * (-(a 1 - a 3)) := by
    rw [mul_add N, hspin 1, hspin 3, ht1A, ht1B, ht3A, ht3B]
    dsimp only [A]
    ring
  change (∀ i j : Fin 4, 0 ≤ s i * s j) at hcon
  have hsum : 0 ≤ (s 0 + s 2) * (s 1 + s 3) := by
    rw [add_mul, mul_add (s 0), mul_add (s 2)]
    exact add_nonneg (add_nonneg (hcon 0 1) (hcon 0 3))
      (add_nonneg (hcon 2 1) (hcon 2 3))
  have hprod : 0 ≤ ((a 0 - a 2) * (b 0 - b 2)) *
      ((b 1 - b 3) * (-(a 1 - a 3))) := by
    rw [← heven, ← hodd]
    calc
      0 ≤ (2 * N) ^ 2 * ((s 0 + s 2) * (s 1 + s 3)) :=
        mul_nonneg (sq_nonneg _) hsum
      _ = _ := by ring
  have hdot : sqDot (y 0 - y 2) (y 0 - y 2) =
      sqDot (y 1 - y 3) (y 1 - y 3) := by
    simpa only [sqDot, real_inner_self_eq_norm_sq, dist_eq_norm] using
      congrArg (fun r : ℝ => r ^ 2) hdist
  have hframe : (a 0 - a 2) ^ 2 + (b 0 - b 2) ^ 2 =
      (a 1 - a 3) ^ 2 + (b 1 - b 3) ^ 2 := by
    calc
      (a 0 - a 2) ^ 2 + (b 0 - b 2) ^ 2 =
          sqDot w w * sqDot (y 0 - y 2) (y 0 - y 2) := by
        simpa only [a, b, dot_sub] using
          (pinwheel_diag_frame_norm w (y 0 - y 2)).symm
      _ = sqDot w w * sqDot (y 1 - y 3) (y 1 - y 3) := by rw [hdot]
      _ = _ := by
        simpa only [a, b, dot_sub] using pinwheel_diag_frame_norm w (y 1 - y 3)
  by_cases hp : Pos y
  · obtain ⟨hstep, hnorm⟩ := rel_pos hp
    change b 0 - b 2 = -(a 1 - a 3) at hstep
    change N = (a 0 - a 2) - (b 1 - b 3) at hnorm
    have hstepSq : (b 0 - b 2) ^ 2 = (a 1 - a 3) ^ 2 := by
      rw [hstep] <;> ring
    have hsq : (a 0 - a 2) ^ 2 = (b 1 - b 3) ^ 2 := by
      nlinarith only [hframe, hstepSq]
    rw [← hstep] at hprod
    have heq := pinwheel_diag_eq_of_scaled_product hbne hsq hprod
    linarith only [hN, hnorm, heq]
  · obtain ⟨hstep, hnorm⟩ := rel_npos hp
    change b 0 - b 2 = a 1 - a 3 at hstep
    change N = (a 0 - a 2) + (b 1 - b 3) at hnorm
    rw [← hstep] at hframe hprod
    have hsq : (a 0 - a 2) ^ 2 = (-(b 1 - b 3)) ^ 2 := by
      nlinarith only [hframe]
    have hprod' : 0 ≤ ((a 0 - a 2) * (b 0 - b 2)) *
        ((-(b 1 - b 3)) * (b 0 - b 2)) := by
      simpa only [neg_mul, mul_neg] using hprod
    have heq := pinwheel_diag_eq_of_scaled_product hbne hsq hprod'
    linarith only [hN, hnorm, heq]

end MobilityMatters.Survey.UniformCircleFormation.SquarePlans
