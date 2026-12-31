module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClasses
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The Thin Hexagon exit configuration is Scissors

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square Theorem 8 proof, p. 6 (the Thin Hexagon to Scissors anomaly) | `thin_exit_class` | PROVED |

Two robots on adjacent beacons of the thin hexagon with main diagonal `a b` form an isosceles
trapezoid. A similarity frame (`tFrame`, reflected when the beacons lie below `a b`) sends it to
`xq = ((0,0), (1,0), (c,s), (1-c,s))` with `c = thinCos`, `s = thinSin`, and `classOf_frame`
reduces the claim to `classOf xq = 5`. The constants are bounded by `Real.cos_bound`,
`Real.sin_lt` and `Real.sin_gt_sub_cube` (`cs_bounds`). Under `classOf`'s priority:
class 1 fails because no pair of diagonals is perpendicular; class 2 fails because only the
labellings with main diagonal `a b` keep the other robots in the hexagon, and these are the
excluded adjacent-beacon labellings; class 3 fails because each robot is separated from the
triangle of the others by a line; class 4 fails because the signed distances of the cyclic
labelling `yq` have both signs and are only permuted by every square labelling (`sd_perm`);
class 5 holds for the labelling `(b, B₂, B₁, a)`, where the Corollary 3 sign test
(`cyc_conv_sign`, `cyc_conv_t`) rules out convergence of both pairs.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquareThinExit

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses

/-- Bounds for the normalised thin-hexagon constants `thinCos` and `thinSin`: `0.225 < thinCos ≤ 0.25` and `0.1035 < thinSin < 0.11`. No hypotheses; the proof bounds `5 * Real.pi / 36` and applies `Real.cos_bound`, `Real.sin_lt` and `Real.sin_gt_sub_cube`. -/
theorem cs_bounds : 0.225 < thinCos ∧ thinCos ≤ 0.25 ∧ 0.1035 < thinSin ∧ thinSin < 0.11 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have t0 : 0 < 5 * Real.pi / 36 := by positivity
  have t1 : 5 * Real.pi / 36 < 0.4375 := by linarith
  have t2 : 0.436 < 5 * Real.pi / 36 := by linarith
  have hc := Real.cos_bound (x := 5 * Real.pi / 36) (by rw [abs_of_pos t0]; linarith)
  rw [abs_of_pos t0] at hc
  have hc' := (abs_le.mp hc).1
  have hc1 := Real.cos_le_one (5 * Real.pi / 36)
  have hs1 := Real.sin_lt t0
  have hs2 := Real.sin_gt_sub_cube t0
  set θ := 5 * Real.pi / 36
  have q2 : θ ^ 2 < 0.4375 ^ 2 := by nlinarith
  have q3 : θ ^ 3 < 0.4375 ^ 3 := by nlinarith
  have q4 : θ ^ 4 < 0.4375 ^ 4 := by nlinarith
  unfold thinCos thinSin
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- A point of the plane from its coordinates. -/
noncomputable def pt (u v : ℝ) : P := WithLp.toLp 2 ![u, v]

/-- The first coordinate of `pt u v` is `u`. No hypotheses. -/
theorem pt0 (u v : ℝ) : pt u v 0 = u := by simp [pt]
/-- The second coordinate of `pt u v` is `v`. No hypotheses. -/
theorem pt1 (u v : ℝ) : pt u v 1 = v := by simp [pt]

/-- The sign of the frame's orientation: `1` for a rotation, `-1` for a reflection. -/
noncomputable def sgn (side : Bool) : ℝ := if side then 1 else -1

/-- The normalising frame: origin `a`, direction `(p, q)` of length `r` sent to `(1, 0)`. -/
noncomputable def tFrame (a : P) (p q r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = p ^ 2 + q ^ 2) (side : Bool) :
    Frame where
  origin := a
  scale := 1 / r
  scale_pos := one_div_pos.2 hr
  R := !![p / r, q / r; -(sgn side * q) / r, sgn side * p / r]
  orthogonal := by
    have hr0 : r ≠ 0 := hr.ne'
    ext i j
    cases side <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, sgn] <;> field_simp <;> linarith

/-- Coordinates of `z` in the frame `tFrame a p q r hr hr2 side`. Here `a` is the origin, `(p, q)` is a vector of length `r`, with `hr : 0 < r` and `hr2 : r ^ 2 = p ^ 2 + q ^ 2`, and `side` chooses the orientation sign `sgn side`. The first coordinate is the projection of `z - a` onto `(p, q)` divided by `p ^ 2 + q ^ 2`; the second is `sgn side` times the perpendicular projection of `z - a` onto `(-q, p)`, divided by the same denominator. -/
theorem tf_coord (a : P) (p q r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = p ^ 2 + q ^ 2) (side : Bool)
    (z : P) :
    (tFrame a p q r hr hr2 side).toLocal z 0 = (p * (z 0 - a 0) + q * (z 1 - a 1)) / (p ^ 2 + q ^ 2) ∧
    (tFrame a p q r hr hr2 side).toLocal z 1 =
        sgn side * (-q * (z 0 - a 0) + p * (z 1 - a 1)) / (p ^ 2 + q ^ 2) := by
  have hr0 : r ≠ 0 := hr.ne'
  rw [← hr2]
  constructor <;>
    simp [Frame.toLocal, tFrame, dotProduct, Fin.sum_univ_two] <;>
    field_simp

/-- Every permutation of four labels, listed. -/
theorem perm24 (e : Fin 4 ≃ Fin 4) :
    (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 2 ∧ e 3 = 3) ∨
    (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 3 ∧ e 3 = 2) ∨
    (e 0 = 0 ∧ e 1 = 2 ∧ e 2 = 1 ∧ e 3 = 3) ∨
    (e 0 = 0 ∧ e 1 = 2 ∧ e 2 = 3 ∧ e 3 = 1) ∨
    (e 0 = 0 ∧ e 1 = 3 ∧ e 2 = 1 ∧ e 3 = 2) ∨
    (e 0 = 0 ∧ e 1 = 3 ∧ e 2 = 2 ∧ e 3 = 1) ∨
    (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 2 ∧ e 3 = 3) ∨
    (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 3 ∧ e 3 = 2) ∨
    (e 0 = 1 ∧ e 1 = 2 ∧ e 2 = 0 ∧ e 3 = 3) ∨
    (e 0 = 1 ∧ e 1 = 2 ∧ e 2 = 3 ∧ e 3 = 0) ∨
    (e 0 = 1 ∧ e 1 = 3 ∧ e 2 = 0 ∧ e 3 = 2) ∨
    (e 0 = 1 ∧ e 1 = 3 ∧ e 2 = 2 ∧ e 3 = 0) ∨
    (e 0 = 2 ∧ e 1 = 0 ∧ e 2 = 1 ∧ e 3 = 3) ∨
    (e 0 = 2 ∧ e 1 = 0 ∧ e 2 = 3 ∧ e 3 = 1) ∨
    (e 0 = 2 ∧ e 1 = 1 ∧ e 2 = 0 ∧ e 3 = 3) ∨
    (e 0 = 2 ∧ e 1 = 1 ∧ e 2 = 3 ∧ e 3 = 0) ∨
    (e 0 = 2 ∧ e 1 = 3 ∧ e 2 = 0 ∧ e 3 = 1) ∨
    (e 0 = 2 ∧ e 1 = 3 ∧ e 2 = 1 ∧ e 3 = 0) ∨
    (e 0 = 3 ∧ e 1 = 0 ∧ e 2 = 1 ∧ e 3 = 2) ∨
    (e 0 = 3 ∧ e 1 = 0 ∧ e 2 = 2 ∧ e 3 = 1) ∨
    (e 0 = 3 ∧ e 1 = 1 ∧ e 2 = 0 ∧ e 3 = 2) ∨
    (e 0 = 3 ∧ e 1 = 1 ∧ e 2 = 2 ∧ e 3 = 0) ∨
    (e 0 = 3 ∧ e 1 = 2 ∧ e 2 = 0 ∧ e 3 = 1) ∨
    (e 0 = 3 ∧ e 1 = 2 ∧ e 2 = 1 ∧ e 3 = 0) := by
  have key : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (i, j, k, l) ∈ ([(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1), (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0), (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0), (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)) := by
    decide
  have h := key (e 0) (e 1) (e 2) (e 3) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide))
  simpa only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] using h

/-- The normalised trapezoid: `a = (0,0)`, `b = (1,0)` and the two beacons above. -/
noncomputable def xq : Config 4 :=
  ![pt 0 0, pt 1 0, pt thinCos thinSin, pt (1 - thinCos) thinSin]

/-- The same robots in cyclic (counter-clockwise) order. -/
noncomputable def yq : Config 4 :=
  ![pt 0 0, pt 1 0, pt (1 - thinCos) thinSin, pt thinCos thinSin]

/-- The robot at index `0` of the normalised configuration `xq` is `pt 0 0`. -/
theorem xq0 : xq 0 = pt 0 0 := rfl
/-- The robot at index `1` of the normalised configuration `xq` is `pt 1 0`. -/
theorem xq1 : xq 1 = pt 1 0 := rfl
/-- The robot at index `2` of the normalised configuration `xq` is `pt thinCos thinSin`. -/
theorem xq2 : xq 2 = pt thinCos thinSin := rfl
/-- The robot at index `3` of the normalised configuration `xq` is `pt (1 - thinCos) thinSin`. -/
theorem xq3 : xq 3 = pt (1 - thinCos) thinSin := rfl
/-- The robot at index `0` of the cyclically ordered configuration `yq` is `pt 0 0`. -/
theorem yq0 : yq 0 = pt 0 0 := rfl
/-- The robot at index `1` of the cyclically ordered configuration `yq` is `pt 1 0`. -/
theorem yq1 : yq 1 = pt 1 0 := rfl
/-- The robot at index `2` of the cyclically ordered configuration `yq` is `pt (1 - thinCos) thinSin`. -/
theorem yq2 : yq 2 = pt (1 - thinCos) thinSin := rfl
/-- The robot at index `3` of the cyclically ordered configuration `yq` is `pt thinCos thinSin`. -/
theorem yq3 : yq 3 = pt thinCos thinSin := rfl

theorem hxy (j : Fin 4) : xq (Equiv.swap (2 : Fin 4) 3 j) = yq j := by
  fin_cases j <;> rfl

open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry in
/-- Similarity normalisation of the adjacent-beacon configuration. -/
theorem reduce (a b : P) (hab : a ≠ b) (side : Bool) :
    classOf ![a, b, beacon a b true side, beacon a b false side] = classOf xq := by
  have hN : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    by_contra h
    push Not at h
    have h0 : (b 0 - a 0) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (b 1 - a 1)]) (sq_nonneg _)
    have h1 : (b 1 - a 1) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (b 0 - a 0)]) (sq_nonneg _)
    have h0' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    have h1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    exact hab (P_ext (by linarith) (by linarith))
  have hN' : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := hN.ne'
  have hr : 0 < Real.sqrt ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := Real.sqrt_pos.2 hN
  have hr2 : Real.sqrt ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) ^ 2 =
      (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := Real.sq_sqrt hN.le
  have hc := tf_coord a (b 0 - a 0) (b 1 - a 1) _ hr hr2 side
  set F := tFrame a (b 0 - a 0) (b 1 - a 1) _ hr hr2 side with hF
  have key : ∀ z t0 t1,
      (b 0 - a 0) * (z 0 - a 0) + (b 1 - a 1) * (z 1 - a 1) =
        t0 * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) →
      sgn side * (-(b 1 - a 1) * (z 0 - a 0) + (b 0 - a 0) * (z 1 - a 1)) =
        t1 * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) →
      F.toLocal z = pt t0 t1 := by
    intro z t0 t1 h0 h1
    apply P_ext
    · rw [(hc z).1, pt0, div_eq_iff hN', h0]
    · rw [(hc z).2, pt1, div_eq_iff hN', h1]
  have k0 : F.toLocal a = pt 0 0 := key _ _ _ (by ring) (by ring)
  have k1 : F.toLocal b = pt 1 0 := key _ _ _ (by ring) (by ring)
  have k2 : F.toLocal (beacon a b true side) = pt thinCos thinSin := by
    apply key
    · cases side <;> simp only [beacon, ↓reduceIte, Bool.false_eq_true, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, qt0, qt1] <;> ring
    · cases side <;> simp only [beacon, sgn, ↓reduceIte, Bool.false_eq_true, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, qt0, qt1] <;> ring
  have k3 : F.toLocal (beacon a b false side) = pt (1 - thinCos) thinSin := by
    apply key
    · cases side <;> simp only [beacon, ↓reduceIte, Bool.false_eq_true, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, qt0, qt1] <;> ring
    · cases side <;> simp only [beacon, sgn, ↓reduceIte, Bool.false_eq_true, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, qt0, qt1] <;> ring
  rw [← classOf_frame F _ 0]
  congr 1
  funext i
  rw [sub_zero]
  fin_cases i
  exacts [k0, k1, k2, k3]

/-- A point strictly beyond a line from three others is not in their triangle (real core). -/
theorem tri_real {A B C γ δ α β : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγδ : γ + δ = 1) (hαβ : α + β = 1)
    (h0 : γ * A + δ * (α * B + β * C) < A) (h1 : γ * A + δ * (α * B + β * C) < B)
    (h2 : γ * A + δ * (α * B + β * C) < C) : False := by
  have hs : γ * (A - (γ * A + δ * (α * B + β * C))) +
      δ * (α * (B - (γ * A + δ * (α * B + β * C)))) +
      δ * (β * (C - (γ * A + δ * (α * B + β * C)))) = 0 := by
    obtain rfl : β = 1 - α := by linarith
    obtain rfl : δ = 1 - γ := by linarith
    ring
  have t1 := mul_nonneg hγ (sub_nonneg.2 h0.le)
  have t2 := mul_nonneg hδ (mul_nonneg hα (sub_nonneg.2 h1.le))
  have t3 := mul_nonneg hδ (mul_nonneg hβ (sub_nonneg.2 h2.le))
  rcases hγ.lt_or_eq with g | g
  · have := mul_pos g (sub_pos.2 h0)
    linarith
  · have hd : 0 < δ := by linarith
    rcases hα.lt_or_eq with a | a
    · have := mul_pos hd (mul_pos a (sub_pos.2 h1))
      linarith
    · have hb : 0 < β := by linarith
      have := mul_pos hd (mul_pos hb (sub_pos.2 h2))
      linarith

/-- A point separated by the linear form `(k0, k1)` from three others is not in their triangle. -/
theorem not_tri (k0 k1 : ℝ) {x0 x1 x2 x3 p : P} (hp : p ∈ segment ℝ x1 x2)
    (hx : x3 ∈ segment ℝ x0 p)
    (h0 : k0 * x3 0 + k1 * x3 1 < k0 * x0 0 + k1 * x0 1)
    (h1 : k0 * x3 0 + k1 * x3 1 < k0 * x1 0 + k1 * x1 1)
    (h2 : k0 * x3 0 + k1 * x3 1 < k0 * x2 0 + k1 * x2 1) : False := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hp
  obtain ⟨γ, δ, hγ, hδ, hγδ, rfl⟩ := hx
  have hL : k0 * (γ • x0 + δ • (α • x1 + β • x2)) 0 + k1 * (γ • x0 + δ • (α • x1 + β • x2)) 1 =
      γ * (k0 * x0 0 + k1 * x0 1) +
        δ * (α * (k0 * x1 0 + k1 * x1 1) + β * (k0 * x2 0 + k1 * x2 1)) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hL] at h0 h1 h2
  exact tri_real hγ hδ hα hβ hγδ hαβ h0 h1 h2

open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry in
theorem not_fits1 : ¬ FitsClass 1 xq := by
  rintro ⟨e, he⟩
  obtain ⟨hd, -⟩ : Orthogonal (xq ∘ e) := he
  obtain ⟨c1, c2, s1, s2⟩ := cs_bounds
  obtain ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ :=
    perm24 e
  all_goals
    simp only [DiagPerp, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hd
    nlinarith

open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry in
/-- The four adjacent beacons of the normalised trapezoid. -/
theorem bA : beacon (pt 0 0) (pt 1 0) true true = pt thinCos thinSin := by
  apply P_ext <;> simp [beacon, qt0, qt1, pt0, pt1]

open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry in
theorem bB : beacon (pt 0 0) (pt 1 0) false true = pt (1 - thinCos) thinSin := by
  apply P_ext <;> simp [beacon, qt0, qt1, pt0, pt1]

open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry in
theorem bC : beacon (pt 1 0) (pt 0 0) true false = pt (1 - thinCos) thinSin := by
  apply P_ext
  · simp [beacon, qt0, pt0, pt1]
    ring
  · simp [beacon, qt1, pt0, pt1]

open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry in
theorem bD : beacon (pt 1 0) (pt 0 0) false false = pt thinCos thinSin := by
  apply P_ext <;> simp [beacon, qt0, qt1, pt0, pt1]

open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry in
theorem not_fits2 : ¬ FitsClass 2 xq := by
  rintro ⟨e, he⟩
  obtain ⟨hA, hB, hX⟩ : ThinHexagon (xq ∘ e) := he
  obtain ⟨c1, c2, s1, s2⟩ := cs_bounds
  obtain ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ :=
    perm24 e
  · exact hX ⟨true, true,
      by simp only [Function.comp_apply, h0, h1, h2, xq0, xq1, xq2, bA],
      by simp only [Function.comp_apply, h0, h1, h3, xq0, xq1, xq3, Bool.not_true, bB]⟩
  · exact hX ⟨false, true,
      by simp only [Function.comp_apply, h0, h1, h2, xq0, xq1, xq3, bB],
      by simp only [Function.comp_apply, h0, h1, h3, xq0, xq1, xq2, Bool.not_false, bA]⟩
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · exact hX ⟨false, false,
      by simp only [Function.comp_apply, h0, h1, h2, xq1, xq0, xq2, bD],
      by simp only [Function.comp_apply, h0, h1, h3, xq1, xq0, xq3, Bool.not_false, bC]⟩
  · exact hX ⟨true, false,
      by simp only [Function.comp_apply, h0, h1, h2, xq1, xq0, xq3, bC],
      by simp only [Function.comp_apply, h0, h1, h3, xq1, xq0, xq2, Bool.not_true, bD]⟩
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith
  · simp only [InThin, Function.comp_apply, h0, h1, h2, h3, xq0, xq1, xq2, xq3, dot_eq,
      PiLp.sub_apply, pt0, pt1] at hA hB
    obtain ⟨a1, a2, -⟩ := hA
    obtain ⟨b1, b2, -⟩ := hB
    nlinarith

theorem not_fits3 : ¬ FitsClass 3 xq := by
  rintro ⟨e, he⟩
  obtain ⟨-, p, hp, hx⟩ : NonConvex (xq ∘ e) := he
  obtain ⟨c1, c2, s1, s2⟩ := cs_bounds
  obtain ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ :=
    perm24 e
  · exact not_tri (-1/4) (-1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq3, xq0, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq3, xq1, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq3, xq2, pt0, pt1]; linarith)
  · exact not_tri (1/4) (-1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq2, xq0, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq2, xq1, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq2, xq3, pt0, pt1]; linarith)
  · exact not_tri (-1/4) (-1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq3, xq0, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq3, xq2, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq3, xq1, pt0, pt1]; linarith)
  · exact not_tri (-1) (1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq1, xq0, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq1, xq2, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq1, xq3, pt0, pt1]; linarith)
  · exact not_tri (1/4) (-1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq2, xq0, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq2, xq3, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq2, xq1, pt0, pt1]; linarith)
  · exact not_tri (-1) (1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq1, xq0, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq1, xq3, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq1, xq2, pt0, pt1]; linarith)
  · exact not_tri (-1/4) (-1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq3, xq1, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq3, xq0, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq3, xq2, pt0, pt1]; linarith)
  · exact not_tri (1/4) (-1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq2, xq1, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq2, xq0, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq2, xq3, pt0, pt1]; linarith)
  · exact not_tri (-1/4) (-1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq3, xq1, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq3, xq2, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq3, xq0, pt0, pt1]; linarith)
  · exact not_tri (1) (1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq0, xq1, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq0, xq2, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq0, xq3, pt0, pt1]; linarith)
  · exact not_tri (1/4) (-1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq2, xq1, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq2, xq3, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq2, xq0, pt0, pt1]; linarith)
  · exact not_tri (1) (1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq0, xq1, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq0, xq3, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq0, xq2, pt0, pt1]; linarith)
  · exact not_tri (-1/4) (-1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq3, xq2, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq3, xq0, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq3, xq1, pt0, pt1]; linarith)
  · exact not_tri (-1) (1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq1, xq2, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq1, xq0, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq1, xq3, pt0, pt1]; linarith)
  · exact not_tri (-1/4) (-1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq3, xq2, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq3, xq1, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq3, xq0, pt0, pt1]; linarith)
  · exact not_tri (1) (1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq0, xq2, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq0, xq1, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq0, xq3, pt0, pt1]; linarith)
  · exact not_tri (-1) (1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq1, xq2, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq1, xq3, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq1, xq0, pt0, pt1]; linarith)
  · exact not_tri (1) (1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq0, xq2, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq0, xq3, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq0, xq1, pt0, pt1]; linarith)
  · exact not_tri (1/4) (-1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq2, xq3, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq2, xq0, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq2, xq1, pt0, pt1]; linarith)
  · exact not_tri (-1) (1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq1, xq3, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq1, xq0, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq1, xq2, pt0, pt1]; linarith)
  · exact not_tri (1/4) (-1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq2, xq3, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq2, xq1, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq2, xq0, pt0, pt1]; linarith)
  · exact not_tri (1) (1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq0, xq3, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq0, xq1, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq0, xq2, pt0, pt1]; linarith)
  · exact not_tri (-1) (1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq1, xq3, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq1, xq2, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq1, xq0, pt0, pt1]; linarith)
  · exact not_tri (1) (1) hp hx
      (by simp only [Function.comp_apply, h3, h0, xq0, xq3, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h1, xq0, xq2, pt0, pt1]; linarith)
      (by simp only [Function.comp_apply, h3, h2, xq0, xq1, pt0, pt1]; linarith)

open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry in
/-- Every square relabelling only permutes the signed distances. -/
theorem sd_perm {y : Config 4} (hy : SquareLabelling y) {e : Fin 4 ≃ Fin 4}
    (he : SquareLabelling (y ∘ ⇑e)) (i : Fin 4) :
    signedDistance (y ∘ ⇑e) i = signedDistance y (e i) := by
  obtain ⟨-, hg⟩ := guideline_geometry hy
  obtain ⟨hv, -⟩ := hg e he
  have hopp : e 2 = e 0 + 2 := by
    rcases perm_cases e with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨a, hA, hB⟩
    · rw [hk 2, hk 0]
      clear hk
      revert k
      decide
    · rw [hk 2, hk 0]
      clear hk
      revert k
      decide
    · exfalso
      have hd := diag_neg he.1
      have hs := side_pos hy.1 a
      simp only [Function.comp_apply] at hd
      rcases hA with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rcases hB with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;>
        rw [h0, h1, h2, h3] at hd
      · linarith
      · rw [mul_comm] at hd; linarith
      · rw [orient_swap (y a) (y (a + 1)) (y (a + 2)), orient_swap (y a) (y (a + 1)) (y (a + 3)),
          neg_mul_neg] at hd
        linarith
      · rw [orient_swap (y a) (y (a + 1)) (y (a + 2)), orient_swap (y a) (y (a + 1)) (y (a + 3)),
          neg_mul_neg, mul_comm] at hd
        linarith
  have htc : targetCentre (y ∘ ⇑e) = targetCentre y := by
    rw [(cyc_centre_mid he).1, hv 0, hv 2, hopp]
    obtain ⟨h02, h13⟩ := cyc_centre_mid hy
    generalize e 0 = m
    fin_cases m
    · exact h02.symm
    · exact h13.symm
    · rw [_root_.midpoint_comm]; exact h02.symm
    · rw [_root_.midpoint_comm]; exact h13.symm
  unfold signedDistance
  rw [htc, hv i]
  rfl

open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry in
/-- The cyclic labelling `yq`: square labelling, signed distances `+ - + -`, two turns. -/
theorem yq_data : SquareLabelling yq ∧ 0 < signedDistance yq 0 ∧ signedDistance yq 1 < 0 ∧
    0 < signedDistance yq 2 ∧ signedDistance yq 3 < 0 ∧
    0 < orient (yq 1) (yq 2) (yq 3) ∧ 0 < orient (yq 3) (yq 0) (yq 1) := by
  obtain ⟨c1, c2, s1, s2⟩ := cs_bounds
  have o0 : 0 < orient (yq 0) (yq 1) (yq 2) := by
    simp only [orient, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, yq0, yq1, yq2, pt0, pt1]
    nlinarith
  have o1 : 0 < orient (yq 1) (yq 2) (yq 3) := by
    simp only [orient, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, yq1, yq2, yq3, pt0, pt1]
    nlinarith
  have o2 : 0 < orient (yq 2) (yq 3) (yq 0) := by
    simp only [orient, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, yq2, yq3, yq0, pt0, pt1]
    nlinarith
  have o3 : 0 < orient (yq 3) (yq 0) (yq 1) := by
    simp only [orient, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, yq3, yq0, yq1, pt0, pt1]
    nlinarith
  have hsl : SquareLabelling yq := by
    refine ⟨Or.inl fun i => ?_, fun h => ?_⟩
    · fin_cases i
      exacts [o0, o1, o2, o3]
    · simp only [DiagPerp, dot_eq, PiLp.sub_apply, yq0, yq1, yq2, yq3, pt0, pt1] at h
      nlinarith
  have hpos : Pos yq := by
    simp only [Pos, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply, yq0, yq1, yq3, pt0, pt1]
    nlinarith
  have hW : W yq = pt (thinCos - 1 + thinSin) (1 - thinCos - thinSin) := by
    rw [W_pos hpos]
    apply P_ext <;>
      simp only [PiLp.sub_apply, qt0, qt1, yq0, yq1, yq2, yq3, pt0, pt1] <;> ring
  have hv := W_ne hsl
  have hN := dot_self_pos hv
  obtain ⟨c0, c1', t0a, t0b, t1a, t1b, t2a, t2b, t3a, t3b⟩ := vt_dots hv
  have dW : ∀ j, sqDot (yq j) (W yq) =
      yq j 0 * (thinCos - 1 + thinSin) + yq j 1 * (1 - thinCos - thinSin) := fun j => by
    rw [hW, dot_eq, pt0, pt1]
  have dQ : ∀ j, sqDot (yq j) (quarterTurn (W yq)) =
      yq j 0 * (-(1 - thinCos - thinSin)) + yq j 1 * (thinCos - 1 + thinSin) := fun j => by
    rw [hW, dot_eq, qt0, qt1, pt0, pt1]
  have e0 : sqDot (W yq) (W yq) * signedDistance yq 0 =
      (1 + thinCos - thinSin) * (1 - thinCos + thinSin) * (1 - thinCos - thinSin) ^ 2 / 4 := by
    unfold signedDistance
    rw [cyc_cross_frame]
    simp only [dot_sub, c0, c1', t0a, t0b, dW, dQ]
    simp only [yq0, yq1, yq2, yq3, pt0, pt1]
    ring
  have e1 : sqDot (W yq) (W yq) * signedDistance yq 1 =
      -((1 + thinCos - thinSin) * (1 - thinCos + thinSin) * (1 - thinCos - thinSin) ^ 2 / 4) := by
    unfold signedDistance
    rw [cyc_cross_frame]
    simp only [dot_sub, c0, c1', t1a, t1b, dW, dQ]
    simp only [yq0, yq1, yq2, yq3, pt0, pt1]
    ring
  have e2 : sqDot (W yq) (W yq) * signedDistance yq 2 =
      (1 - thinCos + thinSin) * (1 - thinCos - thinSin) ^ 2 * (1 - 3 * thinCos - thinSin) / 4 := by
    unfold signedDistance
    rw [cyc_cross_frame]
    simp only [dot_sub, c0, c1', t2a, t2b, dW, dQ]
    simp only [yq0, yq1, yq2, yq3, pt0, pt1]
    ring
  have e3 : sqDot (W yq) (W yq) * signedDistance yq 3 =
      -((1 - thinCos + thinSin) * (1 - thinCos - thinSin) ^ 2 * (1 - 3 * thinCos - thinSin) / 4) := by
    unfold signedDistance
    rw [cyc_cross_frame]
    simp only [dot_sub, c0, c1', t3a, t3b, dW, dQ]
    simp only [yq0, yq1, yq2, yq3, pt0, pt1]
    ring
  have hK : 0 < (1 - thinCos - thinSin) ^ 2 := pow_pos (by linarith) 2
  have p1 : 0 < (1 + thinCos - thinSin) * (1 - thinCos + thinSin) * (1 - thinCos - thinSin) ^ 2 / 4 :=
    div_pos (mul_pos (mul_pos (by linarith) (by linarith)) hK) (by norm_num)
  have p2 : 0 < (1 - thinCos + thinSin) * (1 - thinCos - thinSin) ^ 2 * (1 - 3 * thinCos - thinSin) / 4 :=
    div_pos (mul_pos (mul_pos (by linarith) hK) (by linarith)) (by norm_num)
  refine ⟨hsl, ?_, ?_, ?_, ?_, o1, o3⟩
  · exact (pos_iff_pos_of_mul_pos (by rw [e0]; exact p1)).1 hN
  · exact neg_of_mul_neg_right (by rw [e1]; linarith) hN.le
  · exact (pos_iff_pos_of_mul_pos (by rw [e2]; exact p2)).1 hN
  · exact neg_of_mul_neg_right (by rw [e3]; linarith) hN.le

open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry in
theorem not_fits4 : ¬ FitsClass 4 xq := by
  rintro ⟨e, he⟩
  obtain ⟨hsl', hconc⟩ : SquareLabelling (xq ∘ e) ∧ ∀ i j, Concordant (xq ∘ e) i j := he
  obtain ⟨hsl, d0, d1, -, -, -, -⟩ := yq_data
  have hfun : xq ∘ ⇑e = yq ∘ ⇑(e.trans (Equiv.swap 2 3)) := by
    funext i
    show xq (e i) = yq (Equiv.swap 2 3 (e i))
    rw [← hxy, Equiv.swap_apply_self]
  rw [hfun] at hsl' hconc
  have h := hconc ((e.trans (Equiv.swap 2 3)).symm 0) ((e.trans (Equiv.swap 2 3)).symm 1)
  unfold Concordant at h
  rw [sd_perm hsl hsl', sd_perm hsl hsl', Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  nlinarith [mul_neg_of_pos_of_neg d0 d1]

/-- The Scissors labelling `(b, B₂, B₁, a)`. -/
def e5 : Fin 4 ≃ Fin 4 := (Equiv.addRight (1 : Fin 4)).trans (Equiv.swap 2 3)

open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry in
theorem fits5 : FitsClass 5 xq := by
  obtain ⟨hsl, d0, d1, d2, d3, o1, o3⟩ := yq_data
  have hz : xq ∘ ⇑e5 = yq ∘ fun i => i + 1 := by
    funext i
    show xq (Equiv.swap 2 3 (i + 1)) = yq (i + 1)
    exact hxy _
  refine ⟨e5, ?_⟩
  show SquareLabelling (xq ∘ ⇑e5) ∧ Divergent (xq ∘ ⇑e5) 0 1 ∧ Divergent (xq ∘ ⇑e5) 2 3
  rw [hz]
  obtain ⟨hsz, hspin, -⟩ := cyc_rot_data hsl 1
  have s0 : signedDistance (yq ∘ fun i => i + 1) 0 = signedDistance yq 1 := hspin 0
  have s1 : signedDistance (yq ∘ fun i => i + 1) 1 = signedDistance yq 2 := hspin 1
  have s2 : signedDistance (yq ∘ fun i => i + 1) 2 = signedDistance yq 3 := hspin 2
  have s3 : signedDistance (yq ∘ fun i => i + 1) 3 = signedDistance yq 0 := hspin 3
  refine ⟨hsz, ⟨?_, Or.inl ?_⟩, ⟨?_, Or.inl ?_⟩⟩
  · show signedDistance _ 0 * signedDistance _ 1 ≤ 0
    rw [s0, s1]
    nlinarith [mul_neg_of_neg_of_pos d1 d2]
  · rintro ⟨-, hc⟩
    have h : 0 ≤ orient (yq 1) (yq 2) (yq 3) * signedDistance yq 1 := by
      have := (cyc_conv_sign hsz hc).1
      rw [hspin 0] at this
      exact this
    nlinarith [mul_neg_of_pos_of_neg o1 d1]
  · show signedDistance _ 2 * signedDistance _ 3 ≤ 0
    rw [s2, s3]
    nlinarith [mul_neg_of_neg_of_pos d3 d0]
  · rintro ⟨-, hc⟩
    have h : 0 ≤ orient (yq 3) (yq 0) (yq 1) * signedDistance yq 3 := by
      have := (cyc_conv_t hsz 2 hc).1
      rw [hspin 2] at this
      exact this
    nlinarith [mul_neg_of_pos_of_neg o3 d3]

theorem xq_class : classOf xq = 5 := by
  unfold classOf
  simp only [not_fits1, not_fits2, not_fits3, not_fits4, fits5, ↓reduceIte]

/-- Two robots on adjacent beacons of the thin hexagon with main diagonal `a b` give a
configuration whose class is Scissors (5), not Orthogonal, Thin Hexagon, Non-Convex or Pinwheel. -/
theorem thin_exit_class (a b : P) (hab : a ≠ b) (side : Bool) :
    classOf ![a, b, beacon a b true side, beacon a b false side] = 5 := by
  rw [reduce a b hab side]
  exact xq_class

end MobilityMatters.Survey.UniformCircleFormation.SquareThinExit
