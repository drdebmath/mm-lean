module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClasses

@[expose] public section

/-!
# Mamino Pinwheel: finished diagonal robots and the hexagon side

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §4 p. 4, Lemmas 4–7 pp. 5–6 | `pinwheel_finished_side` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePlans

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses

/-- Frame identity: for any `u v w`, `⟨w,w⟩⟨u,v⟩` equals the sum of the products of the coordinates of `u` and `v` along `w` and along its quarter turn. -/
theorem pinSide_dot_frame (u v w : P) :
    sqDot w w * sqDot u v =
      sqDot u w * sqDot v w +
        sqDot u (quarterTurn w) * sqDot v (quarterTurn w) := by
  simp only [dot_eq, qt0, qt1]
  ring

/-- Squared distance in the frame of `w`: `⟨w,w⟩ · dist z x ^ 2` is the sum of the squared coordinate differences of `z` and `x` along `w` and its quarter turn. -/
theorem pinSide_dist_sq (z x w : P) :
    sqDot w w * dist z x ^ 2 =
      (sqDot z w - sqDot x w) ^ 2 +
        (sqDot z (quarterTurn w) - sqDot x (quarterTurn w)) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
  change sqDot w w * sqDot (z - x) (z - x) = _
  rw [pinSide_dot_frame, dot_sub z x w, dot_sub z x (quarterTurn w)]
  ring

/-- For `w ≠ 0`, if `x` and `t` have equal coordinate along `w` and `z` lies strictly on the same side of the midpoint of `x`, `t` (in the quarter-turn coordinate) as `x` (the product in `hb` is positive), then `z` is strictly nearer `x` than `t`. -/
theorem pinSide_dist_lt {w z x t : P} (hw : w ≠ 0)
    (ha : sqDot x w = sqDot t w)
    (hb : 0 < (sqDot z (quarterTurn w) -
        (sqDot x (quarterTurn w) + sqDot t (quarterTurn w)) / 2) *
        ((sqDot x (quarterTurn w) - sqDot t (quarterTurn w)) / 2)) :
    dist z x < dist z t := by
  have hd : 0 < sqDot w w * dist z t ^ 2 - sqDot w w * dist z x ^ 2 := by
    rw [pinSide_dist_sq z t w, pinSide_dist_sq z x w, ha]
    nlinarith only [hb]
  by_contra! hn
  have hx : 0 ≤ dist z x := dist_nonneg
  have ht : 0 ≤ dist z t := dist_nonneg
  have hs : dist z t ^ 2 ≤ dist z x ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hx ht)]
  linarith only [hd, mul_le_mul_of_nonneg_left hs (dot_self_pos hw).le]

/-- The thin-cone constants satisfy `0 < thinSin` and `thinSin < thinCos`. -/
theorem pinSide_thin_constants : 0 < thinSin ∧ thinSin < thinCos := by
  let θ : ℝ := 5 * Real.pi / 36
  have hπ := Real.pi_pos
  have hθ : 0 < θ := by
    dsimp only [θ]
    linarith
  have hθ' : θ < Real.pi / 4 := by
    dsimp only [θ]
    linarith
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  have hsc : Real.sin θ < Real.cos θ := by
    rw [← Real.sin_pi_div_two_sub θ]
    apply Real.strictMonoOn_sin
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  change 0 < Real.sin θ / 4 ∧ Real.sin θ / 4 < Real.cos θ / 4
  exact ⟨by linarith only [hs], by linarith only [hsc]⟩

/-- For `w ≠ 0` and `z` in the thin region `InThin a b z`, the cone inequalities hold in the frame of `w`: with `dx, dy` the coordinates of `b - a` and `zx, zy` those of `z - a`, `thinCos * |dx*zy - dy*zx|` is at most `thinSin` times `dx*zx + dy*zy` and times `dx*dx + dy*dy - (dx*zx + dy*zy)`. -/
theorem pinSide_thin_frame {a b z w : P} (hw : w ≠ 0) (ht : InThin a b z) :
    let dx := sqDot (b - a) w
    let dy := sqDot (b - a) (quarterTurn w)
    let zx := sqDot (z - a) w
    let zy := sqDot (z - a) (quarterTurn w)
    thinCos * |dx * zy - dy * zx| ≤ thinSin * (dx * zx + dy * zy) ∧
      thinCos * |dx * zy - dy * zx| ≤
        thinSin * (dx * dx + dy * dy - (dx * zx + dy * zy)) := by
  rcases ht with ⟨_, _, _, ha, hb⟩
  have hn := dot_self_pos hw
  have hc := cyc_cross_frame (b - a) (z - a) w
  have hs := pinSide_dot_frame (b - a) (z - a) w
  have hd := pinSide_dot_frame (b - a) (b - a) w
  dsimp only
  rw [← hc, ← hs, ← hd, abs_mul, abs_of_pos hn]
  constructor
  · convert mul_le_mul_of_nonneg_left ha hn.le using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left hb hn.le using 1 <;> ring

/-- Arithmetic contradiction: for `h ≠ 0`, `k = ±h`, `r * h ≤ 0`, the thin-cone inequality `thinCos * |2kh - rk| ≤ thinSin * (2k² + rh)` cannot hold, since the left side is at least `thinCos * 2h²` and the right at most `thinSin * 2h²` with `thinSin < thinCos`. -/
theorem pinSide_cone_impossible {h k r : ℝ} (hh : h ≠ 0)
    (hk : k = h ∨ k = -h) (hr : r * h ≤ 0)
    (hc : thinCos * |(2 * k) * h - r * k| ≤ thinSin * ((2 * k) * k + r * h)) :
    False := by
  obtain ⟨hs, hsc⟩ := pinSide_thin_constants
  have hcos : 0 ≤ thinCos := hs.le.trans hsc.le
  have hh2 : 0 < 2 * h ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hh)
  have hdet : 2 * h ^ 2 ≤ |(2 * k) * h - r * k| := by
    rcases hk with he | he
    · rw [he]
      calc
        2 * h ^ 2 ≤ (2 * h) * h - r * h := by nlinarith only [hr]
        _ ≤ _ := le_abs_self _
    · rw [he]
      calc
        2 * h ^ 2 ≤ -((2 * (-h)) * h - r * (-h)) := by nlinarith only [hr]
        _ ≤ _ := by simpa only [abs_neg] using
          (le_abs_self (-((2 * (-h)) * h - r * (-h))))
  have hdot : (2 * k) * k + r * h ≤ 2 * h ^ 2 := by
    rcases hk with he | he <;> rw [he] <;> nlinarith only [hr]
  have hle : thinCos * (2 * h ^ 2) ≤ thinSin * (2 * h ^ 2) :=
    (mul_le_mul_of_nonneg_left hdet hcos).trans
      (hc.trans (mul_le_mul_of_nonneg_left hdot hs.le))
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_right hsc hh2)

/-- Pinwheel with robots 0, 2 finished and robot 0 in the hexagon of diagonal 1-3:
one of robots 1, 3 is strictly nearer robot 0 than robot 2. -/
theorem pinwheel_finished_side {y : Config 4} (hy : LabelledClass 4 y)
    (h0 : Finished y 0) (h2 : Finished y 2) (ht : InThin (y 1) (y 3) (y 0)) :
    dist (y 1) (y 0) < dist (y 1) (y 2) ∨ dist (y 3) (y 0) < dist (y 3) (y 2) := by
  change SquareLabelling y ∧ ∀ i j, Concordant y i j at hy
  obtain ⟨hl, hcon⟩ := hy
  let w := W y
  have hw : w ≠ 0 := W_ne hl
  have hn := dot_self_pos hw
  let a (i : Fin 4) := sqDot (y i) w
  let b (i : Fin 4) := sqDot (y i) (quarterTurn w)
  let A := (a 1 + a 3) / 2
  let B := (b 0 + b 2) / 2
  let h := (b 0 - b 2) / 2
  let k := (a 1 - a 3) / 2
  let p := b 1 - B
  let q := b 3 - B
  have hb0 : b 0 - B = h := by dsimp only [B, h]; ring
  have hb2 : b 2 - B = -h := by dsimp only [B, h]; ring
  have ha1 : a 1 - A = k := by dsimp only [A, k]; ring
  have ha3 : a 3 - A = -k := by dsimp only [A, k]; ring
  have hh : h ≠ 0 := by
    intro hz
    apply b02_ne hl
    change b 0 - b 2 = 0
    dsimp only [h] at hz
    linarith only [hz]
  have hk : k = h ∨ k = -h := by
    by_cases hp : Pos y
    · right
      have he : b 0 - b 2 = -(a 1 - a 3) := (rel_pos hp).1
      dsimp only [k, h]
      linarith only [he]
    · left
      have he : b 0 - b 2 = a 1 - a 3 := (rel_npos hp).1
      dsimp only [k, h]
      linarith only [he]
  have hkn : k ≠ 0 := by
    rcases hk with he | he <;> simp [he, hh]
  obtain ⟨hcA, hcB, ht0A, ht0B, ht1A, ht1B, ht2A, ht2B, ht3A, _⟩ :=
    vt_dots (x := y) hw
  change sqDot (targetCentre y) w = A at hcA
  change sqDot (targetCentre y) (quarterTurn w) = B at hcB
  change sqDot (vertexTarget y 0) w = A at ht0A
  change sqDot (vertexTarget y 0) (quarterTurn w) = b 0 at ht0B
  change sqDot (vertexTarget y 1) w = a 1 at ht1A
  change sqDot (vertexTarget y 1) (quarterTurn w) = B at ht1B
  change sqDot (vertexTarget y 2) w = A at ht2A
  change sqDot (vertexTarget y 2) (quarterTurn w) = b 2 at ht2B
  change sqDot (vertexTarget y 3) w = a 3 at ht3A
  have ht3B : sqDot (vertexTarget y 3) (quarterTurn w) = B := by
    have hg : guideDir y 3 = quarterTurn w := guideDir_3 y
    have hgN : sqDot (quarterTurn w) (quarterTurn w) ≠ 0 :=
      (dot_self_pos (qt_ne hw)).ne'
    rw [vertexTarget, hg, dot_add, dot_onto, dot_sub, hcB, div_mul_cancel₀ _ hgN]
    change b 3 + (B - b 3) = B
    ring
  have hspin (i : Fin 4) : sqDot w w * signedDistance y i =
      (a i - A) * (sqDot (vertexTarget y i) (quarterTurn w) - B) -
        (b i - B) * (sqDot (vertexTarget y i) w - A) := by
    unfold signedDistance
    rw [cyc_cross_frame (y i - targetCentre y) (vertexTarget y i - targetCentre y) w]
    simp only [dot_sub, hcA, hcB, a, b]
  change signedDistance y 0 = 0 at h0
  change signedDistance y 2 = 0 at h2
  have ha0 : a 0 = A := by
    have hz : 0 = (a 0 - A) * h := by
      simpa only [h0, ht0A, ht0B, hb0, sub_self, mul_zero, sub_zero] using hspin 0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right hh)
  have ha2 : a 2 = A := by
    have hz : 0 = (a 2 - A) * (-h) := by
      simpa only [h2, ht2A, ht2B, hb2, sub_self, mul_zero, sub_zero] using hspin 2
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hz.symm).resolve_right (fun he => hh (neg_eq_zero.mp he)))
  have hs1 : sqDot w w * signedDistance y 1 = -(p * k) := by
    simpa only [ht1A, ht1B, ha1, sub_self, mul_zero, zero_sub, p] using hspin 1
  have hs3 : sqDot w w * signedDistance y 3 = -(q * (-k)) := by
    simpa only [ht3A, ht3B, ha3, sub_self, mul_zero, zero_sub, q] using hspin 3
  have hpq : p * q ≤ 0 := by
    have hc : 0 ≤ signedDistance y 1 * signedDistance y 3 := hcon 1 3
    have hs : 0 ≤ -(p * q * k ^ 2) := calc
      0 ≤ (sqDot w w * sqDot w w) * (signedDistance y 1 * signedDistance y 3) :=
        mul_nonneg (mul_nonneg hn.le hn.le) hc
      _ = (sqDot w w * signedDistance y 1) * (sqDot w w * signedDistance y 3) := by ring
      _ = _ := by rw [hs1, hs3]; ring
    by_contra! he
    linarith only [hs, mul_pos he (sq_pos_of_ne_zero hkn)]
  have ha02 : sqDot (y 0) w = sqDot (y 2) w := ha0.trans ha2.symm
  by_cases hp : 0 < p * h
  · exact Or.inl (pinSide_dist_lt hw ha02 hp)
  by_cases hq : 0 < q * h
  · exact Or.inr (pinSide_dist_lt hw ha02 hq)
  exfalso
  have hp' : p * h ≤ 0 := le_of_not_gt hp
  have hq' : q * h ≤ 0 := le_of_not_gt hq
  have hz : p * q = 0 := by
    have hm : 0 ≤ (p * q) * h ^ 2 := calc
      0 ≤ (-(p * h)) * (-(q * h)) := mul_nonneg (neg_nonneg.mpr hp') (neg_nonneg.mpr hq')
      _ = _ := by ring
    apply le_antisymm hpq
    by_contra! he
    exact (not_lt_of_ge hm) (mul_neg_of_neg_of_pos he (sq_pos_of_ne_zero hh))
  have hdx : sqDot (y 3 - y 1) w = 2 * (-k) := by
    rw [dot_sub]
    change a 3 - a 1 = 2 * (-k)
    linarith only [ha1, ha3]
  have hdy : sqDot (y 3 - y 1) (quarterTurn w) = q - p := by
    rw [dot_sub]
    change b 3 - b 1 = q - p
    dsimp only [p, q]
    ring
  have hzx : sqDot (y 0 - y 1) w = -k := by
    rw [dot_sub]
    change a 0 - a 1 = -k
    linarith only [ha0, ha1]
  have hzy : sqDot (y 0 - y 1) (quarterTurn w) = h - p := by
    rw [dot_sub]
    change b 0 - b 1 = h - p
    dsimp only [p]
    linarith only [hb0]
  have hcone := pinSide_thin_frame hw ht
  simp only [hdx, hdy, hzx, hzy] at hcone
  rcases mul_eq_zero.mp hz with hpz | hqz
  · have hk' : -k = h ∨ -k = -h := by
      rcases hk with he | he
      · exact Or.inr (by rw [he])
      · exact Or.inl (by rw [he, neg_neg])
    apply pinSide_cone_impossible hh hk' hq'
    simpa only [hpz, sub_zero] using hcone.1
  · have hr := hcone.2
    rw [hqz, zero_sub,
      show (2 * (-k)) * (h - p) - (-p) * (-k) = -((2 * k) * h - p * k) by ring,
      abs_neg,
      show (2 * (-k)) * (2 * (-k)) + (-p) * (-p) -
          ((2 * (-k)) * (-k) + (-p) * (h - p)) = (2 * k) * k + p * h by ring] at hr
    exact pinSide_cone_impossible hh hk hp' hr

end MobilityMatters.Survey.UniformCircleFormation.SquarePlans
