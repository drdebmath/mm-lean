module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncTriangleSpec

@[expose] public section

/-!
# Uniform circle formation in ASYNC, three robots: the trajectory of the moving robot

Source: [Flocchini2017Uniform] (arXiv version), proof of Theorem 5.4.1, p. 72.

`TriGood A B p`: the robots at `A` and `B` stay and only the robot at `p` may move (the
triangle is isosceles with apex `p`, possibly equilateral or degenerate with `p` the midpoint of
`AB`, or `AB` is its unique longest side).  The lemmas say that the robots at `A`, `B` stay
(`triDest_stay_left`, `triDest_stay_right`), that the segment from `p` to any allowed
destination stays good and a potential decreases along it by the distance travelled, that a
completed move lowers it by `1` or ends it, and that potential `0` is the equilateral triangle
(`exists_triPot`); every three distinct points have a good labeling; an equilateral triangle is a
regular `3`-gon.

| Source | Lean statement | Status |
| --- | --- | --- |
| p. 72, "r1 and r2 remain the farthest-apart robots, and r3 keeps being the robot that has to move" | `triGood_ne`, `triDest_stay_left`, `triDest_stay_right`, `exists_triPot` | PROVED |
| p. 72, cases of the algorithm cover every configuration of distinct robots | `exists_triGood_perm` | PROVED |
| the goal: an equilateral triangle is a regular `3`-gon | `isRegularPolygon_of_equilateral` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncTriangleGeom

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.AsyncTriangleSpec

/-- Only the robot at `p` may move: `p` is equidistant from `A` and `B`, or `AB` is the unique
longest side of the triangle. -/
def TriGood (A B p : P) : Prop :=
  A ≠ B ∧ (dist p A = dist p B ∨ (dist p A < dist A B ∧ dist p B < dist A B))

/-- The three robots of a good triangle stand on distinct points. -/
theorem triGood_ne {A B p : P} (h : TriGood A B p) : p ≠ A ∧ p ≠ B := by
  obtain ⟨hAB, h2⟩ := h
  constructor
  · rintro rfl
    rcases h2 with h2 | h2
    · rw [dist_self] at h2
      exact hAB (dist_eq_zero.1 h2.symm)
    · exact lt_irrefl _ h2.2
  · rintro rfl
    rcases h2 with h2 | h2
    · rw [dist_self] at h2
      exact hAB (dist_eq_zero.1 h2).symm
    · have h3 := h2.1
      rw [dist_comm] at h3
      exact lt_irrefl _ h3

/-- The robot at `A` stays. -/
theorem triDest_stay_left {A B p : P} (h : TriGood A B p) : triDest B p A = {A} := by
  obtain ⟨_, h2⟩ := h
  have e1 := dist_comm A p
  have e2 := dist_comm B p
  have e3 := dist_comm A B
  unfold triDest
  split_ifs with c1 c2 c3
  · rfl
  · exfalso
    rcases h2 with h2 | h2
    · exact c1 ⟨by linarith, by linarith⟩
    · linarith [h2.1]
  · exfalso
    rcases h2 with h2 | h2
    · linarith [c3.2]
    · linarith [c3.1, h2.2]
  · rfl

/-- The robot at `B` stays. -/
theorem triDest_stay_right {A B p : P} (h : TriGood A B p) : triDest A p B = {B} := by
  obtain ⟨_, h2⟩ := h
  have e1 := dist_comm A p
  have e2 := dist_comm B p
  have e3 := dist_comm A B
  unfold triDest
  split_ifs with c1 c2 c3
  · rfl
  · exfalso
    rcases h2 with h2 | h2
    · exact c1 ⟨by linarith, by linarith⟩
    · linarith [h2.2]
  · exfalso
    rcases h2 with h2 | h2
    · linarith [c3.2]
    · linarith [c3.1, h2.1]
  · rfl

/-! ## Coordinates along `AB` and along its normal -/

/-- For nonnegative reals `a` and `b`, equality of their squares `a ^ 2 = b ^ 2` implies `a = b`. The hypotheses `ha : 0 ≤ a` and `hb : 0 ≤ b` exclude the sign ambiguity between `a` and `-b`. -/
theorem tg_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  rw [← Real.sqrt_sq ha, h, Real.sqrt_sq hb]

/-- The squared distance between points `x` and `y` in the plane `P` is the sum of the squared differences of their first coordinates and of their second coordinates: `(x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2`. -/
theorem tg_dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- The signed coordinate of `p` from the midpoint of `AB`, along `B - A`. -/
noncomputable def tcx (A B p : P) : ℝ :=
  ((p 0 - (A 0 + B 0) / 2) * (B 0 - A 0) + (p 1 - (A 1 + B 1) / 2) * (B 1 - A 1)) / dist A B

/-- The signed coordinate of `p` from the midpoint of `AB`, along the normal of `AB`. -/
noncomputable def tcy (A B p : P) : ℝ :=
  ((B 0 - A 0) * (p 1 - (A 1 + B 1) / 2) - (B 1 - A 1) * (p 0 - (A 0 + B 0) / 2)) / dist A B

/-- The squared distance `dist A B ^ 2` between `A` and `B` is `(B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2`, the squared coordinate differences along the first and second coordinates. -/
theorem tg_dAB (A B : P) : dist A B ^ 2 = (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
  rw [tg_dsq]; ring

/-- If `A ≠ B`, the squared distance between `p` and `q` is the sum of the squared differences of their `tcx A B` coordinates and of their `tcy A B` coordinates, the signed coordinates along `B - A` and along its normal from the midpoint of `AB`. The hypothesis `hAB : A ≠ B` makes `dist A B` nonzero, as required by those coordinate definitions. -/
theorem tdist {A B : P} (hAB : A ≠ B) (p q : P) :
    dist p q ^ 2 = (tcx A B p - tcx A B q) ^ 2 + (tcy A B p - tcy A B q) ^ 2 := by
  have h2 := tg_dAB A B
  have hN : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 ≠ 0 := by
    rw [← h2]; exact pow_ne_zero 2 (dist_ne_zero.2 hAB)
  rw [tg_dsq]
  unfold tcx tcy
  rw [← sub_div, ← sub_div, div_pow, div_pow, h2, ← add_div, eq_div_iff hN]
  ring

/-- If `A ≠ B`, the `tcx A B` coordinate of `A` itself is `-(dist A B / 2)`: `A` lies half the distance `dist A B` from the midpoint of `AB`, on the negative side of the signed axis along `B - A`. -/
theorem tcx_A {A B : P} (hAB : A ≠ B) : tcx A B A = -(dist A B / 2) := by
  have h2 := tg_dAB A B
  unfold tcx
  rw [div_eq_iff (dist_ne_zero.2 hAB)]
  linear_combination (1 / 2 : ℝ) * h2

/-- If `A ≠ B`, the `tcx A B` coordinate of `B` itself is `dist A B / 2`: `B` lies half the distance `dist A B` from the midpoint of `AB`, on the positive side of the signed axis along `B - A`. -/
theorem tcx_B {A B : P} (hAB : A ≠ B) : tcx A B B = dist A B / 2 := by
  have h2 := tg_dAB A B
  unfold tcx
  rw [div_eq_iff (dist_ne_zero.2 hAB)]
  linear_combination (-1 / 2 : ℝ) * h2

/-- The `tcy A B` coordinate of `A` itself is `0`: `A` lies on the line through `A` and `B`, so it has no signed displacement along the normal of `AB`. -/
theorem tcy_A (A B : P) : tcy A B A = 0 := by
  unfold tcy
  rw [div_eq_zero_iff]; left; ring

/-- The `tcy A B` coordinate of `B` itself is `0`: `B` lies on the line through `A` and `B`, so it has no signed displacement along the normal of `AB`. -/
theorem tcy_B (A B : P) : tcy A B B = 0 := by
  unfold tcy
  rw [div_eq_zero_iff]; left; ring

/-- The `tcx A B` coordinate is affine along the segment from `p` to `D`: at the point `p + t • (D - p)` it equals `tcx A B p + t * (tcx A B D - tcx A B p)`, interpolating between the coordinates of `p` and `D` with parameter `t`. -/
theorem tcx_line (A B p D : P) (t : ℝ) :
    tcx A B (p + t • (D - p)) = tcx A B p + t * (tcx A B D - tcx A B p) := by
  unfold tcx
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The `tcy A B` coordinate is affine along the segment from `p` to `D`: at the point `p + t • (D - p)` it equals `tcy A B p + t * (tcy A B D - tcy A B p)`, interpolating between the coordinates of `p` and `D` with parameter `t`. -/
theorem tcy_line (A B p D : P) (t : ℝ) :
    tcy A B (p + t • (D - p)) = tcy A B p + t * (tcy A B D - tcy A B p) := by
  unfold tcy
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- Moving from `p` by `t • (B - A)`, parallel to `AB`, does not change the `tcy A B` coordinate: the normal coordinate of `p + t • (B - A)` is still `tcy A B p`. -/
theorem tcy_par (A B p : P) (t : ℝ) : tcy A B (p + t • (B - A)) = tcy A B p := by
  unfold tcy
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The point `A + B - D` is the reflection of `D` through the midpoint of `AB`, so its `tcx A B` coordinate is the negation of that of `D`: `tcx A B (A + B - D) = -tcx A B D`. -/
theorem tcx_refl (A B D : P) : tcx A B (A + B - D) = -tcx A B D := by
  unfold tcx
  simp only [PiLp.add_apply, PiLp.sub_apply]
  ring

theorem tcy_refl (A B D : P) : tcy A B (A + B - D) = -tcy A B D := by
  unfold tcy
  simp only [PiLp.add_apply, PiLp.sub_apply]
  ring

theorem tdA {A B : P} (hAB : A ≠ B) (p : P) :
    dist p A ^ 2 = (tcx A B p + dist A B / 2) ^ 2 + tcy A B p ^ 2 := by
  rw [tdist hAB, tcx_A hAB, tcy_A]; ring

theorem tdB {A B : P} (hAB : A ≠ B) (p : P) :
    dist p B ^ 2 = (tcx A B p - dist A B / 2) ^ 2 + tcy A B p ^ 2 := by
  rw [tdist hAB, tcx_B hAB, tcy_B]; ring

theorem tg_eqx {A B q : P} (hAB : A ≠ B) (hq : dist q A = dist q B) : tcx A B q = 0 := by
  have hd := dist_pos.2 hAB
  have h1 := tdA hAB q
  have h2 := tdB hAB q
  rw [hq] at h1
  have : (2 * dist A B) * tcx A B q = 0 := by linear_combination h2 - h1
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact h

theorem good_of_coord {A B q : P} (hAB : A ≠ B)
    (h : tcx A B q = 0 ∨ (|tcx A B q| + dist A B / 2) ^ 2 + tcy A B q ^ 2 < dist A B ^ 2) :
    TriGood A B q := by
  refine ⟨hAB, ?_⟩
  have hd := dist_pos.2 hAB
  have h1 := tdA hAB q
  have h2 := tdB hAB q
  rcases h with h | h
  · left
    apply tg_sq_eq dist_nonneg dist_nonneg
    rw [h1, h2, h]; ring
  · right
    have hx1 := le_abs_self (tcx A B q)
    have hx2 := neg_le_abs (tcx A B q)
    have k1 : dist q A ^ 2 < dist A B ^ 2 := by
      rw [h1]; nlinarith [sq_abs (tcx A B q), mul_le_mul_of_nonneg_left hx1 hd.le]
    have k2 : dist q B ^ 2 < dist A B ^ 2 := by
      rw [h2]; nlinarith [sq_abs (tcx A B q), mul_le_mul_of_nonneg_left hx2 hd.le]
    constructor
    · by_contra hc
      nlinarith [mul_self_le_mul_self hd.le (not_lt.1 hc)]
    · by_contra hc
      nlinarith [mul_self_le_mul_self hd.le (not_lt.1 hc)]

/-- The allowed destinations of a good robot, in coordinates. -/
theorem dest_cases {A B p D : P} (hg : TriGood A B p) (hD : D ∈ triDest A B p) :
    (tcx A B p = 0 ∧ tcx A B D = 0 ∧ tcy A B D ^ 2 = (Real.sqrt 3 / 2 * dist A B) ^ 2 ∧
      0 ≤ tcy A B p * tcy A B D) ∨
    (tcx A B p ≠ 0 ∧ tcx A B D = 0 ∧ tcy A B D = tcy A B p ∧
      (|tcx A B p| + dist A B / 2) ^ 2 + tcy A B p ^ 2 < dist A B ^ 2) := by
  obtain ⟨hAB, hg2⟩ := hg
  have hd : 0 < dist A B := dist_pos.2 hAB
  have hh : (Real.sqrt 3 / 2 * dist A B) ^ 2 = 3 / 4 * dist A B ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hpA := tdA hAB p
  have hpB := tdB hAB p
  unfold triDest at hD
  by_cases c1 : dist A B = dist A p ∧ dist A B = dist B p
  · rw [ite_eq_left c1, Set.mem_singleton_iff] at hD
    left
    rw [hD]
    have hx : tcx A B p = 0 :=
      tg_eqx hAB (by rw [dist_comm p A, dist_comm p B, ← c1.1, ← c1.2])
    have hy : tcy A B p ^ 2 = (Real.sqrt 3 / 2 * dist A B) ^ 2 := by
      have e := hpA
      rw [dist_comm p A, ← c1.1, hx] at e
      rw [hh]
      linear_combination -e
    exact ⟨hx, hx, hy, mul_self_nonneg _⟩
  · rw [ite_eq_right c1] at hD
    by_cases c2 : dist p A = dist p B
    · rw [ite_eq_left c2] at hD
      obtain ⟨h1, h2, hmin⟩ := hD
      left
      have hx := tg_eqx hAB c2
      have hxD := tg_eqx hAB (q := D) (by rw [h1, h2])
      have hyD : tcy A B D ^ 2 = (Real.sqrt 3 / 2 * dist A B) ^ 2 := by
        have e := tdA hAB D
        rw [h1, hxD] at e
        rw [hh]
        linear_combination -e
      have hEA : dist (A + B - D) A = dist A B := by
        apply tg_sq_eq dist_nonneg dist_nonneg
        rw [tdA hAB, tcx_refl, tcy_refl, hxD]
        linear_combination hyD + hh
      have hEB : dist (A + B - D) B = dist A B := by
        apply tg_sq_eq dist_nonneg dist_nonneg
        rw [tdB hAB, tcx_refl, tcy_refl, hxD]
        linear_combination hyD + hh
      have hE := hmin (A + B - D) hEA hEB
      have hsq := mul_self_le_mul_self dist_nonneg hE
      have q1 := tdist hAB p D
      have q2 := tdist hAB p (A + B - D)
      rw [tcx_refl, tcy_refl] at q2
      rw [hx, hxD] at q1 q2
      exact ⟨hx, hxD, hyD, by nlinarith⟩
    · rw [ite_eq_right c2] at hD
      have c3 := hg2.resolve_left c2
      rw [ite_eq_left c3] at hD
      obtain ⟨hDe, s, rfl⟩ := hD
      right
      refine ⟨fun hx => c2 ?_, tg_eqx hAB hDe, tcy_par A B p s, ?_⟩
      · apply tg_sq_eq dist_nonneg dist_nonneg
        rw [hpA, hpB, hx]; ring
      · have a1 := mul_self_lt_mul_self dist_nonneg c3.1
        have a2 := mul_self_lt_mul_self dist_nonneg c3.2
        rcases abs_cases (tcx A B p) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

theorem tg_step1 (y h t : ℝ) (hy : 0 ≤ y) (hh : 0 ≤ h) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    abs (|y + t * (h - y)| - h) = abs (|y| - h) - t * |h - y| := by
  have hq : 0 ≤ y + t * (h - y) := by
    nlinarith [mul_nonneg ht0 hh, mul_nonneg (sub_nonneg.2 ht1) hy]
  rw [abs_of_nonneg hq, abs_of_nonneg hy, show y + t * (h - y) - h = (1 - t) * (y - h) by ring,
    abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t), abs_sub_comm h y]
  ring

theorem tg_step2 (y yD h t : ℝ) (hh : 0 < h) (hD : yD = h ∨ yD = -h) (hy : 0 ≤ y * yD)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    abs (|y + t * (yD - y)| - h) = abs (|y| - h) - t * |yD - y| := by
  rcases hD with hD | hD <;> rw [hD] at hy ⊢
  · have hy0 : 0 ≤ y := by nlinarith
    exact tg_step1 y h t hy0 hh.le ht0 ht1
  · have hy0 : 0 ≤ -y := by nlinarith
    have k := tg_step1 (-y) h t hy0 hh.le ht0 ht1
    rw [show y + t * (-h - y) = -(-y + t * (h - -y)) by ring, abs_neg,
      show -h - y = -(h - -y) by ring, abs_neg, ← abs_neg y]
    exact k

open Classical in
/-- The potential of the robot at `p`: its distance to the bisector of `AB`, its height
mismatch with the equilateral apex, and `1` while it is off the bisector. -/
noncomputable def triPot (A B p : P) : ℝ :=
  |tcx A B p| + abs (|tcy A B p| - Real.sqrt 3 / 2 * dist A B) +
    (if tcx A B p = 0 then 0 else 1)

/-- **The potential of the moving robot**: nonnegative, it decreases along every allowed move by
the distance travelled (and the moving robot stays good), a move that reaches its destination
lowers it by at least `1` or makes it `0`, and it is `0` only on the equilateral triangle. -/
theorem exists_triPot (A B : P) : ∃ Φ : P → ℝ, (∀ p, 0 ≤ Φ p) ∧
    (∀ p D, TriGood A B p → D ∈ triDest A B p → ∀ q ∈ segment ℝ p D,
      TriGood A B q ∧ Φ q ≤ Φ p - dist p q) ∧
    (∀ p D, TriGood A B p → D ∈ triDest A B p → Φ D ≤ Φ p - 1 ∨ Φ D = 0) ∧
    (∀ p, TriGood A B p → Φ p = 0 → dist A B = dist A p ∧ dist A B = dist B p) := by
  refine ⟨triPot A B, fun p => ?_, ?_, ?_, ?_⟩
  · unfold triPot
    split_ifs <;> positivity
  · intro p D hg hD q hq
    have hAB := hg.1
    have hd := dist_pos.2 hAB
    have hh0 : 0 < Real.sqrt 3 / 2 * dist A B := by positivity
    rw [segment_eq_image'] at hq
    obtain ⟨t, ⟨ht0, ht1⟩, hqt⟩ := hq
    have hq' : q = p + t • (D - p) := hqt.symm
    subst hq'
    have hxq := tcx_line A B p D t
    have hyq := tcy_line A B p D t
    have hdist := tdist hAB p (p + t • (D - p))
    rcases dest_cases hg hD with ⟨hx, hxD, hyD, hsg⟩ | ⟨hx, hxD, hyD, hlt⟩
    · have hxq0 : tcx A B (p + t • (D - p)) = 0 := by rw [hxq, hx, hxD]; ring
      refine ⟨good_of_coord hAB (Or.inl hxq0), ?_⟩
      have hpq : dist p (p + t • (D - p)) = t * |tcy A B D - tcy A B p| := by
        apply tg_sq_eq dist_nonneg (mul_nonneg ht0 (abs_nonneg _))
        rw [hdist, hx, hxq0, hyq, mul_pow, sq_abs]; ring
      have hyD' : tcy A B D = Real.sqrt 3 / 2 * dist A B ∨
          tcy A B D = -(Real.sqrt 3 / 2 * dist A B) := by
        have : (tcy A B D - Real.sqrt 3 / 2 * dist A B) *
            (tcy A B D + Real.sqrt 3 / 2 * dist A B) = 0 := by linear_combination hyD
        rcases mul_eq_zero.1 this with h1 | h1
        · left; linarith
        · right; linarith
      have Pq : triPot A B (p + t • (D - p)) =
          abs (|tcy A B (p + t • (D - p))| - Real.sqrt 3 / 2 * dist A B) := by
        unfold triPot; rw [hxq0, abs_zero, ite_eq_left rfl, zero_add, add_zero]
      have Pp : triPot A B p = abs (|tcy A B p| - Real.sqrt 3 / 2 * dist A B) := by
        unfold triPot; rw [hx, abs_zero, ite_eq_left rfl, zero_add, add_zero]
      rw [Pq, Pp, hpq, hyq]
      exact (tg_step2 _ _ _ _ hh0 hyD' hsg ht0 ht1).le
    · have hxq' : tcx A B (p + t • (D - p)) = (1 - t) * tcx A B p := by rw [hxq, hxD]; ring
      have hyq' : tcy A B (p + t • (D - p)) = tcy A B p := by rw [hyq, hyD]; ring
      have hpq : dist p (p + t • (D - p)) = t * |tcx A B p| := by
        apply tg_sq_eq dist_nonneg (mul_nonneg ht0 (abs_nonneg _))
        rw [hdist, hxq', hyq', mul_pow, sq_abs]; ring
      have habs : |tcx A B (p + t • (D - p))| = (1 - t) * |tcx A B p| := by
        rw [hxq', abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
      constructor
      · apply good_of_coord hAB
        by_cases h0 : tcx A B (p + t • (D - p)) = 0
        · exact Or.inl h0
        · right
          rw [habs, hyq']
          nlinarith [mul_nonneg (mul_nonneg ht0 (abs_nonneg (tcx A B p)))
            (add_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - t) (abs_nonneg (tcx A B p)))
              hd.le)]
      · have e : (1 - t) * |tcx A B p| = |tcx A B p| - t * |tcx A B p| := by ring
        unfold triPot
        rw [ite_eq_right hx, habs, hyq', hpq]
        split_ifs <;> linarith
  · intro p D hg hD
    have hAB := hg.1
    have hd := dist_pos.2 hAB
    have hh0 : 0 < Real.sqrt 3 / 2 * dist A B := by positivity
    rcases dest_cases hg hD with ⟨hx, hxD, hyD, _⟩ | ⟨hx, hxD, hyD, _⟩
    · right
      have habsD : |tcy A B D| = Real.sqrt 3 / 2 * dist A B :=
        tg_sq_eq (abs_nonneg _) hh0.le (by rw [sq_abs]; exact hyD)
      unfold triPot
      rw [hxD, habsD]
      simp
    · left
      unfold triPot
      rw [hxD, hyD, ite_eq_left (rfl : (0 : ℝ) = 0), ite_eq_right hx, abs_zero]
      linarith [abs_nonneg (tcx A B p)]
  · intro p hg h0
    have hAB := hg.1
    have hh : (Real.sqrt 3 / 2 * dist A B) ^ 2 = 3 / 4 * dist A B ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    unfold triPot at h0
    have hx : tcx A B p = 0 := by
      by_contra hx
      rw [ite_eq_right hx] at h0
      linarith [abs_nonneg (tcx A B p),
        abs_nonneg (|tcy A B p| - Real.sqrt 3 / 2 * dist A B)]
    rw [hx, ite_eq_left (rfl : (0 : ℝ) = 0), abs_zero] at h0
    have hy : |tcy A B p| = Real.sqrt 3 / 2 * dist A B := by
      have h1 : abs (|tcy A B p| - Real.sqrt 3 / 2 * dist A B) = 0 := by
        linarith [abs_nonneg (|tcy A B p| - Real.sqrt 3 / 2 * dist A B)]
      rw [abs_eq_zero, sub_eq_zero] at h1
      exact h1
    have hy2 : tcy A B p ^ 2 = 3 / 4 * dist A B ^ 2 := by rw [← sq_abs, hy, hh]
    constructor
    · rw [dist_comm A p]
      symm
      apply tg_sq_eq dist_nonneg dist_nonneg
      rw [tdA hAB, hx, hy2]; ring
    · rw [dist_comm B p]
      symm
      apply tg_sq_eq dist_nonneg dist_nonneg
      rw [tdB hAB, hx, hy2]; ring

/-- **Every configuration of three distinct robots has a good labeling.** -/
theorem exists_triGood_perm {c : Config 3} (hc : Function.Injective c) :
    ∃ σ : Equiv.Perm (Fin 3), TriGood (c (σ 0)) (c (σ 1)) (c (σ 2)) := by
  have n01 : c 0 ≠ c 1 := hc.ne (by decide)
  have n02 : c 0 ≠ c 2 := hc.ne (by decide)
  have n12 : c 1 ≠ c 2 := hc.ne (by decide)
  have d10 := dist_comm (c 1) (c 0)
  have d20 := dist_comm (c 2) (c 0)
  have d21 := dist_comm (c 2) (c 1)
  have g1 : TriGood (c 0) (c 1) (c 2) →
      ∃ σ : Equiv.Perm (Fin 3), TriGood (c (σ 0)) (c (σ 1)) (c (σ 2)) :=
    fun h => ⟨Equiv.refl _, h⟩
  have g2 : TriGood (c 2) (c 1) (c 0) →
      ∃ σ : Equiv.Perm (Fin 3), TriGood (c (σ 0)) (c (σ 1)) (c (σ 2)) := fun h =>
    ⟨Equiv.swap 0 2, by
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide)
          (show (1 : Fin 3) ≠ 2 by decide)]
      exact h⟩
  have g3 : TriGood (c 0) (c 2) (c 1) →
      ∃ σ : Equiv.Perm (Fin 3), TriGood (c (σ 0)) (c (σ 1)) (c (σ 2)) := fun h =>
    ⟨Equiv.swap 1 2, by
      rw [Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide)
          (show (0 : Fin 3) ≠ 2 by decide), Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact h⟩
  by_cases e1 : dist (c 0) (c 2) = dist (c 1) (c 2)
  · exact g1 ⟨n01, Or.inl (by linarith)⟩
  by_cases e2 : dist (c 0) (c 1) = dist (c 0) (c 2)
  · exact g2 ⟨n12.symm, Or.inl (by linarith)⟩
  by_cases e3 : dist (c 0) (c 1) = dist (c 1) (c 2)
  · exact g3 ⟨n02, Or.inl (by linarith)⟩
  rcases lt_or_gt_of_ne e1 with x1 | x1 <;> rcases lt_or_gt_of_ne e2 with x2 | x2 <;>
    rcases lt_or_gt_of_ne e3 with x3 | x3
  all_goals first
    | exact g1 ⟨n01, Or.inr ⟨by linarith, by linarith⟩⟩
    | exact g2 ⟨n12.symm, Or.inr ⟨by linarith, by linarith⟩⟩
    | exact g3 ⟨n02, Or.inr ⟨by linarith, by linarith⟩⟩

/-! ## The equilateral triangle as a regular `3`-gon -/

theorem tg_P_ext {u w : P} (h0 : u 0 = w 0) (h1 : u 1 = w 1) : u = w := by
  ext j; fin_cases j <;> simpa

theorem tg_vec (g : P) {x y x' y' : ℝ} (hx : x = x') (hy : y = y') :
    g + !₂[x, y] = g + !₂[x', y'] := by
  rw [hx, hy]

theorem tg_v0 (g : P) (r θ a b : ℝ) (hc : r * Real.cos θ = a) (hs : r * Real.sin θ = b) :
    Specs.ngonVertex g r θ (0 : Fin 3) = g + !₂[a, b] := by
  have k : ∀ x y : ℝ, y = x → θ + y = θ + x := fun x y hy => by rw [hy]
  simp only [Specs.ngonVertex]
  rw [k 0 _ (by simp), add_zero, hc, hs]

theorem tg_v1 (g : P) (r θ a b : ℝ) (hc : r * Real.cos θ = a) (hs : r * Real.sin θ = b) :
    Specs.ngonVertex g r θ (1 : Fin 3) =
      g + !₂[-a / 2 - Real.sqrt 3 / 2 * b, -b / 2 + Real.sqrt 3 / 2 * a] := by
  have k : ∀ x y : ℝ, y = x → θ + y = θ + x := fun x y hy => by rw [hy]
  simp only [Specs.ngonVertex]
  rw [k (Real.pi - Real.pi / 3) _ (by simp; ring)]
  have X : r * Real.cos (θ + (Real.pi - Real.pi / 3)) = -a / 2 - Real.sqrt 3 / 2 * b := by
    rw [Real.cos_add, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    linear_combination (-1 / 2 : ℝ) * hc - (Real.sqrt 3 / 2) * hs
  have Y : r * Real.sin (θ + (Real.pi - Real.pi / 3)) = -b / 2 + Real.sqrt 3 / 2 * a := by
    rw [Real.sin_add, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    linear_combination (-1 / 2 : ℝ) * hs + (Real.sqrt 3 / 2) * hc
  rw [X, Y]

theorem tg_v2 (g : P) (r θ a b : ℝ) (hc : r * Real.cos θ = a) (hs : r * Real.sin θ = b) :
    Specs.ngonVertex g r θ (2 : Fin 3) =
      g + !₂[-a / 2 + Real.sqrt 3 / 2 * b, -b / 2 - Real.sqrt 3 / 2 * a] := by
  have k : ∀ x y : ℝ, y = x → θ + y = θ + x := fun x y hy => by rw [hy]
  simp only [Specs.ngonVertex]
  rw [k (Real.pi / 3 + Real.pi) _ (by simp; ring)]
  have X : r * Real.cos (θ + (Real.pi / 3 + Real.pi)) = -a / 2 + Real.sqrt 3 / 2 * b := by
    rw [Real.cos_add, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    linear_combination (-1 / 2 : ℝ) * hc + (Real.sqrt 3 / 2) * hs
  have Y : r * Real.sin (θ + (Real.pi / 3 + Real.pi)) = -b / 2 - Real.sqrt 3 / 2 * a := by
    rw [Real.sin_add, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    linear_combination (-1 / 2 : ℝ) * hs - (Real.sqrt 3 / 2) * hc
  rw [X, Y]

/-- Three points around a centre `g`, at offsets `(a, b)`, `(e, f)` and minus their sum, with
equal pairwise distances, are a regular `3`-gon. -/
theorem tg_reg3 (c : Config 3) (g : P) (a b e f : ℝ)
    (h0 : c 0 = g + !₂[a, b]) (h1 : c 1 = g + !₂[e, f]) (h2 : c 2 = g + !₂[-(a + e), -(b + f)])
    (E1 : (a - e) ^ 2 + (b - f) ^ 2 = (2 * a + e) ^ 2 + (2 * b + f) ^ 2)
    (E2 : (a - e) ^ 2 + (b - f) ^ 2 = (a + 2 * e) ^ 2 + (b + 2 * f) ^ 2)
    (E0 : 0 < (a - e) ^ 2 + (b - f) ^ 2) : IsRegularPolygon c := by
  have hD : a * e + b * f = -(a ^ 2 + b ^ 2) / 2 := by linear_combination (-1 / 6 : ℝ) * E1
  have hM : e ^ 2 + f ^ 2 = a ^ 2 + b ^ 2 := by
    linear_combination (1 / 3 : ℝ) * E1 - (1 / 3 : ℝ) * E2
  have h3N : (a - e) ^ 2 + (b - f) ^ 2 = 3 * (a ^ 2 + b ^ 2) := by
    linear_combination hM - 2 * hD
  have hN : 0 < a ^ 2 + b ^ 2 := by linarith
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hC2 : (a * f - b * e) ^ 2 = 3 / 4 * (a ^ 2 + b ^ 2) ^ 2 := by
    linear_combination (a ^ 2 + b ^ 2) * hM - (a * e + b * f - (a ^ 2 + b ^ 2) / 2) * hD
  have hC : a * f - b * e = Real.sqrt 3 / 2 * (a ^ 2 + b ^ 2) ∨
      a * f - b * e = -(Real.sqrt 3 / 2 * (a ^ 2 + b ^ 2)) := by
    have : (a * f - b * e - Real.sqrt 3 / 2 * (a ^ 2 + b ^ 2)) *
        (a * f - b * e + Real.sqrt 3 / 2 * (a ^ 2 + b ^ 2)) = 0 := by
      linear_combination hC2 - ((a ^ 2 + b ^ 2) ^ 2 / 4) * hs
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  set z : ℂ := ⟨a, b⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h
    have e0 := congrArg Complex.re h
    have e1 := congrArg Complex.im h
    simp [hz] at e0 e1
    rw [e0, e1] at hN
    norm_num at hN
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  have hc : ‖z‖ * Real.cos (Complex.arg z) = a := by
    rw [Complex.cos_arg hz0, mul_div_cancel₀ _ hn]
  have hs' : ‖z‖ * Real.sin (Complex.arg z) = b := by
    rw [Complex.sin_arg, mul_div_cancel₀ _ hn]
  rcases hC with hC | hC
  · have he : e = -a / 2 - Real.sqrt 3 / 2 * b := by
      have : (e - (-a / 2 - Real.sqrt 3 / 2 * b)) * (a ^ 2 + b ^ 2) = 0 := by
        linear_combination a * hD - b * hC
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hN.ne'
    have hf : f = -b / 2 + Real.sqrt 3 / 2 * a := by
      have : (f - (-b / 2 + Real.sqrt 3 / 2 * a)) * (a ^ 2 + b ^ 2) = 0 := by
        linear_combination b * hD + a * hC
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hN.ne'
    refine ⟨g, ‖z‖, Complex.arg z, Equiv.refl _, norm_pos_iff.2 hz0, ?_⟩
    intro i
    fin_cases i
    · show c 0 = Specs.ngonVertex g ‖z‖ (Complex.arg z) 0
      rw [h0, tg_v0 g _ _ a b hc hs']
    · show c 1 = Specs.ngonVertex g ‖z‖ (Complex.arg z) 1
      rw [h1, tg_v1 g _ _ a b hc hs']
      exact tg_vec g he hf
    · show c 2 = Specs.ngonVertex g ‖z‖ (Complex.arg z) 2
      rw [h2, tg_v2 g _ _ a b hc hs']
      exact tg_vec g (by rw [he]; ring) (by rw [hf]; ring)
  · have he : e = -a / 2 + Real.sqrt 3 / 2 * b := by
      have : (e - (-a / 2 + Real.sqrt 3 / 2 * b)) * (a ^ 2 + b ^ 2) = 0 := by
        linear_combination a * hD - b * hC
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hN.ne'
    have hf : f = -b / 2 - Real.sqrt 3 / 2 * a := by
      have : (f - (-b / 2 - Real.sqrt 3 / 2 * a)) * (a ^ 2 + b ^ 2) = 0 := by
        linear_combination b * hD + a * hC
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hN.ne'
    refine ⟨g, ‖z‖, Complex.arg z, Equiv.swap 1 2, norm_pos_iff.2 hz0, ?_⟩
    intro i
    fin_cases i
    · show c (Equiv.swap (1 : Fin 3) 2 0) = Specs.ngonVertex g ‖z‖ (Complex.arg z) 0
      rw [Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide)
        (show (0 : Fin 3) ≠ 2 by decide), h0, tg_v0 g _ _ a b hc hs']
    · show c (Equiv.swap (1 : Fin 3) 2 1) = Specs.ngonVertex g ‖z‖ (Complex.arg z) 1
      rw [Equiv.swap_apply_left, h2, tg_v1 g _ _ a b hc hs']
      exact tg_vec g (by rw [he]; ring) (by rw [hf]; ring)
    · show c (Equiv.swap (1 : Fin 3) 2 2) = Specs.ngonVertex g ‖z‖ (Complex.arg z) 2
      rw [Equiv.swap_apply_right, h1, tg_v2 g _ _ a b hc hs']
      exact tg_vec g he hf

/-- **An equilateral triangle is a regular `3`-gon.** -/
theorem isRegularPolygon_of_equilateral {c : Config 3} (h01 : c 0 ≠ c 1)
    (h₁ : dist (c 0) (c 1) = dist (c 0) (c 2)) (h₂ : dist (c 0) (c 1) = dist (c 1) (c 2)) :
    IsRegularPolygon c := by
  have E1 : (c 0 0 - c 1 0) ^ 2 + (c 0 1 - c 1 1) ^ 2 =
      (c 0 0 - c 2 0) ^ 2 + (c 0 1 - c 2 1) ^ 2 := by
    rw [← tg_dsq (c 0) (c 1), ← tg_dsq (c 0) (c 2), h₁]
  have E2 : (c 0 0 - c 1 0) ^ 2 + (c 0 1 - c 1 1) ^ 2 =
      (c 1 0 - c 2 0) ^ 2 + (c 1 1 - c 2 1) ^ 2 := by
    rw [← tg_dsq (c 0) (c 1), ← tg_dsq (c 1) (c 2), h₂]
  have E0 : 0 < (c 0 0 - c 1 0) ^ 2 + (c 0 1 - c 1 1) ^ 2 := by
    rw [← tg_dsq (c 0) (c 1)]
    exact pow_pos (dist_pos.2 h01) 2
  apply tg_reg3 c !₂[(c 0 0 + c 1 0 + c 2 0) / 3, (c 0 1 + c 1 1 + c 2 1) / 3]
    (c 0 0 - (c 0 0 + c 1 0 + c 2 0) / 3) (c 0 1 - (c 0 1 + c 1 1 + c 2 1) / 3)
    (c 1 0 - (c 0 0 + c 1 0 + c 2 0) / 3) (c 1 1 - (c 0 1 + c 1 1 + c 2 1) / 3)
  · apply tg_P_ext <;> simp
  · apply tg_P_ext <;> simp
  · apply tg_P_ext <;> simp <;> ring
  · linear_combination E1
  · linear_combination E2
  · nlinarith [E0]

end MobilityMatters.Survey.UniformCircleFormation.AsyncTriangleGeom
