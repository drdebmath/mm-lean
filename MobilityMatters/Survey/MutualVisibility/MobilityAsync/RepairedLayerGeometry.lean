module

public import MobilityMatters.Plane.Robots
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# Plane geometry for the repaired one-layer program: the width lemma and the convex chain

Hub task 6909, stage 1, part (i).  The program served here is a **program of our own, not the one of
[Pramanick2026Mutual]** (publisher PDF, pp. 470-486; Theorem 1, p. 486).  It replaces the last step
of the paper's first part (p. 476) and Alg. 3 (pp. 479-482).  This file holds only geometry: no
program and no scheduler.

* **The width lemma** (`width_hidden`).  A robot bounds its step by the triangles that it spans with
  the robots it sees.  The bound also holds for the triangles with hidden robots.
* **Small displacements** (`Small`, `small_of_width`).  Robots that move at most a sixteenth of the
  width they saw, from positions that were already displaced (stale Looks), stay `Small`: distinct
  points stay distinct and non-collinear triples stay non-collinear, with the same orientation up to
  a bounded error (`small_perturb`, `small_ne`, `small_cr_ne`).
* **The convex chain** (`chain_ne`, `chain_strict`).  Three robots of one start edge, in order, of
  which the middle one rises less than its neighbours allow, are not on a line.

| source | Lean name | status |
|---|---|---|
| own (contract of #6909, part B), the width lemma | `width_hidden` | PROVED |
| own, all displacements stay small | `small_of_width`, `small_ne`, `small_cr_ne` | PROVED |
| own, the chain on one edge | `chain_ne`, `chain_strict`, `order_kept` | PROVED |
| own, supporting directions of a one-layer start | `exists_supp`, `mem_frontier_of_supp`, `supp_of_between` | PROVED |
| p. 486 Theorem 1, the survey row | none | STATED ONLY elsewhere; not proved here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer

open MobilityMatters.Plane

noncomputable section

/-! ## The wedge product and the oriented area -/

/-- The wedge product (determinant) of two vectors of the plane. -/
def wedge (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Twice the oriented area of the triangle `a b c`; it is `0` exactly for collinear points. -/
def cr (a b c : P) : ℝ := wedge (b - a) (c - a)

theorem wedge_add_right (n u v : P) : wedge n (u + v) = wedge n u + wedge n v := by
  simp [wedge]; ring

theorem wedge_sub_right (n u v : P) : wedge n (u - v) = wedge n u - wedge n v := by
  simp [wedge]; ring

theorem wedge_smul_right (n u : P) (r : ℝ) : wedge n (r • u) = r * wedge n u := by
  simp [wedge]; ring

theorem norm_sq_coord (u : P) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]

/-- The scalar product in coordinates. -/
def dotc (u v : P) : ℝ := u 0 * v 0 + u 1 * v 1

theorem wedge_dot_sq (u v : P) : wedge u v ^ 2 + dotc u v ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
  rw [mul_pow, norm_sq_coord, norm_sq_coord]; simp only [wedge, dotc]; ring

theorem abs_wedge_le (u v : P) : |wedge u v| ≤ ‖u‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith [wedge_dot_sq u v, sq_nonneg (dotc u v)]

theorem abs_dotc_le (u v : P) : |dotc u v| ≤ ‖u‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith [wedge_dot_sq u v, sq_nonneg (wedge u v)]

theorem cr_swap (a b c : P) : cr a c b = -cr a b c := by simp [cr, wedge]; ring

theorem cr_rot (a b c : P) : cr b c a = cr a b c := by simp [cr, wedge]; ring

theorem abs_cr_swap (a b c : P) : |cr a c b| = |cr a b c| := by rw [cr_swap, abs_neg]

theorem abs_cr_le (a b c : P) : |cr a b c| ≤ dist a b * dist a c := by
  rw [dist_comm a b, dist_comm a c, dist_eq_norm, dist_eq_norm]; exact abs_wedge_le _ _

/-- Three points on one line of direction `n` are collinear. -/
theorem cr_eq_zero {n a b c : P} (hn : n ≠ 0) (hb : wedge n b = wedge n a)
    (hc : wedge n c = wedge n a) : cr a b c = 0 := by
  have h : 0 < ‖n‖ ^ 2 := by positivity
  rw [norm_sq_coord] at h
  have hb' : n 0 * (b 1 - a 1) - n 1 * (b 0 - a 0) = 0 := by simp only [wedge] at hb; linarith
  have hc' : n 0 * (c 1 - a 1) - n 1 * (c 0 - a 0) = 0 := by simp only [wedge] at hc; linarith
  have e : (n 0 ^ 2 + n 1 ^ 2) * cr a b c = 0 := by
    simp only [cr, wedge, PiLp.sub_apply]
    linear_combination (n 0 * (b 0 - a 0) + n 1 * (b 1 - a 1)) * hc' -
      (n 0 * (c 0 - a 0) + n 1 * (c 1 - a 1)) * hb'
  exact (mul_eq_zero.1 e).resolve_left h.ne'

/-! ## Small displacements keep every non-collinear triple -/

variable {k : ℕ}

/-- The start is not on one line. -/
def NonLinear (s : Config k) : Prop := ∃ a b c, cr (s a) (s b) (s c) ≠ 0

/-- `q` is a **small displacement** of robot `i`: its distance from the start point of `i`, times
each side at `i` of a non-collinear start triple, is at most a tenth of (twice) its area. -/
def Small (s : Config k) (i : Fin k) (q : P) : Prop :=
  ∀ j l, cr (s i) (s j) (s l) ≠ 0 →
    10 * (‖q - s i‖ * dist (s i) (s j)) ≤ |cr (s i) (s j) (s l)|

theorem small_self (s : Config k) (i : Fin k) : Small s i (s i) := fun j l _ => by simp

/-- Off every line through two robots of a non-collinear start there is a robot. -/
theorem exists_off_line {s : Config k} (hs : NonLinear s) {i j : Fin k} (hij : s i ≠ s j) :
    ∃ l, cr (s i) (s j) (s l) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨a, b, c, hc⟩ := hs
  have key : ∀ l, wedge (s j - s i) (s l) = wedge (s j - s i) (s i) := fun l => by
    have := h l; rw [cr, wedge_sub_right] at this; linarith
  exact hc (cr_eq_zero (sub_ne_zero.2 hij.symm) ((key b).trans (key a).symm)
    ((key c).trans (key a).symm))

/-- A small displacement is at most a tenth of the distance to any other robot. -/
theorem Small.le_dist {s : Config k} (hs : NonLinear s) {i : Fin k} {q : P} (h : Small s i q)
    {j : Fin k} (hij : s i ≠ s j) : 10 * ‖q - s i‖ ≤ dist (s i) (s j) := by
  obtain ⟨l, hl⟩ := exists_off_line hs hij
  have hl' : cr (s i) (s l) (s j) ≠ 0 := by rw [cr_swap]; simpa using hl
  have h1 := h l j hl'
  have h2 := abs_cr_le (s i) (s l) (s j)
  have h3 : 0 < dist (s i) (s l) := by
    rcases (dist_nonneg (x := s i) (y := s l)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at h2
      exact absurd (abs_nonpos_iff.1 h2) hl'
    · exact h0
  have : dist (s i) (s l) * (10 * ‖q - s i‖) ≤ dist (s i) (s l) * dist (s i) (s j) := by linarith
  exact le_of_mul_le_mul_left this h3

theorem dist_move (a b u v : P) : |dist (a + u) (b + v) - dist a b| ≤ ‖u‖ + ‖v‖ := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [show a + u - (b + v) - (a - b) = u - v by abel]
  exact norm_sub_le _ _

/-- The arithmetic of `cr_perturb`: three first-order and three second-order terms. -/
theorem six_terms {C a b c d e f : ℝ} (l1 : |a| ≤ 2 * C / 10) (l2 : |b| ≤ 2 * C / 10)
    (l3 : |c| ≤ 2 * C / 10) (q1 : |d| ≤ C / 100) (q2 : |e| ≤ C / 100) (q3 : |f| ≤ C / 100) :
    |a + b + c + d + e + f| ≤ 63 / 100 * C ∧
      (a = 0 → d = 0 → f = 0 → |a + b + c + d + e + f| ≤ 41 / 100 * C) := by
  rw [abs_le] at l1 l2 l3 q1 q2 q3
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  rintro rfl rfl rfl
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A first-order term of `cr_perturb`. -/
theorem first_order {u x y z : P} {C : ℝ} (h1 : 10 * (‖u‖ * dist x y) ≤ C)
    (h2 : 10 * (‖u‖ * dist x z) ≤ C) : |wedge u (y - z)| ≤ 2 * C / 10 := by
  refine (abs_wedge_le _ _).trans ?_
  rw [← dist_eq_norm]
  have t := dist_triangle y x z
  rw [dist_comm y x] at t
  have := mul_le_mul_of_nonneg_left t (norm_nonneg u)
  linarith

/-- A second-order term of `cr_perturb`: the displacement `v` at `y` is at most a tenth of the side
`x y`, on which the bound of `u` is read. -/
theorem second_order {u v x y z : P} {C : ℝ} (hC : |cr y z x| = C) (h0 : 0 < C)
    (h1 : 10 * (‖u‖ * dist x y) ≤ C) (h2 : 10 * (‖v‖ * dist y z) ≤ C) :
    |wedge u v| ≤ C / 100 := by
  have k := abs_cr_le y z x
  rw [hC, dist_comm y x] at k
  have p : 0 < dist y z := by
    rcases (dist_nonneg (x := y) (y := z)).eq_or_lt with h | h
    · rw [← h, zero_mul] at k; linarith
    · exact h
  have dv : 10 * ‖v‖ ≤ dist x y := le_of_mul_le_mul_right (a := dist y z) (by linarith) p
  have := mul_le_mul_of_nonneg_left dv (norm_nonneg u)
  exact (abs_wedge_le u v).trans (by linarith)

/-- **Perturbation of a triple.** -/
theorem cr_perturb {a b c u v w : P} {C : ℝ} (hC : |cr a b c| = C) (h0 : 0 < C)
    (u1 : 10 * (‖u‖ * dist a b) ≤ C) (u2 : 10 * (‖u‖ * dist a c) ≤ C)
    (v1 : 10 * (‖v‖ * dist b a) ≤ C) (v2 : 10 * (‖v‖ * dist b c) ≤ C)
    (w1 : 10 * (‖w‖ * dist c a) ≤ C) (w2 : 10 * (‖w‖ * dist c b) ≤ C) :
    |cr (a + u) (b + v) (c + w) - cr a b c| ≤ 63 / 100 * C ∧
      (u = 0 → |cr (a + u) (b + v) (c + w) - cr a b c| ≤ 41 / 100 * C) := by
  have c2 : |cr b c a| = C := by rw [cr_rot, hC]
  have c4 : |cr c a b| = C := by rw [cr_rot, c2]
  have e : cr (a + u) (b + v) (c + w) - cr a b c =
      wedge u (b - c) + wedge v (c - a) + wedge w (a - b) + wedge u v + wedge v w + wedge w u := by
    simp only [cr, wedge, PiLp.sub_apply, PiLp.add_apply]; ring
  have h := six_terms (first_order u1 u2) (first_order v2 v1) (first_order w1 w2)
    (second_order c2 h0 u1 v2) (second_order c4 h0 v2 w1) (second_order hC h0 w1 u1)
  rw [e]
  refine ⟨h.1, fun hu => h.2 ?_ ?_ ?_⟩ <;> simp [hu, wedge]

/-- The perturbation bounds for a start triple. -/
theorem small_perturb {s q : Config k} (hq : ∀ j, Small s j (q j)) {a b c : Fin k}
    (h : cr (s a) (s b) (s c) ≠ 0) :
    |cr (q a) (q b) (q c) - cr (s a) (s b) (s c)| ≤ 63 / 100 * |cr (s a) (s b) (s c)| ∧
      (q a = s a → |cr (q a) (q b) (q c) - cr (s a) (s b) (s c)| ≤
        41 / 100 * |cr (s a) (s b) (s c)|) := by
  have e : ∀ j, q j = s j + (q j - s j) := fun j => by abel
  have h1 : cr (s a) (s c) (s b) ≠ 0 := by rw [cr_swap]; simpa using h
  have h2 : cr (s b) (s c) (s a) ≠ 0 := by rwa [cr_rot]
  have h3 : cr (s b) (s a) (s c) ≠ 0 := by rw [cr_swap]; simpa using h2
  have h4 : cr (s c) (s a) (s b) ≠ 0 := by rwa [cr_rot]
  have h5 : cr (s c) (s b) (s a) ≠ 0 := by rw [cr_swap]; simpa using h4
  have b1 := hq a c b h1
  have b2 := hq b c a h2
  have b3 := hq b a c h3
  have b4 := hq c a b h4
  have b5 := hq c b a h5
  rw [abs_cr_swap] at b1
  rw [cr_rot] at b2
  rw [abs_cr_swap (s b) (s c), cr_rot] at b3
  rw [cr_rot, cr_rot] at b4
  rw [abs_cr_swap (s c) (s a), cr_rot, cr_rot] at b5
  have := cr_perturb rfl (abs_pos.2 h) (hq a b c h) b1 b3 b2 b4 b5
  rw [← e a, ← e b, ← e c] at this
  exact ⟨this.1, fun ha => this.2 (sub_eq_zero.2 ha)⟩

/-- **A start triple that is not collinear never becomes collinear.** -/
theorem small_cr_ne {s q : Config k} (hq : ∀ j, Small s j (q j)) {a b c : Fin k}
    (h : cr (s a) (s b) (s c) ≠ 0) : cr (q a) (q b) (q c) ≠ 0 := by
  intro h0
  have := (small_perturb hq h).1
  rw [h0, zero_sub, abs_neg] at this
  linarith [abs_pos.2 h]

/-- **No collision** under small displacements. -/
theorem small_ne {s q : Config k} (hs : NonLinear s) (hq : ∀ j, Small s j (q j)) {i j : Fin k}
    (hij : s i ≠ s j) : q i ≠ q j := by
  intro h
  have h1 := (hq i).le_dist hs hij
  have h2 := (hq j).le_dist hs hij.symm
  have h3 := dist_pos.2 hij
  rw [dist_comm] at h2
  have h4 : dist (s i) (s j) ≤ ‖q i - s i‖ + ‖q j - s j‖ := by
    rw [dist_eq_norm, show s i - s j = (q j - s j) - (q i - s i) by rw [h]; abel]
    linarith [norm_sub_le (q j - s j) (q i - s i)]
  linarith

theorem small_nonLinear {s q : Config k} (hs : NonLinear s) (hq : ∀ j, Small s j (q j)) :
    NonLinear q := by
  obtain ⟨a, b, c, h⟩ := hs
  exact ⟨a, b, c, small_cr_ne hq h⟩

/-! ## The width lemma -/

/-- **The nearest robot on a line of sight is seen.** -/
theorem exists_seen (q : Config k) {i j : Fin k} (hij : q i ≠ q j) :
    ∃ l, q l ≠ q i ∧ SeesOpaque q i l ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ q l - q i = r • (q j - q i) := by
  classical
  let T : Finset (Fin k) := Finset.univ.filter fun l =>
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ q l - q i = r • (q j - q i)
  have hT : T.Nonempty := ⟨j, by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and];
                                 exact ⟨1, one_pos, le_rfl, by simp⟩⟩
  obtain ⟨l, hl, hmin⟩ := T.exists_min_image (fun l => ‖q l - q i‖) hT
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hl hmin
  obtain ⟨r, r0, r1, hr⟩ := hl
  have hd : q j - q i ≠ 0 := sub_ne_zero.2 hij.symm
  have hne : q l - q i ≠ 0 := by rw [hr]; exact smul_ne_zero r0.ne' hd
  refine ⟨l, sub_ne_zero.1 hne, fun m hmi hml hm => ?_, r, r0, r1, hr⟩
  rw [openSegment_eq_image'] at hm
  obtain ⟨θ, ⟨t0, t1⟩, e⟩ := hm
  have e' : q m - q i = θ • (q l - q i) := by rw [← e]; simp
  have := hmin m ⟨θ * r, by positivity, by nlinarith, by rw [e', hr, smul_smul]⟩
  rw [e', norm_smul, Real.norm_of_nonneg t0.le] at this
  nlinarith [norm_pos_iff.2 hne]

/-- **The width lemma**: a bound `δ` that respects the triangles which robot `i` spans with the
robots it sees respects every triangle of `i`, seen or hidden, since a hidden triangle contains a
seen one. -/
theorem width_hidden {q : Config k} {i : Fin k} {δ : ℝ}
    (W : ∀ j l, SeesOpaque q i j → SeesOpaque q i l → cr (q i) (q j) (q l) ≠ 0 →
      16 * (δ * dist (q i) (q j)) ≤ |cr (q i) (q j) (q l)|) (j l : Fin k)
    (h : cr (q i) (q j) (q l) ≠ 0) :
    16 * (δ * dist (q i) (q j)) ≤ |cr (q i) (q j) (q l)| := by
  have hj : q i ≠ q j := fun e => h (by simp [cr, e, wedge])
  have hl : q i ≠ q l := fun e => h (by simp [cr, e, wedge])
  obtain ⟨j', -, sj, a, a0, a1, ea⟩ := exists_seen q hj
  obtain ⟨l', -, sl, b, b0, b1, eb⟩ := exists_seen q hl
  have ec : cr (q i) (q j') (q l') = a * b * cr (q i) (q j) (q l) := by
    simp only [cr, ea, eb]; simp only [wedge, PiLp.smul_apply, smul_eq_mul]; ring
  have ed : dist (q i) (q j') = a * dist (q i) (q j) := by
    rw [dist_comm, dist_eq_norm, ea, norm_smul, Real.norm_of_nonneg a0.le, ← dist_eq_norm,
      dist_comm]
  have := W j' l' sj sl (by rw [ec]; exact mul_ne_zero (mul_pos a0 b0).ne' h)
  rw [ec, ed, abs_mul, abs_of_pos (mul_pos a0 b0)] at this
  have h2 : a * (16 * (δ * dist (q i) (q j))) ≤ a * (b * |cr (q i) (q j) (q l)|) := by linarith
  have h3 := le_of_mul_le_mul_left h2 a0
  nlinarith [abs_nonneg (cr (q i) (q j) (q l))]

/-- **A step within the current width is a small displacement of the start**: robot `i` is at its
start point, the others are displaced by small amounts, and `‖y - s i‖ ≤ δ` with `δ` as in
`width_hidden`. -/
theorem small_of_width {s q : Config k} (hs : NonLinear s) (hq : ∀ j, Small s j (q j)) {i : Fin k}
    (hi : q i = s i) {δ : ℝ} (hδ : 0 ≤ δ)
    (W : ∀ j l, cr (q i) (q j) (q l) ≠ 0 → 16 * (δ * dist (q i) (q j)) ≤ |cr (q i) (q j) (q l)|)
    {y : P} (hy : ‖y - s i‖ ≤ δ) : Small s i y := by
  intro j l h
  have hj : s i ≠ s j := fun e => h (by simp [cr, e, wedge])
  have h1 := W j l (small_cr_ne hq h)
  have h2 := (small_perturb hq h).2 hi
  have h3 := (hq j).le_dist hs hj.symm
  have h4 := dist_move (s i) (s j) 0 (q j - s j)
  rw [add_zero, add_sub_cancel, norm_zero, zero_add, ← hi, abs_le] at h4
  rw [abs_le] at h2
  have h5 : |cr (q i) (q j) (q l)| ≤ 141 / 100 * |cr (s i) (s j) (s l)| := by
    rcases abs_cases (cr (s i) (s j) (s l)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [abs_le] <;>
      constructor <;> rw [e] at h2 ⊢ <;> linarith [h2.1, h2.2, abs_nonneg (cr (s i) (s j) (s l)), e]
  rw [dist_comm (s j)] at h3
  rw [hi] at h4 h1 h5
  have h6 : 9 / 10 * dist (s i) (s j) ≤ dist (s i) (q j) := by linarith [h4.1]
  have h7 := mul_le_mul_of_nonneg_left h6 hδ
  have h8 := mul_le_mul_of_nonneg_right hy (dist_nonneg (x := s i) (y := s j))
  have h9 := abs_nonneg (cr (s i) (s j) (s l))
  linarith

/-! ## Three robots of one start edge -/

/-- The arithmetic of `chain_strict`. -/
theorem chain_scalar {α γ x₁ x₂ X₁ X₂ XB h₁ h₂ H₁ H₂ HB E K : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (a1 : |x₁ + α| ≤ α / 10) (a2 : |X₁ + α| ≤ α / 10) (c1 : |x₂ - γ| ≤ γ / 10)
    (c2 : |X₂ - γ| ≤ γ / 10) (b1 : |XB| ≤ α / 10) (b2 : |XB| ≤ γ / 10) (hB : HB ≤ E) (hE : 0 ≤ E)
    (p1 : 0 ≤ h₁) (p2 : 0 ≤ h₂) (m1 : h₁ ≤ H₁) (m2 : h₂ ≤ H₂) (pos : 0 < h₁ ∨ 0 < h₂)
    (hK : K = h₁ * x₂ - x₁ * h₂) (w1 : 16 * (E * (9 / 10 * α)) ≤ K)
    (w2 : 16 * (E * (9 / 10 * γ)) ≤ K)
    (rel : HB * (X₂ - X₁) = (X₂ - XB) * H₁ + (XB - X₁) * H₂) : False := by
  rw [abs_le] at a1 a2 c1 c2 b1 b2
  have k1 : h₁ * x₂ ≤ h₁ * (11 / 10 * γ) := mul_le_mul_of_nonneg_left (by linarith [c1.2]) p1
  have k2 : (-x₁) * h₂ ≤ (11 / 10 * α) * h₂ := mul_le_mul_of_nonneg_right (by linarith [a1.1]) p2
  have r1 : (8 / 10 * γ) * h₁ ≤ (X₂ - XB) * H₁ :=
    mul_le_mul (by linarith [c2.1, b2.2]) m1 p1 (by linarith [c2.1, b2.2])
  have r2 : (8 / 10 * α) * h₂ ≤ (XB - X₁) * H₂ :=
    mul_le_mul (by linarith [a2.2, b1.1]) m2 p2 (by linarith [a2.2, b1.1])
  have l1 : HB * (X₂ - X₁) ≤ E * (X₂ - X₁) :=
    mul_le_mul_of_nonneg_right hB (by linarith [c2.1, a2.2])
  have l2 : E * (X₂ - X₁) ≤ E * (11 / 10 * (α + γ)) :=
    mul_le_mul_of_nonneg_left (by linarith [c2.2, a2.1]) hE
  have q1 : 0 ≤ γ * h₁ := by positivity
  have q2 : 0 ≤ α * h₂ := by positivity
  have q3 : 0 < γ * h₁ + α * h₂ := by
    rcases pos with h | h
    · linarith [mul_pos hγ h]
    · linarith [mul_pos hα h]
  linarith

theorem dotc_sub (n u v : P) : dotc n (u - v) = dotc n u - dotc n v := by
  simp [dotc]; ring

/-- On a line of direction `n` the `dotc n` coordinate measures the distance. -/
theorem dotc_on_line {n p b : P} (h : wedge n p = wedge n b) :
    |dotc n p - dotc n b| = ‖n‖ * dist p b := by
  have h' := wedge_dot_sq n (p - b)
  rw [wedge_sub_right, h, sub_self, dotc_sub, ← dist_eq_norm] at h'
  rw [← abs_of_nonneg (show 0 ≤ ‖n‖ * dist p b by positivity)]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linarith)

theorem dotc_le_dist (n p q : P) : |dotc n p - dotc n q| ≤ ‖n‖ * dist p q := by
  rw [← dotc_sub, dist_eq_norm]; exact abs_dotc_le _ _

theorem dotc_small (n : P) {p q : P} {d : ℝ} (h : 10 * ‖p - q‖ ≤ d) :
    |dotc n p - dotc n q| ≤ ‖n‖ * d / 10 := by
  refine (dotc_le_dist n p q).trans ?_
  rw [dist_eq_norm]
  have := mul_le_mul_of_nonneg_left h (norm_nonneg n)
  linarith

/-- The area in the coordinates `dotc n`, `wedge n`. -/
theorem cr_coord (n b a c : P) : ‖n‖ ^ 2 * cr b a c =
    (dotc n a - dotc n b) * (wedge n c - wedge n b) -
      (wedge n a - wedge n b) * (dotc n c - dotc n b) := by
  rw [norm_sq_coord]; simp only [cr, wedge, dotc, PiLp.sub_apply]; ring

/-- The width bound in the coordinate `dotc n`. -/
theorem width_coord {n b p : P} {δ β R : ℝ} (δ0 : 0 ≤ δ)
    (h1 : 9 / 10 * β ≤ |dotc n p - dotc n b|) (h2 : 16 * (δ * dist b p) ≤ R) :
    16 * (‖n‖ * δ * (9 / 10 * β)) ≤ ‖n‖ ^ 2 * R := by
  have h3 := dotc_le_dist n p b
  rw [dist_comm] at h3
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (mul_nonneg (norm_nonneg n) δ0)
  have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖n‖)
  linarith

/-- One orientation of `chain_strict`. -/
theorem chain_aux {n a₀ b₀ c₀ a c A B C : P} {δ : ℝ} (hn : n ≠ 0)
    (ea : wedge n a₀ = wedge n b₀) (ec : wedge n c₀ = wedge n b₀)
    (sa : dotc n a₀ < dotc n b₀) (sc : dotc n b₀ < dotc n c₀)
    (da : 10 * ‖a - a₀‖ ≤ dist a₀ b₀) (dA : 10 * ‖A - a₀‖ ≤ dist a₀ b₀)
    (dc : 10 * ‖c - c₀‖ ≤ dist c₀ b₀) (dC : 10 * ‖C - c₀‖ ≤ dist c₀ b₀)
    (dB : 10 * ‖B - b₀‖ ≤ dist a₀ b₀) (dB' : 10 * ‖B - b₀‖ ≤ dist c₀ b₀)
    (pa : wedge n b₀ ≤ wedge n a) (pc : wedge n b₀ ≤ wedge n c)
    (mA : wedge n a ≤ wedge n A) (mC : wedge n c ≤ wedge n C)
    (pos : wedge n b₀ < wedge n a ∨ wedge n b₀ < wedge n c) (hδ : ‖B - b₀‖ ≤ δ)
    (w1 : 16 * (δ * dist b₀ a) ≤ |cr b₀ a c|) (w2 : 16 * (δ * dist b₀ c) ≤ |cr b₀ a c|) :
    B ∉ openSegment ℝ A C := by
  rintro ⟨x, y, hx, hy, hxy, hB⟩
  have N : 0 < ‖n‖ := norm_pos_iff.2 hn
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have fa := dotc_on_line ea
  have fc := dotc_on_line ec
  rw [abs_of_neg (by linarith)] at fa
  rw [abs_of_pos (by linarith)] at fc
  have hBx : dotc n B = x * dotc n A + y * dotc n C := by
    rw [← hB]; simp [dotc]; ring
  have hBh : wedge n B = x * wedge n A + y * wedge n C := by
    rw [← hB, wedge_add_right, wedge_smul_right, wedge_smul_right]
  have ex : x = 1 - y := by linarith
  have A1 := dotc_small n da
  have A2 := dotc_small n dA
  have C1 := dotc_small n dc
  have C2 := dotc_small n dC
  have B1 := dotc_small n dB
  have B2 := dotc_small n dB'
  set α := ‖n‖ * dist a₀ b₀ with hαd
  set γ := ‖n‖ * dist c₀ b₀ with hγd
  have hα : 0 < α := by linarith
  have hγ : 0 < γ := by linarith
  have A1' := abs_le.1 A1
  have C1' := abs_le.1 C1
  have Kn : ‖n‖ ^ 2 * |cr b₀ a c| = (wedge n a - wedge n b₀) * (dotc n c - dotc n b₀) -
      (dotc n a - dotc n b₀) * (wedge n c - wedge n b₀) := by
    rw [← abs_of_nonneg (sq_nonneg ‖n‖), ← abs_mul, cr_coord, abs_of_nonpos]
    · ring
    · have h1 := mul_nonneg (sub_nonneg.2 pa) (show 0 ≤ dotc n c - dotc n b₀ by linarith [C1'.1])
      have h2 := mul_nonneg (show 0 ≤ dotc n b₀ - dotc n a by linarith [A1'.2]) (sub_nonneg.2 pc)
      linarith
  refine chain_scalar (x₁ := dotc n a - dotc n b₀) (x₂ := dotc n c - dotc n b₀)
    (X₁ := dotc n A - dotc n b₀) (X₂ := dotc n C - dotc n b₀) (XB := dotc n B - dotc n b₀)
    (h₁ := wedge n a - wedge n b₀) (h₂ := wedge n c - wedge n b₀)
    (H₁ := wedge n A - wedge n b₀) (H₂ := wedge n C - wedge n b₀) (HB := wedge n B - wedge n b₀)
    (E := ‖n‖ * δ) hα hγ ?_ ?_ ?_ ?_ B1 B2 ?_ (by positivity) (by linarith) (by linarith)
    (by linarith) (by linarith) (pos.imp (by intro; linarith) (by intro; linarith)) Kn
    (width_coord δ0 ?_ w1) (width_coord δ0 ?_ w2) ?_
  · rw [show dotc n a - dotc n b₀ + α = dotc n a - dotc n a₀ by linarith]; exact A1
  · rw [show dotc n A - dotc n b₀ + α = dotc n A - dotc n a₀ by linarith]; exact A2
  · rw [show dotc n c - dotc n b₀ - γ = dotc n c - dotc n c₀ by linarith]; exact C1
  · rw [show dotc n C - dotc n b₀ - γ = dotc n C - dotc n c₀ by linarith]; exact C2
  · rw [← wedge_sub_right]
    exact (le_abs_self _).trans ((abs_wedge_le _ _).trans (mul_le_mul_of_nonneg_left hδ N.le))
  · exact le_abs.2 (Or.inr (by linarith [A1'.2]))
  · exact le_abs.2 (Or.inl (by linarith [C1'.1]))
  · rw [hBx, hBh, ex]; ring

/-- Three robots of a line of direction `n`, in their order along it. -/
theorem dotc_order {n a₀ b₀ c₀ : P} (hn : n ≠ 0) (ea : wedge n a₀ = wedge n b₀)
    (ec : wedge n c₀ = wedge n b₀) (hb : b₀ ∈ openSegment ℝ a₀ c₀) (hac : a₀ ≠ c₀) :
    (dotc n a₀ < dotc n b₀ ∧ dotc n b₀ < dotc n c₀) ∨
      (dotc n c₀ < dotc n b₀ ∧ dotc n b₀ < dotc n a₀) := by
  obtain ⟨x, y, hx, hy, hxy, h⟩ := hb
  have h1 : dotc n b₀ = x * dotc n a₀ + y * dotc n c₀ := by
    rw [← h]; simp [dotc]; ring
  have hne : dotc n a₀ ≠ dotc n c₀ := by
    intro e
    have h2 := wedge_dot_sq n (a₀ - c₀)
    rw [wedge_sub_right, dotc_sub, e, ea, ec] at h2
    have : 0 < (‖n‖ * ‖a₀ - c₀‖) ^ 2 :=
      pow_pos (mul_pos (norm_pos_iff.2 hn) (norm_pos_iff.2 (sub_ne_zero.2 hac))) 2
    linarith
  have ex : x = 1 - y := by linarith
  subst ex
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Or.inl ⟨by nlinarith, by nlinarith⟩
  · exact Or.inr ⟨by nlinarith, by nlinarith⟩

/-- One orientation of `chain_ne`. -/
theorem chain_ne_aux {n a₀ b₀ c₀ a c : P} (ea : wedge n a₀ = wedge n b₀)
    (ec : wedge n c₀ = wedge n b₀) (sa : dotc n a₀ < dotc n b₀) (sc : dotc n b₀ < dotc n c₀)
    (da : 10 * ‖a - a₀‖ ≤ dist a₀ b₀) (dc : 10 * ‖c - c₀‖ ≤ dist c₀ b₀)
    (pa : wedge n b₀ ≤ wedge n a) (pc : wedge n b₀ ≤ wedge n c)
    (pos : wedge n b₀ < wedge n a ∨ wedge n b₀ < wedge n c) : cr b₀ a c ≠ 0 := by
  intro h0
  have fa := dotc_on_line ea
  have fc := dotc_on_line ec
  rw [abs_of_neg (by linarith)] at fa
  rw [abs_of_pos (by linarith)] at fc
  have A1 := abs_le.1 (dotc_small n da)
  have C1 := abs_le.1 (dotc_small n dc)
  have id := cr_coord n b₀ a c
  rw [h0, mul_zero] at id
  have h1 : 0 < dotc n b₀ - dotc n a := by linarith [A1.2]
  have h2 : 0 < dotc n c - dotc n b₀ := by linarith [C1.1]
  have h3 := mul_nonneg h1.le (sub_nonneg.2 pc)
  have h4 := mul_nonneg (sub_nonneg.2 pa) h2.le
  rcases pos with h | h
  · linarith [mul_pos (sub_pos.2 h) h2]
  · linarith [mul_pos h1 (sub_pos.2 h)]

/-- When one of the outer two robots is off the edge, the three are not collinear. -/
theorem chain_ne {n a₀ b₀ c₀ a c : P} (hn : n ≠ 0) (ea : wedge n a₀ = wedge n b₀)
    (ec : wedge n c₀ = wedge n b₀) (hb : b₀ ∈ openSegment ℝ a₀ c₀) (hac : a₀ ≠ c₀)
    (da : 10 * ‖a - a₀‖ ≤ dist a₀ b₀) (dc : 10 * ‖c - c₀‖ ≤ dist c₀ b₀)
    (pa : wedge n b₀ ≤ wedge n a) (pc : wedge n b₀ ≤ wedge n c)
    (pos : wedge n b₀ < wedge n a ∨ wedge n b₀ < wedge n c) : cr b₀ a c ≠ 0 := by
  rcases dotc_order hn ea ec hb hac with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact chain_ne_aux ea ec h1 h2 da dc pa pc pos
  · rw [cr_swap, neg_ne_zero]
    exact chain_ne_aux ec ea h1 h2 dc da pc pa pos.symm

/-- **The chain lemma of one start edge.**  `a₀, b₀, c₀` are start points of one edge, on a line of
direction `n`, with `b₀` between the others; `wedge n` is the height over the edge.  When the middle
robot looks (at `b₀`) the others are at `a` and `c`, at least one of them off the edge, and it moves
by at most `δ`, a sixteenth of the width it then sees.  Whatever the outer two do later (`A`, `C`:
they only gain height), the middle robot is never on the segment between them. -/
theorem chain_strict {n a₀ b₀ c₀ a c A B C : P} {δ : ℝ} (hn : n ≠ 0)
    (ea : wedge n a₀ = wedge n b₀) (ec : wedge n c₀ = wedge n b₀)
    (hb : b₀ ∈ openSegment ℝ a₀ c₀) (hac : a₀ ≠ c₀)
    (da : 10 * ‖a - a₀‖ ≤ dist a₀ b₀) (dA : 10 * ‖A - a₀‖ ≤ dist a₀ b₀)
    (dc : 10 * ‖c - c₀‖ ≤ dist c₀ b₀) (dC : 10 * ‖C - c₀‖ ≤ dist c₀ b₀)
    (dB : 10 * ‖B - b₀‖ ≤ dist a₀ b₀) (dB' : 10 * ‖B - b₀‖ ≤ dist c₀ b₀)
    (pa : wedge n b₀ ≤ wedge n a) (pc : wedge n b₀ ≤ wedge n c)
    (mA : wedge n a ≤ wedge n A) (mC : wedge n c ≤ wedge n C)
    (pos : wedge n b₀ < wedge n a ∨ wedge n b₀ < wedge n c) (hδ : ‖B - b₀‖ ≤ δ)
    (w1 : 16 * (δ * dist b₀ a) ≤ |cr b₀ a c|) (w2 : 16 * (δ * dist b₀ c) ≤ |cr b₀ a c|) :
    B ∉ openSegment ℝ A C := by
  rcases dotc_order hn ea ec hb hac with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact chain_aux hn ea ec h1 h2 da dA dc dC dB dB' pa pc mA mC pos hδ w1 w2
  · rw [openSegment_symm]
    rw [← abs_cr_swap] at w1 w2
    exact chain_aux hn ec ea h1 h2 dc dC da dA dB' dB pc pa mC mA pos.symm hδ w2 w1

/-- Under small displacements the order of three robots on a line does not change: if the middle one
of three collinear start points is `a₀`, robot `b` is not between the others. -/
theorem order_kept {a₀ b₀ c₀ A B C : P} (h : a₀ ∈ openSegment ℝ b₀ c₀) (hbc : b₀ ≠ c₀)
    (dA : 10 * ‖A - a₀‖ ≤ dist a₀ b₀) (dA' : 10 * ‖A - a₀‖ ≤ dist a₀ c₀)
    (dB : 10 * ‖B - b₀‖ ≤ dist a₀ b₀) (dC : 10 * ‖C - c₀‖ ≤ dist a₀ c₀) :
    B ∉ openSegment ℝ A C := by
  rintro ⟨x, y, hx, hy, hxy, hB⟩
  rw [openSegment_eq_image'] at h
  obtain ⟨θ, ⟨t0, t1⟩, e⟩ := h
  simp only at e
  set n := c₀ - b₀ with hn
  have N : 0 < ‖n‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc.symm)
  have nn : dotc n n = ‖n‖ ^ 2 := by rw [norm_sq_coord]; simp only [dotc]; ring
  have ab : dist a₀ b₀ = θ * ‖n‖ := by
    rw [dist_eq_norm, ← e, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t0.le]
  have ac : dist a₀ c₀ = (1 - θ) * ‖n‖ := by
    rw [dist_eq_norm, ← e, show b₀ + θ • n - c₀ = -((1 - θ) • n) by rw [hn]; module, norm_neg,
      norm_smul, Real.norm_of_nonneg (by linarith)]
  have ea : dotc n a₀ - dotc n b₀ = θ * ‖n‖ ^ 2 := by
    rw [← nn, ← e]; simp [dotc]; ring
  have ec : dotc n c₀ - dotc n a₀ = (1 - θ) * ‖n‖ ^ 2 := by
    have : dotc n c₀ - dotc n b₀ = ‖n‖ ^ 2 := by rw [← nn, ← dotc_sub]
    linarith
  have bd : ∀ (p q : P) (d : ℝ), 10 * ‖p - q‖ ≤ d * ‖n‖ →
      |dotc n p - dotc n q| ≤ d * ‖n‖ ^ 2 / 10 := fun p q d h => by
    rw [← dotc_sub]; refine (abs_dotc_le _ _).trans ?_; nlinarith
  rw [ab] at dA dB; rw [ac] at dA' dC
  have A1 := abs_le.1 (bd _ _ _ dA)
  have A2 := abs_le.1 (bd _ _ _ dA')
  have B1 := abs_le.1 (bd _ _ _ dB)
  have C1 := abs_le.1 (bd _ _ _ dC)
  have p1 : 0 < θ * ‖n‖ ^ 2 := by positivity
  have p2 : 0 < (1 - θ) * ‖n‖ ^ 2 := mul_pos (by linarith) (by positivity)
  have hBx : dotc n B = x * dotc n A + y * dotc n C := by rw [← hB]; simp [dotc]; ring
  have ex : x = 1 - y := by linarith
  subst ex
  have g1 : dotc n B < dotc n A := by linarith [A1.1, B1.2]
  have g2 : dotc n A < dotc n C := by linarith [A2.2, C1.1]
  nlinarith

/-! ## Supporting lines of the start -/

/-- Robot `i` is on the **supporting line** of direction `n`: no robot is below it. -/
def Supp (s : Config k) (i : Fin k) (n : P) : Prop := n ≠ 0 ∧ ∀ j, wedge n (s i) ≤ wedge n (s j)

theorem Supp.of_eq {s : Config k} {i j : Fin k} {n : P} (h : Supp s i n)
    (e : wedge n (s j) = wedge n (s i)) : Supp s j n := ⟨h.1, fun l => e ▸ h.2 l⟩

/-- The start has **one layer**: every robot is on the boundary of the convex hull. -/
def OneLayer (s : Config k) : Prop := ∀ i, s i ∈ frontier (convexHull ℝ (Set.range s))

theorem not_collinear_of_cr {a b c : P} (h : cr a b c ≠ 0) : ¬ Collinear ℝ ({a, b, c} : Set P) := by
  intro hc
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at hc
  obtain ⟨v, hv⟩ := hc
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨r', hr'⟩ := hv c (by simp)
  apply h
  rw [hr, hr']; simp [cr, wedge]; ring

/-- Every continuous linear functional of the plane is a wedge product. -/
theorem functional_eq_wedge (f : P →L[ℝ] ℝ) : ∃ n : P, ∀ x, f x = wedge n x := by
  refine ⟨!₂[f (EuclideanSpace.single 1 1), -f (EuclideanSpace.single 0 1)], fun x => ?_⟩
  have e : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul]
  simp [wedge]; ring

/-- **A boundary robot of a non-collinear start has a supporting line.** -/
theorem exists_supp {s : Config k} (hs : NonLinear s) {i : Fin k}
    (hi : s i ∈ frontier (convexHull ℝ (Set.range s))) : ∃ n, Supp s i n := by
  set K := convexHull ℝ (Set.range s) with hK
  have hKc : Convex ℝ K := convex_convexHull ℝ _
  obtain ⟨a, b, c, h⟩ := hs
  have hne : (interior K).Nonempty := by
    rw [hK, interior_convexHull_nonempty_iff_affineSpan_eq_top, eq_top_iff]
    have h1 : AffineIndependent ℝ ![s a, s b, s c] :=
      affineIndependent_iff_not_collinear_set.2 (not_collinear_of_cr h)
    have h2 := (h1.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by simp)
    rw [← h2]
    refine affineSpan_mono ℝ ?_
    rintro _ ⟨j, rfl⟩
    fin_cases j <;> simp
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hKc.interior isOpen_interior hi.2
  obtain ⟨n, hn⟩ := functional_eq_wedge (-f)
  have hle : ∀ x ∈ K, f x ≤ f (s i) := by
    have h1 : closure (interior K) ⊆ {x | f x ≤ f (s i)} :=
      closure_minimal (fun x hx => (hf x hx).le) (isClosed_le f.continuous continuous_const)
    rw [hKc.closure_interior_eq_closure_of_nonempty_interior hne] at h1
    exact fun x hx => h1 (subset_closure hx)
  refine ⟨n, fun h0 => ?_, fun j => ?_⟩
  · obtain ⟨x, hx⟩ := hne
    have h1 := hf x hx
    have h2 := hn x
    have h3 := hn (s i)
    simp [h0, wedge] at h2 h3
    linarith
  · have h1 := hle (s j) (subset_convexHull ℝ _ ⟨j, rfl⟩)
    have h2 := hn (s j)
    have h3 := hn (s i)
    simp only [neg_apply] at h2 h3
    linarith

/-- A half-plane that contains a set contains its convex hull. -/
theorem wedge_le_of_mem_hull {n : P} {m : ℝ} {T : Set P} (h : ∀ x ∈ T, m ≤ wedge n x) {x : P}
    (hx : x ∈ convexHull ℝ T) : m ≤ wedge n x := by
  have hc : Convex ℝ {x : P | m ≤ wedge n x} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at *
    rw [wedge_add_right, wedge_smul_right, wedge_smul_right]
    have : a = 1 - b := by linarith
    subst this
    nlinarith
  exact convexHull_min h hc hx

/-- A point of a set on a line with the whole set on one side is on the boundary of the hull. -/
theorem mem_frontier_of_supp {n p : P} (hn : n ≠ 0) {T : Set P} (hp : p ∈ T)
    (h : ∀ x ∈ T, wedge n p ≤ wedge n x) : p ∈ frontier (convexHull ℝ T) := by
  refine ⟨subset_closure (subset_convexHull ℝ _ hp), fun hi => ?_⟩
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
  let v : P := !₂[n 1, -n 0]
  have hv : wedge n v = -‖n‖ ^ 2 := by rw [norm_sq_coord]; simp [wedge, v]; ring
  have hN : 0 < ‖n‖ ^ 2 := by positivity
  have t0 : 0 < ε / (2 * (‖v‖ + 1)) := by positivity
  have hm : p + (ε / (2 * (‖v‖ + 1))) • v ∈ Metric.ball p ε := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t0.le,
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have := wedge_le_of_mem_hull h (hb hm)
  rw [wedge_add_right, wedge_smul_right, hv] at this
  nlinarith

/-- Two robots with a third one of a supporting line strictly between them are on that line. -/
theorem supp_of_between {s : Config k} {i j l : Fin k} {n : P} (h : Supp s i n)
    (hb : s i ∈ openSegment ℝ (s j) (s l)) :
    wedge n (s j) = wedge n (s i) ∧ wedge n (s l) = wedge n (s i) := by
  obtain ⟨x, y, hx, hy, hxy, e⟩ := hb
  have h1 : wedge n (s i) = x * wedge n (s j) + y * wedge n (s l) := by
    rw [← e, wedge_add_right, wedge_smul_right, wedge_smul_right]
  have h2 := h.2 j
  have h3 := h.2 l
  have : x = 1 - y := by linarith
  subst this
  constructor <;> nlinarith

/-- Three distinct collinear points: one is strictly between the others. -/
theorem between_cases {a b c : P} (h : cr a b c = 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    b ∈ openSegment ℝ a c ∨ a ∈ openSegment ℝ b c ∨ c ∈ openSegment ℝ a b := by
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have N : 0 < ‖b - a‖ ^ 2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, c = a + r • (b - a) := by
    refine ⟨dotc (b - a) (c - a) / ‖b - a‖ ^ 2, ?_⟩
    have h' : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
      simpa [cr, wedge] using h
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      rw [← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff N.ne', norm_sq_coord]
      simp only [dotc, PiLp.sub_apply]
      linear_combination (-(b 1 - a 1)) * h'
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      rw [← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff N.ne', norm_sq_coord]
      simp only [dotc, PiLp.sub_apply]
      linear_combination (b 0 - a 0) * h'
  have r0 : r ≠ 0 := by rintro rfl; exact hac (by rw [hr]; simp)
  have r1 : r ≠ 1 := by rintro rfl; exact hbc (by rw [hr]; simp)
  rcases lt_or_gt_of_ne r0 with h0 | h0
  · right; left
    rw [openSegment_symm, openSegment_eq_image']
    refine ⟨-r / (1 - r), ⟨by apply div_pos <;> linarith, by rw [div_lt_one] <;> linarith⟩, ?_⟩
    simp only
    have hne : (1 - r) ≠ 0 := by linarith
    rw [hr]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    field_simp; ring
  · rcases lt_or_gt_of_ne r1 with h1 | h1
    · right; right
      rw [openSegment_eq_image']
      exact ⟨r, ⟨h0, h1⟩, hr.symm⟩
    · left
      rw [openSegment_eq_image']
      refine ⟨1 / r, ⟨by positivity, by rw [div_lt_one] <;> linarith⟩, ?_⟩
      simp only
      rw [hr, add_sub_cancel_left, smul_smul, one_div_mul_cancel r0, one_smul, add_sub_cancel]

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
