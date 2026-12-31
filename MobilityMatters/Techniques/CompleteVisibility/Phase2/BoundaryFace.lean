module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract

@[expose] public section

/-!
# Phase 2 finite hull: construct the maximal segment of a supporting line

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), §3.3, pp. 339–342 | `phase2_supporting_face` | PROVED |

Proof (hub task 2068).  In the plane a vector orthogonal to the unit normal `n` is a multiple of
the unit tangent `u` (`bf_perp`, in coordinates).  The robots on the supporting line
`⟪n, · - p i⟫ = 0` are ordered along `u₀ = (p j - p i) / ‖p j - p i‖`; the first and the last of
them, `a` and `b`, are the ends of the edge (the tangent is reversed when `b < a` as indices).
Every robot on the line lies on the segment `[p a, p b]` (`face`).  An end is not in the hull of
the other robots: they all lie in the convex "lexicographic half-plane" below the line or on the
line strictly beyond the end (`bf_lex_convex`), which does not contain the end.  A robot of the
line other than the ends lies on `[p a, p b]`, so it is in the hull of the others: the corners of
the line are exactly the two ends.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- The inner product of the plane in coordinates. -/
theorem bf_inner (x y : P) : inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  try ring

/-- **In the plane, a vector orthogonal to a unit normal is a multiple of the unit tangent.** -/
theorem bf_perp (n u w : P) (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hnu : inner ℝ n u = 0)
    (hnw : inner ℝ n w = 0) : w = inner ℝ u w • u := by
  have hn2 : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hu2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [bf_inner] at hn2 hu2 hnu hnw
  have h0 : w.ofLp 0 = inner ℝ u w * u.ofLp 0 := by
    rw [bf_inner]
    linear_combination (-w.ofLp 0) * hu2
      - u.ofLp 1 * (u.ofLp 1 * w.ofLp 0 - u.ofLp 0 * w.ofLp 1) * hn2
      + u.ofLp 1 * (n.ofLp 0 * u.ofLp 1 - n.ofLp 1 * u.ofLp 0) * hnw
      + u.ofLp 1 * (n.ofLp 1 * w.ofLp 0 - n.ofLp 0 * w.ofLp 1) * hnu
  have h1 : w.ofLp 1 = inner ℝ u w * u.ofLp 1 := by
    rw [bf_inner]
    linear_combination (-w.ofLp 1) * hu2
      + u.ofLp 0 * (u.ofLp 1 * w.ofLp 0 - u.ofLp 0 * w.ofLp 1) * hn2
      - u.ofLp 0 * (n.ofLp 0 * u.ofLp 1 - n.ofLp 1 * u.ofLp 0) * hnw
      - u.ofLp 0 * (n.ofLp 1 * w.ofLp 0 - n.ofLp 0 * w.ofLp 1) * hnu
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- **Affine combination commutes with a linear form.** For vectors `n c z1 z2` of the plane and `t : ℝ`, the inner product of `n` with `(1 - t) • z1 + t • z2 - c` equals `(1 - t)` times `⟪n, z1 - c⟫` plus `t` times `⟪n, z2 - c⟫`. Used in `bf_lex_convex`. -/
theorem bf_comb (n c z1 z2 : P) (t : ℝ) :
    inner ℝ n ((1 - t) • z1 + t • z2 - c) = (1 - t) * inner ℝ n (z1 - c) + t * inner ℝ n (z2 - c) := by
  have : (1 - t) • z1 + t • z2 - c = (1 - t) • (z1 - c) + t • (z2 - c) := by module
  rw [this, inner_add_right, inner_smul_right, inner_smul_right]

/-- **The lexicographic half-plane is convex.** -/
theorem bf_lex_convex (n v c q : P) :
    Convex ℝ {z : P | inner ℝ n (z - c) < 0 ∨ (inner ℝ n (z - c) = 0 ∧ 0 < inner ℝ v (z - q))} := by
  intro z1 h1 z2 h2 s t hs ht hst
  obtain rfl : s = 1 - t := by linarith
  simp only [Set.mem_setOf_eq] at h1 h2 ⊢
  rw [bf_comb n c z1 z2 t, bf_comb v q z1 z2 t]
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left
    by_cases ht0 : t = 0
    · subst ht0
      simpa using h1
    · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      nlinarith [mul_pos htp (neg_pos.2 h2), mul_nonneg hs (neg_nonneg.2 h1.le)]
  · by_cases ht1 : t = 1
    · subst ht1
      right
      exact ⟨by simp [h2], by simpa using h2'⟩
    · left
      have hsp : 0 < 1 - t := lt_of_le_of_ne hs (fun h => ht1 (by linarith))
      rw [h2]
      nlinarith [mul_pos hsp (neg_pos.2 h1)]
  · by_cases ht0 : t = 0
    · subst ht0
      right
      exact ⟨by simp [h1], by simpa using h1'⟩
    · left
      have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      rw [h1]
      nlinarith [mul_pos htp (neg_pos.2 h2)]
  · right
    refine ⟨by rw [h1, h2]; ring, ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      simpa using h1'
    · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      nlinarith [mul_pos htp h2', mul_nonneg hs h1'.le]

/-- **A point outside the lexicographic half-plane is not in the hull of points inside it.** If robot `a` fails the lexicographic condition (`⟪n, p a - c⟫ < 0`, or `= 0` and `0 < ⟪v, p a - q⟫`) while every other robot `l ≠ a` satisfies it, then `p a` is not in the convex hull of the positions of the other robots. Follows from `bf_lex_convex` by minimality of the hull. -/
theorem bf_lex_not_mem {k : ℕ} (p : Fin k → P) (a : Fin k) (n v c q : P)
    (hpa : ¬ (inner ℝ n (p a - c) < 0 ∨ (inner ℝ n (p a - c) = 0 ∧ 0 < inner ℝ v (p a - q))))
    (hoth : ∀ l, l ≠ a →
      (inner ℝ n (p l - c) < 0 ∨ (inner ℝ n (p l - c) = 0 ∧ 0 < inner ℝ v (p l - q)))) :
    p a ∉ convexHull ℝ (p '' {l | l ≠ a}) := fun h =>
  hpa (convexHull_min (by rintro _ ⟨l, hl, rfl⟩; exact hoth l hl) (bf_lex_convex n v c q) h)

/-- **Three-point splitting of an inner product.** For any `v x y z`, `⟪v, x - y⟫ = ⟪v, x - z⟫ - ⟪v, y - z⟫`; it changes the base point of a difference. -/
theorem bf_sub3 (v x y z : P) : inner ℝ v (x - y) = inner ℝ v (x - z) - inner ℝ v (y - z) := by
  rw [← inner_sub_right]
  congr 1
  abel

/-- **The edge, for a chosen orientation.** -/
theorem bf_assemble {k : ℕ} (p : Fin k → P) (hp : Function.Injective p) (i : Fin k) (n : P)
    (hn : ‖n‖ = 1) (hs : ∀ l, inner ℝ n (p l - p i) ≤ 0) (a b : Fin k) (hab : a < b) (u : P)
    (hu : ‖u‖ = 1) (hnu : inner ℝ n u = 0) (ha : inner ℝ n (p a - p i) = 0)
    (hb : inner ℝ n (p b - p i) = 0)
    (hrange : ∀ l, inner ℝ n (p l - p i) = 0 →
      0 ≤ inner ℝ u (p l - p a) ∧ inner ℝ u (p l - p a) ≤ inner ℝ u (p b - p a))
    (hpos : 0 < inner ℝ u (p b - p a)) :
    ∃ e : Phase2Edge p, e.a < e.b ∧
      (p e.a ∉ convexHull ℝ (p '' {l | l ≠ e.a})) ∧
      (p e.b ∉ convexHull ℝ (p '' {l | l ≠ e.b})) ∧
      (∀ l, e.height (p l) = inner ℝ n (p l - p i)) ∧
      ∀ l, (p l ∉ convexHull ℝ (p '' {r | r ≠ l})) →
        (e.height (p l) = 0 ↔ l = e.a ∨ l = e.b) := by
  have hnn : ∀ z, inner ℝ n (z - p a) = inner ℝ n (z - p i) := fun z => by
    rw [bf_sub3 n z (p a) (p i), ha, sub_zero]
  have hline : ∀ l, inner ℝ n (p l - p i) = 0 → p l - p a = inner ℝ u (p l - p a) • u :=
    fun l hl => bf_perp n u _ hn hu hnu (by rw [hnn]; exact hl)
  have hstop : p b = p a + inner ℝ u (p b - p a) • u := by
    rw [← hline b hb]
    abel
  have hface : ∀ l, inner ℝ n (p l - p i) = 0 → p l ∈ segment ℝ (p a) (p b) := by
    intro l hl
    obtain ⟨h0, h1⟩ := hrange l hl
    have hrep := hline l hl
    obtain ⟨t, ht⟩ : ∃ t, inner ℝ u (p l - p a) = t := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L, inner ℝ u (p b - p a) = L := ⟨_, rfl⟩
    rw [ht] at h0 h1 hrep
    rw [hL] at h1 hpos hstop
    have hpl : p l = p a + t • u := by
      rw [← hrep]
      abel
    refine ⟨1 - t / L, t / L, sub_nonneg.2 ((div_le_one hpos).2 h1), div_nonneg h0 hpos.le,
      by ring, ?_⟩
    rw [hstop, hpl]
    have hmul : t / L * L = t := div_mul_cancel₀ t hpos.ne'
    calc (1 - t / L) • p a + (t / L) • (p a + L • u) = p a + (t / L * L) • u := by module
      _ = p a + t • u := by rw [hmul]
  have horth : inner ℝ u n = 0 := by rw [real_inner_comm]; exact hnu
  have hsupp : ∀ l, inner ℝ n (p l - p a) ≤ 0 := fun l => by rw [hnn]; exact hs l
  have hface' : ∀ l, inner ℝ n (p l - p a) = 0 → p l ∈ segment ℝ (p a) (p b) :=
    fun l hl => hface l (by rw [← hnn]; exact hl)
  refine ⟨Phase2Edge.mk a b u n (inner ℝ u (p b - p a)) hpos hu hn horth hstop hsupp hface',
    hab, ?_, ?_, fun l => hnn (p l), ?_⟩
  · -- the first end is not in the hull of the others
    refine bf_lex_not_mem p a n u (p i) (p a) ?_ ?_
    · rintro (h | ⟨-, h⟩)
      · rw [ha] at h
        exact lt_irrefl _ h
      · rw [sub_self, inner_zero_right] at h
        exact lt_irrefl _ h
    · intro l hl
      rcases lt_or_eq_of_le (hs l) with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, lt_of_le_of_ne (hrange l h).1 fun h0 => hl ?_⟩
        apply hp
        have := hline l h
        rw [← h0, zero_smul] at this
        exact sub_eq_zero.1 this
  · -- the last end is not in the hull of the others
    refine bf_lex_not_mem p b n (-u) (p i) (p b) ?_ ?_
    · rintro (h | ⟨-, h⟩)
      · rw [hb] at h
        exact lt_irrefl _ h
      · rw [sub_self, inner_zero_right] at h
        exact lt_irrefl _ h
    · intro l hl
      rcases lt_or_eq_of_le (hs l) with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        have hle := (hrange l h).2
        have heq : inner ℝ (-u) (p l - p b) =
            inner ℝ u (p b - p a) - inner ℝ u (p l - p a) := by
          rw [inner_neg_left, bf_sub3 u (p l) (p b) (p a)]
          ring
        rw [heq]
        refine lt_of_le_of_ne (sub_nonneg.2 hle) fun h0 => hl ?_
        apply hp
        have h1 := hline l h
        rw [show inner ℝ u (p l - p a) = inner ℝ u (p b - p a) by linarith] at h1
        rw [hstop]
        rw [← h1]
        abel
  · -- the corners of the line are its ends
    intro l hcorner
    show inner ℝ n (p l - p a) = 0 ↔ l = a ∨ l = b
    rw [hnn]
    constructor
    · intro h0
      by_contra hne
      push_neg at hne
      have hpa : p a ∈ p '' {r | r ≠ l} := ⟨a, Ne.symm hne.1, rfl⟩
      have hpb : p b ∈ p '' {r | r ≠ l} := ⟨b, Ne.symm hne.2, rfl⟩
      exact hcorner (segment_subset_convexHull hpa hpb (hface l h0))
    · rintro (rfl | rfl)
      · exact ha
      · exact hb

/-- **Phase 2 supporting face.** Let `p : Fin k → P` be injective robot positions, `n` a unit vector with `⟪n, p l - p i⟫ ≤ 0` for every robot `l` (a supporting line through `p i`), and `j ≠ i` a robot also on the line. Then there is a `Phase2Edge` `e` with `e.a < e.b` whose ends `p e.a`, `p e.b` are corners (not in the hull of the other robots), whose height is `⟪n, · - p i⟫`, and such that a corner `p l` lies on the line (height `0`) exactly when `l = e.a` or `l = e.b`. -/
theorem phase2_supporting_face {k : ℕ} (p : Fin k → P) (hp : Function.Injective p)
    (i j : Fin k) (hij : j ≠ i) (n : P) (hn : ‖n‖ = 1)
    (hs : ∀ l, inner ℝ n (p l - p i) ≤ 0) (hj : inner ℝ n (p j - p i) = 0) :
    ∃ e : Phase2Edge p, e.a < e.b ∧
      (p e.a ∉ convexHull ℝ (p '' {l | l ≠ e.a})) ∧
      (p e.b ∉ convexHull ℝ (p '' {l | l ≠ e.b})) ∧
      (∀ l, e.height (p l) = inner ℝ n (p l - p i)) ∧
      ∀ l, (p l ∉ convexHull ℝ (p '' {r | r ≠ l})) →
        (e.height (p l) = 0 ↔ l = e.a ∨ l = e.b) := by
  classical
  have hw0 : p j - p i ≠ 0 := sub_ne_zero.2 (fun h => hij (hp h))
  set u0 : P := (‖p j - p i‖⁻¹ : ℝ) • (p j - p i) with hu0
  have hu0n : ‖u0‖ = 1 := norm_smul_inv_norm hw0
  have hnu0 : inner ℝ n u0 = 0 := by rw [hu0, real_inner_smul_right, hj, mul_zero]
  set Lset : Finset (Fin k) := Finset.univ.filter (fun l => inner ℝ n (p l - p i) = 0) with hLset
  have hmem : ∀ l, inner ℝ n (p l - p i) = 0 → l ∈ Lset := fun l h =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have hmem' : ∀ l, l ∈ Lset → inner ℝ n (p l - p i) = 0 := fun l h => (Finset.mem_filter.1 h).2
  have hi0 : inner ℝ n (p i - p i) = 0 := by rw [sub_self, inner_zero_right]
  obtain ⟨a, haL, hamin⟩ := Lset.exists_min_image (fun l => inner ℝ u0 (p l - p i))
    ⟨i, hmem i hi0⟩
  obtain ⟨b, hbL, hbmax⟩ := Lset.exists_max_image (fun l => inner ℝ u0 (p l - p i))
    ⟨i, hmem i hi0⟩
  have hai : inner ℝ u0 (p a - p i) ≤ 0 := by
    have := hamin i (hmem i hi0)
    rwa [sub_self, inner_zero_right] at this
  have hjpos : 0 < inner ℝ u0 (p j - p i) := by
    rw [hu0, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have : 0 < ‖p j - p i‖ := norm_pos_iff.2 hw0
    positivity
  have hbj : inner ℝ u0 (p j - p i) ≤ inner ℝ u0 (p b - p i) := hbmax j (hmem j hj)
  have ha := hmem' a haL
  have hb := hmem' b hbL
  rcases lt_trichotomy a b with hab | hab | hab
  · refine bf_assemble p hp i n hn hs a b hab u0 hu0n hnu0 ha hb (fun l hl => ?_) ?_
    · rw [bf_sub3 u0 (p l) (p a) (p i), bf_sub3 u0 (p b) (p a) (p i)]
      have h1 := hamin l (hmem l hl)
      have h2 := hbmax l (hmem l hl)
      constructor <;> linarith
    · rw [bf_sub3 u0 (p b) (p a) (p i)]
      linarith
  · subst hab
    linarith
  · refine bf_assemble p hp i n hn hs b a hab (-u0) (by rw [norm_neg]; exact hu0n)
      (by rw [inner_neg_right, hnu0, neg_zero]) hb ha (fun l hl => ?_) ?_
    · rw [inner_neg_left, inner_neg_left, bf_sub3 u0 (p l) (p b) (p i),
        bf_sub3 u0 (p a) (p b) (p i)]
      have h1 := hamin l (hmem l hl)
      have h2 := hbmax l (hmem l hl)
      constructor <;> linarith
    · rw [inner_neg_left, bf_sub3 u0 (p a) (p b) (p i)]
      linarith

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
