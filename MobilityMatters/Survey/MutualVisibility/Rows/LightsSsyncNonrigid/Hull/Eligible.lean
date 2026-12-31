module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.SeenFirst

@[expose] public section

/-!
# hullProg (hub task #1844): some interior robot has a candidate edge

Status: PROVED (`eligible : Program.EligibleStmt`; hub task #1924). New program (#1844), no paper
attribution and no row credit (coordinator ruling 28 Nov 2026).

**Proof.** A non-extreme robot on a line that supports all robots would have a boundary witness
in its view (`noSupp`: by convexity it lies between two robots of the line, and the robots it sees
in those two directions, `SeenFirst.seen_first`, give `Bdry`), which the hypothesis excludes. A
triple `(r, a, b)` is `Good` when `r` is not extreme and the line `ab` supports all robots on the
far side from `r`; one exists (the robot farthest from a non-extreme robot, then gift wrapping,
`wrap`). Take a `Good` triple with the least squared distance `sqh` from `r` to the line
(`Finset.exists_min_image`). Then: the foot is strictly between `a` and `b` (else gift wrapping
about the nearer end gives a nearer line, `wrap`, `online`); `a`, `b` are extreme, hence `Ext`;
`r` sees them and no `Off` robot of the view is strictly nearer to the line (else a nearer triple,
`shift`). So `(a, b)` is a candidate edge, and a nearest candidate gives `Target`
(`target_of_cand`).

| source | Lean name | status |
|---|---|---|
| some interior robot has a candidate edge (new program, #1844, CONTRACT 3/3 P3) | `eligible` | PROVED |
| a non-extreme robot is on no supporting line (given no boundary witness) | `noSupp` | PROVED |
| nearer robot / gift wrapping / nearest candidate (helpers) | `shift`, `wrap`, `online`, `target_of_cand` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Eligible

open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- In the plane, two vectors orthogonal to the same nonzero vector are parallel. -/
theorem par2 {v w E : Plane.P} (hE : E ≠ 0) (hv : inner ℝ v E = 0) (hw : inner ℝ w E = 0)
    (hw0 : w ≠ 0) : v = (inner ℝ v w / inner ℝ w w) • w := by
  have hww : inner ℝ w w ≠ 0 := fun h => hw0 (inner_self_eq_zero.1 h)
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hv hw hww ⊢
  have hE' : E 0 ≠ 0 ∨ E 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hE
    ext i; fin_cases i <;> simp [h.1, h.2]
  have hc : v 0 * w 1 - v 1 * w 0 = 0 := by
    rcases hE' with h | h
    · apply mul_left_cancel₀ h
      linear_combination (w 1) * hv - (v 1) * hw
    · apply mul_left_cancel₀ h
      linear_combination (-(w 0)) * hv + (v 0) * hw
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hww]
    linear_combination (w 1) * hc
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hww]
    linear_combination (-(w 0)) * hc

/-- Every nonzero vector of the plane has a nonzero orthogonal vector. -/
theorem exists_perp {N : Plane.P} (hN : N ≠ 0) : ∃ B : Plane.P, B ≠ 0 ∧ inner ℝ N B = 0 := by
  refine ⟨WithLp.toLp 2 ![-(N 1), N 0], ?_, ?_⟩
  · intro h
    apply hN
    have h0 := congrArg (fun v : Plane.P => v 0) h
    have h1 := congrArg (fun v : Plane.P => v 1) h
    simp at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
  · simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring

/-- The lexicographic half-plane is convex. -/
theorem lex_convex (x n t : Plane.P) :
    Convex ℝ {y : Plane.P | inner ℝ (y - x) n < 0 ∨
      (inner ℝ (y - x) n = 0 ∧ 0 < inner ℝ (y - x) t)} := by
  intro y1 h1 y2 h2 α β hα hβ hab
  have e : α • y1 + β • y2 - x = α • (y1 - x) + β • (y2 - x) := by
    calc α • y1 + β • y2 - x = α • y1 + β • y2 - (α + β) • x := by rw [hab, one_smul]
      _ = α • (y1 - x) + β • (y2 - x) := by module
  simp only [Set.mem_ofPred_eq] at h1 h2
  simp only [Set.mem_ofPred_eq, e, inner_add_left, real_inner_smul_left]
  have hn1 : inner ℝ (y1 - x) n ≤ 0 := by
    rcases h1 with h | h
    · exact h.le
    · exact h.1.le
  have hn2 : inner ℝ (y2 - x) n ≤ 0 := by
    rcases h2 with h | h
    · exact h.le
    · exact h.1.le
  have a1 : α * inner ℝ (y1 - x) n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα hn1
  have a2 : β * inner ℝ (y2 - x) n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ hn2
  rcases lt_or_eq_of_le (add_nonpos a1 a2) with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    have b1 : α * inner ℝ (y1 - x) n = 0 := by linarith
    have b2 : β * inner ℝ (y2 - x) n = 0 := by linarith
    have c1 : 0 ≤ α * inner ℝ (y1 - x) t ∧ (0 < α → 0 < α * inner ℝ (y1 - x) t) := by
      rcases lt_or_eq_of_le hα with hp | h0
      · have h3 : inner ℝ (y1 - x) n = 0 := (mul_eq_zero.1 b1).resolve_left hp.ne'
        have ht : 0 < inner ℝ (y1 - x) t := by
          rcases h1 with h | h
          · linarith
          · exact h.2
        exact ⟨(mul_pos hp ht).le, fun _ => mul_pos hp ht⟩
      · rw [← h0]; simp
    have c2 : 0 ≤ β * inner ℝ (y2 - x) t ∧ (0 < β → 0 < β * inner ℝ (y2 - x) t) := by
      rcases lt_or_eq_of_le hβ with hp | h0
      · have h3 : inner ℝ (y2 - x) n = 0 := (mul_eq_zero.1 b2).resolve_left hp.ne'
        have ht : 0 < inner ℝ (y2 - x) t := by
          rcases h2 with h | h
          · linarith
          · exact h.2
        exact ⟨(mul_pos hp ht).le, fun _ => mul_pos hp ht⟩
      · rw [← h0]; simp
    rcases lt_or_eq_of_le hα with hp | h0
    · linarith [c1.2 hp, c2.1]
    · have hb : 0 < β := by linarith
      linarith [c2.2 hb, c1.1]

/-- A point is outside the hull of a set lying in a lexicographic half-plane at the point. -/
theorem not_mem_hull_of_lex {S : Set Plane.P} {x n t : Plane.P}
    (h : S ⊆ {y : Plane.P | inner ℝ (y - x) n < 0 ∨
      (inner ℝ (y - x) n = 0 ∧ 0 < inner ℝ (y - x) t)}) :
    x ∉ convexHull ℝ S := by
  intro hx
  have h2 := convexHull_min h (lex_convex x n t) hx
  simp [sub_self, inner_zero_left] at h2

/-- A robot strictly between two other robots is not extreme. -/
theorem not_ext_of_seg {k : ℕ} {c : Plane.Config k} {x y z : Fin k} (hy : y ≠ x) (hz : z ≠ x)
    (h : c x ∈ openSegment ℝ (c y) (c z)) : ¬ ExtIn c x := by
  intro hE
  apply hE
  exact segment_subset_convexHull (Set.mem_image_of_mem c (show y ∈ {j : Fin k | j ≠ x} from hy))
    (Set.mem_image_of_mem c (show z ∈ {j : Fin k | j ≠ x} from hz))
    (openSegment_subset_segment ℝ _ _ h)

/-- If `j = i` or `Plane.SeesOpaque c i j`, then robot `j` at point `c j` with colour `l j` belongs to the view `gview c l i` of robot `i`. -/
theorem mem_gview {k : ℕ} (c : Plane.Config k) (l : Fin k → Fin 2) {i j : Fin k}
    (h : j = i ∨ Plane.SeesOpaque c i j) : (c j, l j) ∈ gview c l i := by
  classical
  unfold gview
  exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- If `j = i` or `Plane.SeesOpaque c i j`, then the point `c j` belongs to `pts (gview c l i)`, the set of points occurring in robot `i`'s view. -/
theorem mem_pts_gview {k : ℕ} (c : Plane.Config k) (l : Fin k → Fin 2) {i j : Fin k}
    (h : j = i ∨ Plane.SeesOpaque c i j) : c j ∈ pts (gview c l i) :=
  Finset.mem_image.2 ⟨_, mem_gview c l h, rfl⟩

/-- Every entry `x` of the view `gview c l i` is `(c j, l j)` for some robot `j`: the point and colour of some robot in the configuration. -/
theorem of_mem_gview {k : ℕ} {c : Plane.Config k} {l : Fin k → Fin 2} {i : Fin k}
    {x : Plane.P × Fin 2} (h : x ∈ gview c l i) : ∃ j, x = (c j, l j) := by
  unfold gview at h
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
  exact ⟨j, hj.symm⟩

/-- Every point `x` in `pts (gview c l i)` is `c j` for some robot `j`. -/
theorem of_mem_pts {k : ℕ} {c : Plane.Config k} {l : Fin k → Fin 2} {i : Fin k} {x : Plane.P}
    (h : x ∈ pts (gview c l i)) : ∃ j, x = c j := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨j, rfl⟩ := of_mem_gview hy
  exact ⟨j, rfl⟩

/-- No closed half-plane with the robot on its boundary line holds all robots, for a robot that
is not extreme. -/
def NoSupp {k : ℕ} (c : Plane.Config k) : Prop :=
  ∀ s, ¬ ExtIn c s → ∀ n : Plane.P, n ≠ 0 → ¬ ∀ j, inner ℝ (c j - c s) n ≤ 0

/-- **A non-extreme robot on a supporting line has a boundary witness in its view.** -/
theorem noSupp {k : ℕ} {c : Plane.Config k} (hc : Function.Injective c) {l : Fin k → Fin 2}
    (hnb : ∀ i, ¬ ∃ a b n, Bdry (c i) (pts (gview c l i)) a b n) : NoSupp c := by
  intro s hs n hn hside
  have hs' : c s ∈ convexHull ℝ (c '' {j | j ≠ s}) := not_not.1 hs
  obtain ⟨a, has, ha0⟩ : ∃ a, a ≠ s ∧ inner ℝ (c a - c s) n = 0 := by
    by_contra hno
    push Not at hno
    apply not_mem_hull_of_lex (x := c s) (n := n) (t := 0) _ hs'
    rintro _ ⟨j, hj, rfl⟩
    exact Or.inl (lt_of_le_of_ne (hside j) (hno j hj))
  have ht0 : c a - c s ≠ 0 := fun h => has (hc (sub_eq_zero.1 h))
  have htt : 0 < inner ℝ (c a - c s) (c a - c s) := real_inner_self_pos.2 ht0
  obtain ⟨b, hbs, hb0, hbt⟩ : ∃ b, b ≠ s ∧ inner ℝ (c b - c s) n = 0 ∧
      inner ℝ (c b - c s) (c a - c s) < 0 := by
    by_contra hno
    push Not at hno
    apply not_mem_hull_of_lex (x := c s) (n := n) (t := c a - c s) _ hs'
    rintro _ ⟨j, hj, rfl⟩
    rcases lt_or_eq_of_le (hside j) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, lt_of_le_of_ne (hno j hj h) ?_⟩
      intro h0
      have h1 := par2 hn h ha0 ht0
      rw [← h0, zero_div, zero_smul] at h1
      exact hj (hc (sub_eq_zero.1 h1))
  have hbpar := par2 hn hb0 ha0 ht0
  obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = inner ℝ (c b - c s) (c a - c s) /
      inner ℝ (c a - c s) (c a - c s) := ⟨_, rfl⟩
  rw [← hlamdef] at hbpar
  have hlam : lam < 0 := by rw [hlamdef]; exact div_neg_of_neg_of_pos hbt htt
  obtain ⟨a', _, hsa, μ, hμ0, _, hμ⟩ := SeenFirst.seen_first k c hc s a has
  obtain ⟨b', _, hsb, ν, hν0, _, hν⟩ := SeenFirst.seen_first k c hc s b hbs
  have ea : c a' = c s + μ • (c a - c s) := by rw [← hμ]; abel
  have eb : c b' = c s + (ν * lam) • (c a - c s) := by rw [mul_smul, ← hbpar, ← hν]; abel
  have hq : ν * lam < 0 := mul_neg_of_pos_of_neg hν0 hlam
  apply hnb s
  refine ⟨c a', c b', ‖n‖⁻¹ • n, mem_pts_gview c l (Or.inr hsa), mem_pts_gview c l (Or.inr hsb),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [ea, eb] at h
    have h2 : μ = ν * lam := smul_left_injective ℝ ht0 (add_left_cancel h)
    linarith
  · rw [openSegment_eq_image', ea, eb]
    have hne : μ - ν * lam ≠ 0 := by linarith
    have hθ : μ / (μ - ν * lam) * (ν * lam - μ) = -μ := by
      field_simp
      ring
    refine ⟨μ / (μ - ν * lam), ⟨div_pos hμ0 (by linarith), (div_lt_one (by linarith)).2
      (by linarith)⟩, ?_⟩
    calc c s + μ • (c a - c s) + (μ / (μ - ν * lam)) •
          (c s + (ν * lam) • (c a - c s) - (c s + μ • (c a - c s)))
        = c s + (μ + μ / (μ - ν * lam) * (ν * lam - μ)) • (c a - c s) := by module
      _ = c s := by rw [hθ]; simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hn)]
  · rw [real_inner_smul_right, ea, eb]
    have h3 : c s + (ν * lam) • (c a - c s) - (c s + μ • (c a - c s)) =
        (ν * lam - μ) • (c a - c s) := by module
    rw [h3, real_inner_smul_left, ha0]
    ring
  · intro x hx
    obtain ⟨j, rfl⟩ := of_mem_pts hx
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) (hside j)

/-- The displacement from `x` to `foot p x y` is the scalar multiple `(inner ℝ (p - x) (y - x) / inner ℝ (y - x) (y - x)) • (y - x)` of `y - x`. -/
theorem foot_sub (p x y : Plane.P) : foot p x y - x =
    (inner ℝ (p - x) (y - x) / inner ℝ (y - x) (y - x)) • (y - x) := by
  unfold foot; abel

/-- If `x ≠ y`, the vector from `p` to `foot p x y` is orthogonal to `y - x`, i.e. the foot lies on the line through `x` and `y`. -/
theorem foot_perp {p x y : Plane.P} (hxy : x ≠ y) : inner ℝ (foot p x y - p) (y - x) = 0 := by
  have hB : inner ℝ (y - x) (y - x) ≠ 0 :=
    (real_inner_self_pos.2 (sub_ne_zero.2 hxy.symm)).ne'
  have e : foot p x y - p = (foot p x y - x) - (p - x) := by abel
  rw [e, foot_sub, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hB, sub_self]

/-- If `x ≠ y`, `g` lies on the line through `x` and `y` as `g - x = m • (y - x)`, and `inner ℝ (g - p) (y - x) = 0`, then `g` is the foot of `p` on that line. -/
theorem foot_eq {p x y g : Plane.P} (hxy : x ≠ y) (m : ℝ) (hg : g - x = m • (y - x))
    (hperp : inner ℝ (g - p) (y - x) = 0) : foot p x y = g := by
  have hB : inner ℝ (y - x) (y - x) ≠ 0 :=
    (real_inner_self_pos.2 (sub_ne_zero.2 hxy.symm)).ne'
  have hcoef : inner ℝ (p - x) (y - x) / inner ℝ (y - x) (y - x) = m := by
    have e : p - x = (g - x) - (g - p) := by abel
    rw [e, inner_sub_left, hperp, sub_zero, hg, real_inner_smul_left, mul_div_assoc,
      div_self hB, mul_one]
  have h := foot_sub p x y
  rw [hcoef, ← hg] at h
  exact sub_left_injective h

/-- `(r, a, b)`: `r` is not extreme, and the line `ab` supports all robots, on the far side from
`r` (`r` off the line). -/
def Good {k : ℕ} (c : Plane.Config k) (r a b : Fin k) : Prop :=
  ¬ ExtIn c r ∧ a ≠ b ∧ foot (c r) (c a) (c b) ≠ c r ∧
    ∀ j, inner ℝ (c j - foot (c r) (c a) (c b)) (foot (c r) (c a) (c b) - c r) ≤ 0

/-- The squared distance from `r` to the line `ab`. -/
noncomputable def sqh {k : ℕ} (c : Plane.Config k) (r a b : Fin k) : ℝ :=
  inner ℝ (foot (c r) (c a) (c b) - c r) (foot (c r) (c a) (c b) - c r)

/-- **A non-extreme robot strictly nearer to a supporting line** gives a nearer triple. -/
theorem shift {k : ℕ} {c : Plane.Config k} (hc : Function.Injective c) (hH : NoSupp c)
    {r a b s : Fin k} (hg : Good c r a b) (hs : ¬ ExtIn c s)
    (hq : 0 < inner ℝ (c s - c r) (foot (c r) (c a) (c b) - c r)) :
    Good c s a b ∧ sqh c s a b < sqh c r a b := by
  obtain ⟨hr, hab, hfr, hside⟩ := hg
  have hab' : c a ≠ c b := fun h => hab (hc h)
  have hfa := foot_sub (c r) (c a) (c b)
  have hNB := foot_perp (p := c r) hab'
  unfold sqh
  generalize foot (c r) (c a) (c b) = f at hfa hNB hfr hside hq ⊢
  obtain ⟨m, hfa⟩ : ∃ m : ℝ, f - c a = m • (c b - c a) := ⟨_, hfa⟩
  have hN0 : f - c r ≠ 0 := sub_ne_zero.2 hfr
  have hM : 0 < inner ℝ (f - c r) (f - c r) := real_inner_self_pos.2 hN0
  have hB0 : c b - c a ≠ 0 := sub_ne_zero.2 hab'.symm
  have hfaN : inner ℝ (f - c a) (f - c r) = 0 := by
    rw [hfa, real_inner_smul_left, real_inner_comm, hNB, mul_zero]
  have hsf : inner ℝ (c s - f) (f - c r) =
      inner ℝ (c s - c r) (f - c r) - inner ℝ (f - c r) (f - c r) := by
    rw [show c s - f = (c s - c r) - (f - c r) by abel, inner_sub_left]
  have hle := hside s
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (inner ℝ (f - c r) (f - c r) - inner ℝ (c s - c r) (f - c r)) /
      inner ℝ (f - c r) (f - c r) := ⟨_, rfl⟩
  have hκM : κ * inner ℝ (f - c r) (f - c r) =
      inner ℝ (f - c r) (f - c r) - inner ℝ (c s - c r) (f - c r) := by
    rw [hκdef, div_mul_cancel₀ _ hM.ne']
  have hκ0 : 0 < κ := by
    rcases lt_or_eq_of_le hle with h | h
    · rw [hκdef]; exact div_pos (by linarith) hM
    · exfalso
      apply hH s hs _ hN0
      intro j
      rw [show c j - c s = (c j - f) - (c s - f) by abel, inner_sub_left, h, sub_zero]
      exact hside j
  have hκ1 : κ < 1 := by
    rw [hκdef, div_lt_one hM]; linarith
  have hgN : inner ℝ (c s + κ • (f - c r) - c a) (f - c r) = 0 := by
    rw [show c s + κ • (f - c r) - c a = (c s - f) + (f - c a) + κ • (f - c r) by abel,
      inner_add_left, inner_add_left, real_inner_smul_left, hfaN, hsf, hκM]
    ring
  have hpar := par2 hN0 hgN (by rw [real_inner_comm]; exact hNB) hB0
  have hperp : inner ℝ (c s + κ • (f - c r) - c s) (c b - c a) = 0 := by
    rw [add_sub_cancel_left, real_inner_smul_left, hNB, mul_zero]
  have hfoot := foot_eq hab' _ hpar hperp
  have hgs : c s + κ • (f - c r) - c s = κ • (f - c r) := add_sub_cancel_left _ _
  refine ⟨⟨hs, hab, ?_, ?_⟩, ?_⟩
  · rw [hfoot]
    intro h
    have h2 : κ • (f - c r) = 0 := by rw [← hgs, h, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hκ0.ne' h3
    · exact hN0 h3
  · intro j
    rw [hfoot, hgs, real_inner_smul_right]
    have e : c j - (c s + κ • (f - c r)) = (c j - f) + (f - c a) - (c s + κ • (f - c r) - c a) := by
      abel
    rw [e, inner_sub_left, inner_add_left, hfaN, hgN]
    have := hside j
    nlinarith
  · rw [hfoot, hgs, real_inner_smul_left, real_inner_smul_right]
    have h1 : κ * κ < 1 := by nlinarith
    nlinarith

/-- **Robots on a supporting line beyond its pivot**: if the line through the pivot `p`
orthogonal to `N` supports all robots, no robot of the line lies beyond `p` away from `q`. -/
theorem online {k : ℕ} {c : Plane.Config k} (hc : Function.Injective c) (hH : NoSupp c)
    {p q : Fin k} (hpq : p ≠ q) {N : Plane.P} (hN0 : N ≠ 0) (hNB : inner ℝ N (c p - c q) = 0)
    (hside : ∀ j, inner ℝ (c j - c p) N ≤ 0) :
    ∀ j, inner ℝ (c j - c p) N = 0 → inner ℝ (c j - c p) (c p - c q) ≤ 0 := by
  intro j hj
  by_contra hpos
  push Not at hpos
  have hB0 : c p - c q ≠ 0 := sub_ne_zero.2 (fun h => hpq (hc h))
  have hBB := real_inner_self_pos.2 hB0
  have hpar := par2 hN0 hj (by rw [real_inner_comm]; exact hNB) hB0
  obtain ⟨m, hmdef⟩ : ∃ m, m = inner ℝ (c j - c p) (c p - c q) / inner ℝ (c p - c q) (c p - c q) :=
    ⟨_, rfl⟩
  rw [← hmdef] at hpar
  have hm : 0 < m := by rw [hmdef]; exact div_pos hpos hBB
  have hjp : j ≠ p := by
    intro h
    rw [h, sub_self, inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  apply hH p (not_ext_of_seg (y := q) (z := j) hpq.symm hjp ?_) N hN0 hside
  rw [openSegment_eq_image']
  refine ⟨1 / (1 + m), ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩, ?_⟩
  have e : c j - c q = (1 + m) • (c p - c q) := by
    rw [add_smul, one_smul, ← hpar]; abel
  show c q + (1 / (1 + m)) • (c j - c q) = c p
  rw [e, smul_smul, div_mul_cancel₀ _ (by linarith : (1:ℝ) + m ≠ 0), one_smul]
  abel

/-- **Gift wrapping**: turning a supporting line about its pivot `b` gives a supporting line
through `b` and another robot; it is nearer to `r` when the foot of `r` was beyond `b`. -/
theorem wrap {k : ℕ} {c : Plane.Config k} (hc : Function.Injective c) (hH : NoSupp c)
    {r b : Fin k} (hr : ¬ ExtIn c r) {N B : Plane.P} (hN0 : N ≠ 0) (hB0 : B ≠ 0)
    (hNB : inner ℝ N B = 0) (hside : ∀ j, inner ℝ (c j - c b) N ≤ 0)
    (hon : ∀ j, inner ℝ (c j - c b) N = 0 → inner ℝ (c j - c b) B ≤ 0)
    (hur : inner ℝ (c r - c b) N < 0) :
    ∃ e, Good c r b e ∧ (0 ≤ inner ℝ (c r - c b) B →
      inner ℝ (c r - c b) N = - inner ℝ N N → sqh c r b e < inner ℝ N N) := by
  classical
  obtain ⟨e, heD, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun j => inner ℝ (c j - c b) N < 0))
    (fun j => inner ℝ (c j - c b) B / -(inner ℝ (c j - c b) N))
    ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hur⟩⟩
  have hue : inner ℝ (c e - c b) N < 0 := (Finset.mem_filter.1 heD).2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = inner ℝ (c e - c b) B / -(inner ℝ (c e - c b) N) := ⟨_, rfl⟩
  have hρe : ρ * inner ℝ (c e - c b) N + inner ℝ (c e - c b) B = 0 := by
    have hne : inner ℝ (c e - c b) N ≠ 0 := hue.ne
    rw [hρ, div_neg, neg_mul, div_mul_cancel₀ _ hne]
    ring
  have hall : ∀ j, inner ℝ (c j - c b) (ρ • N + B) ≤ 0 := by
    intro j
    rw [inner_add_right, real_inner_smul_right]
    rcases lt_or_eq_of_le (hside j) with h | h
    · have h2 := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [← hρ, div_le_iff₀ (neg_pos.2 h)] at h2
      nlinarith
    · rw [h, mul_zero, zero_add]
      exact hon j h
  have hee : inner ℝ (c e - c b) (ρ • N + B) = 0 := by
    rw [inner_add_right, real_inner_smul_right, hρe]
  have heb : e ≠ b := by
    intro h
    rw [h, sub_self, inner_zero_left] at hue
    exact lt_irrefl _ hue
  have hE0 : c e - c b ≠ 0 := sub_ne_zero.2 (fun h => heb (hc h))
  have hBB : 0 < inner ℝ B B := real_inner_self_pos.2 hB0
  have hN'B : inner ℝ (ρ • N + B) B = inner ℝ B B := by
    rw [inner_add_left, real_inner_smul_left, hNB, mul_zero, zero_add]
  have hN'0 : ρ • N + B ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hN'B
    linarith
  have hM' : 0 < inner ℝ (ρ • N + B) (ρ • N + B) := real_inner_self_pos.2 hN'0
  have hK0 : 0 ≤ inner ℝ (c b - c r) (ρ • N + B) := by
    have := hall r
    rw [show c b - c r = -(c r - c b) by abel, inner_neg_left]
    linarith
  have hKpos : 0 < inner ℝ (c b - c r) (ρ • N + B) := by
    rcases lt_or_eq_of_le hK0 with h | h
    · exact h
    · exfalso
      apply hH r hr _ hN'0
      intro j
      rw [show c j - c r = (c j - c b) + (c b - c r) by abel, inner_add_left, ← h, add_zero]
      exact hall j
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = inner ℝ (c b - c r) (ρ • N + B) / inner ℝ (ρ • N + B) (ρ • N + B) :=
    ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos hKpos hM'
  have hκM : κ * inner ℝ (ρ • N + B) (ρ • N + B) = inner ℝ (c b - c r) (ρ • N + B) := by
    rw [hκ, div_mul_cancel₀ _ hM'.ne']
  have hgN : inner ℝ (c r + κ • (ρ • N + B) - c b) (ρ • N + B) = 0 := by
    rw [show c r + κ • (ρ • N + B) - c b = κ • (ρ • N + B) - (c b - c r) by abel,
      inner_sub_left, real_inner_smul_left, hκM, sub_self]
  have hpar := par2 hN'0 hgN hee hE0
  have hgr : c r + κ • (ρ • N + B) - c r = κ • (ρ • N + B) := add_sub_cancel_left _ _
  have hperp : inner ℝ (c r + κ • (ρ • N + B) - c r) (c e - c b) = 0 := by
    rw [hgr, real_inner_smul_left, real_inner_comm, hee, mul_zero]
  have hfoot := foot_eq (fun h => heb (hc h).symm) _ hpar hperp
  refine ⟨e, ⟨hr, heb.symm, ?_, ?_⟩, ?_⟩
  · rw [hfoot]
    intro h
    have h2 : κ • (ρ • N + B) = 0 := by rw [← hgr, h, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hκ0.ne' h3
    · exact hN'0 h3
  · intro j
    rw [hfoot, hgr, real_inner_smul_right]
    have e2 : c j - (c r + κ • (ρ • N + B)) = (c j - c b) - (c r + κ • (ρ • N + B) - c b) := by
      abel
    rw [e2, inner_sub_left, hgN, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hκ0.le (hall j)
  · intro hv hu
    unfold sqh
    rw [hfoot, hgr, real_inner_smul_left, real_inner_smul_right]
    have hK : inner ℝ (c b - c r) (ρ • N + B) =
        ρ * inner ℝ N N - inner ℝ (c r - c b) B := by
      rw [show c b - c r = -(c r - c b) by abel, inner_neg_left, inner_add_right,
        real_inner_smul_right, hu]
      ring
    have hM'e : inner ℝ (ρ • N + B) (ρ • N + B) = ρ * ρ * inner ℝ N N + inner ℝ B B := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hNB,
        real_inner_comm N B, hNB]
      ring
    have hM : 0 < inner ℝ N N := real_inner_self_pos.2 hN0
    have hρ0 : 0 ≤ ρ := by
      by_contra h
      push Not at h
      have : ρ * inner ℝ N N < 0 := mul_neg_of_neg_of_pos h hM
      linarith
    have hKle : inner ℝ (c b - c r) (ρ • N + B) ≤ ρ * inner ℝ N N := by linarith
    have hκ2 : κ * (κ * inner ℝ (ρ • N + B) (ρ • N + B)) =
        inner ℝ (c b - c r) (ρ • N + B) * inner ℝ (c b - c r) (ρ • N + B) /
          inner ℝ (ρ • N + B) (ρ • N + B) := by
      rw [hκM, hκ]
      ring
    rw [hκ2, div_lt_iff₀ hM', hM'e]
    have h1 := mul_self_le_mul_self hK0 hKle
    nlinarith

/-- For any finite set `O` of coloured points, if `(x, y) ∈ O` then its first coordinate `x` belongs to `pts O`. -/
theorem mem_pts_of_mem {O : Finset (Plane.P × Fin 2)} (x : Plane.P) (y : Fin 2) (h : (x, y) ∈ O) :
    x ∈ pts O := by
  unfold pts
  exact Finset.mem_image_of_mem Prod.fst h

/-- A candidate edge gives a nearest one. -/
theorem target_of_cand {p c0 d0 : Plane.P} {O : Finset (Plane.P × Fin 2)} (h0 : Cand p O c0 d0) :
    ∃ f, Target p O f := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Plane.P × Plane.P),
      S = ((pts O) ×ˢ (pts O)).filter (fun x => Cand p O x.1 x.2) := ⟨_, rfl⟩
  have hmemCs : ∀ c' d', Cand p O c' d' → (c', d') ∈ S := by
    intro c' d' h
    rw [hS, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨mem_pts_of_mem _ _ h.1, mem_pts_of_mem _ _ h.2.1⟩, h⟩
  have hS' : ∀ x ∈ S, Cand p O x.1 x.2 := by
    intro x hx
    rw [hS] at hx
    exact (Finset.mem_filter.1 hx).2
  obtain ⟨x, h1, hmin1⟩ := Finset.exists_min_image S (fun x => dist p (foot p x.1 x.2))
    ⟨_, hmemCs _ _ h0⟩
  have hc1 : Cand p O x.1 x.2 := hS' x h1
  have hm : ∀ c' d', Cand p O c' d' → dist p (foot p x.1 x.2) ≤ dist p (foot p c' d') := by
    intro c' d' h
    exact hmin1 (c', d') (hmemCs c' d' h)
  exact ⟨foot p x.1 x.2, x.1, x.2, hc1, rfl, hm⟩

/-- Expansion of the squared inner product of a difference: `inner ℝ (X - Y) (X - Y)` equals `inner ℝ X X - 2 * inner ℝ X Y + inner ℝ Y Y`. -/
theorem inner_sub_sub_self' (X Y : Plane.P) :
    inner ℝ (X - Y) (X - Y) = inner ℝ X X - 2 * inner ℝ X Y + inner ℝ Y Y := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm X Y]
  ring

/-- Proof of `EligibleStmt`: given `Inv c l`, every extreme robot has colour `cExt`, no robot is on a hull boundary in its view, and some robot is not extreme, there is a non-extreme robot `i` whose view `gview c l i` has a nearest candidate edge, witnessed by `f` with `Target (c i) (gview c l i) f`. -/
theorem eligible : EligibleStmt := by
  intro k c l hinv hExt hnb hex
  classical
  have hc := hinv.1
  have hH : NoSupp c := noSupp hc hnb
  obtain ⟨i0, hi0⟩ := hex
  -- a first triple: the farthest robot from `i0` and gift wrapping about it
  have hinit : ∃ x : Fin k × Fin k × Fin k, Good c x.1 x.2.1 x.2.2 := by
    obtain ⟨j1, hj1⟩ : ∃ j, j ≠ i0 := by
      by_contra h
      push Not at h
      apply hi0
      have h2 : c '' {j | j ≠ i0} = ∅ := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨j, hj, -⟩
        exact hj (h j)
      show c i0 ∉ convexHull ℝ (c '' {j | j ≠ i0})
      rw [h2, convexHull_empty]
      exact Set.notMem_empty _
    obtain ⟨a, -, hamax⟩ := Finset.exists_max_image Finset.univ
      (fun j => inner ℝ (c j - c i0) (c j - c i0)) ⟨i0, Finset.mem_univ _⟩
    have hj1' : 0 < inner ℝ (c j1 - c i0) (c j1 - c i0) :=
      real_inner_self_pos.2 (sub_ne_zero.2 (fun h' => hj1 (hc h')))
    have hai : c a - c i0 ≠ 0 := by
      intro h
      have h1 := hamax j1 (Finset.mem_univ _)
      rw [h, inner_zero_left] at h1
      linarith
    obtain ⟨B, hB0, hNB⟩ := exists_perp hai
    have key : ∀ j, inner ℝ (c j - c a) (c a - c i0) ≤ 0 ∧
        (inner ℝ (c j - c a) (c a - c i0) = 0 → c j = c a) := by
      intro j
      have h1 := hamax j (Finset.mem_univ _)
      have e1 : c j - c a = (c j - c i0) - (c a - c i0) := by abel
      have h2 : inner ℝ (c j - c a) (c j - c a) = inner ℝ (c j - c i0) (c j - c i0) -
          2 * inner ℝ (c j - c i0) (c a - c i0) + inner ℝ (c a - c i0) (c a - c i0) := by
        rw [e1, inner_sub_sub_self']
      have h3 : inner ℝ (c j - c a) (c a - c i0) = inner ℝ (c j - c i0) (c a - c i0) -
          inner ℝ (c a - c i0) (c a - c i0) := by
        rw [e1, inner_sub_left]
      have h4 := real_inner_self_nonneg (x := c j - c a)
      refine ⟨by linarith, fun h5 => ?_⟩
      have h6 : inner ℝ (c j - c a) (c j - c a) = 0 := by linarith
      exact sub_eq_zero.1 (inner_self_eq_zero.1 h6)
    have hur : inner ℝ (c i0 - c a) (c a - c i0) < 0 := by
      rw [show c i0 - c a = -(c a - c i0) by abel, inner_neg_left]
      exact neg_neg_of_pos (real_inner_self_pos.2 hai)
    obtain ⟨e, hge, -⟩ := wrap hc hH hi0 hai hB0 hNB (fun j => (key j).1)
      (fun j hj => by rw [(key j).2 hj, sub_self, inner_zero_left]) hur
    exact ⟨(i0, a, e), hge⟩
  -- the nearest triple
  obtain ⟨x0, hx0⟩ := hinit
  obtain ⟨⟨r, a, b⟩, hT, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun x : Fin k × Fin k × Fin k => Good c x.1 x.2.1 x.2.2))
    (fun x => sqh c x.1 x.2.1 x.2.2) ⟨x0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩⟩
  have hg : Good c r a b := (Finset.mem_filter.1 hT).2
  have hmin' : ∀ r' a' b', Good c r' a' b' → sqh c r a b ≤ sqh c r' a' b' :=
    fun r' a' b' h => hmin (r', a', b') (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  obtain ⟨hr, hab, hfr, hside⟩ := id hg
  have hab' : c a ≠ c b := fun h => hab (hc h)
  obtain ⟨f, hf⟩ : ∃ f, foot (c r) (c a) (c b) = f := ⟨_, rfl⟩
  have hsq : sqh c r a b = inner ℝ (f - c r) (f - c r) := by unfold sqh; rw [hf]
  have hfa := foot_sub (c r) (c a) (c b)
  have hNB : inner ℝ (f - c r) (c b - c a) = 0 := by rw [← hf]; exact foot_perp hab'
  rw [hf] at hfr hside hfa
  obtain ⟨m, hm⟩ : ∃ m : ℝ, f - c a = m • (c b - c a) := ⟨_, hfa⟩
  have hN0 : f - c r ≠ 0 := sub_ne_zero.2 hfr
  have hM : 0 < inner ℝ (f - c r) (f - c r) := real_inner_self_pos.2 hN0
  have hBB : 0 < inner ℝ (c b - c a) (c b - c a) := real_inner_self_pos.2 (sub_ne_zero.2 hab'.symm)
  have hfaN : inner ℝ (f - c a) (f - c r) = 0 := by
    rw [hm, real_inner_smul_left, real_inner_comm, hNB, mul_zero]
  have hfb : f - c b = (m - 1) • (c b - c a) := by
    rw [sub_smul, one_smul, ← hm]; abel
  have hfbN : inner ℝ (f - c b) (f - c r) = 0 := by
    rw [hfb, real_inner_smul_left, real_inner_comm, hNB, mul_zero]
  have hsideA : ∀ j, inner ℝ (c j - c a) (f - c r) ≤ 0 := by
    intro j
    rw [show c j - c a = (c j - f) + (f - c a) by abel, inner_add_left, hfaN, add_zero]
    exact hside j
  have hsideB : ∀ j, inner ℝ (c j - c b) (f - c r) ≤ 0 := by
    intro j
    rw [show c j - c b = (c j - f) + (f - c b) by abel, inner_add_left, hfbN, add_zero]
    exact hside j
  have hla : l a = cExt := hExt a (by by_contra h; exact hH a h _ hN0 hsideA)
  have hlb : l b = cExt := hExt b (by by_contra h; exact hH b h _ hN0 hsideB)
  have hrN : inner ℝ (c r - f) (f - c r) = -inner ℝ (f - c r) (f - c r) := by
    rw [show c r - f = -(f - c r) by abel, inner_neg_left]
  have har : inner ℝ (c a - c r) (f - c r) = inner ℝ (f - c r) (f - c r) := by
    rw [show c a - c r = -(f - c a) + (f - c r) by abel, inner_add_left, inner_neg_left, hfaN]
    ring
  have hbr : inner ℝ (c b - c r) (f - c r) = inner ℝ (f - c r) (f - c r) := by
    rw [show c b - c r = -(f - c b) + (f - c r) by abel, inner_add_left, inner_neg_left, hfbN]
    ring
  -- (A) the foot is strictly between `a` and `b`
  have hseg : f ∈ openSegment ℝ (c a) (c b) := by
    have hraN : inner ℝ (c r - c a) (f - c r) = -inner ℝ (f - c r) (f - c r) := by
      rw [show c r - c a = (c r - f) + (f - c a) by abel, inner_add_left, hfaN, hrN, add_zero]
    have hrbN : inner ℝ (c r - c b) (f - c r) = -inner ℝ (f - c r) (f - c r) := by
      rw [show c r - c b = (c r - f) + (f - c b) by abel, inner_add_left, hfbN, hrN, add_zero]
    have hraB : inner ℝ (c r - c a) (c b - c a) = m * inner ℝ (c b - c a) (c b - c a) := by
      rw [show c r - c a = -(f - c r) + (f - c a) by abel, inner_add_left, inner_neg_left, hNB,
        hm, real_inner_smul_left]
      ring
    have hrbB : inner ℝ (c r - c b) (c b - c a) = (m - 1) * inner ℝ (c b - c a) (c b - c a) := by
      rw [show c r - c b = -(f - c r) + (f - c b) by abel, inner_add_left, inner_neg_left, hNB,
        hfb, real_inner_smul_left]
      ring
    rcases le_or_gt m 0 with hm0 | hm0
    · exfalso
      have hNB' : inner ℝ (f - c r) (c a - c b) = 0 := by
        rw [show c a - c b = -(c b - c a) by abel, inner_neg_right, hNB, neg_zero]
      obtain ⟨e, hge, hlt⟩ := wrap hc hH hr hN0 (sub_ne_zero.2 hab') hNB' hsideA
        (online hc hH hab hN0 hNB' hsideA) (by rw [hraN]; linarith)
      have h1 := hlt (by
        rw [show c a - c b = -(c b - c a) by abel, inner_neg_right, hraB]
        nlinarith) hraN
      have h2 := hmin' r a e hge
      linarith
    rcases lt_or_ge m 1 with hm1 | hm1
    · rw [openSegment_eq_image']
      exact ⟨m, ⟨hm0, hm1⟩, by show c a + m • (c b - c a) = f; rw [← hm]; abel⟩
    · exfalso
      have hNB' : inner ℝ (f - c r) (c b - c a) = 0 := hNB
      obtain ⟨e, hge, hlt⟩ := wrap hc hH hr hN0 (sub_ne_zero.2 hab'.symm) hNB' hsideB
        (online hc hH hab.symm hN0 hNB' hsideB) (by rw [hrbN]; linarith)
      have h1 := hlt (by rw [hrbB]; nlinarith) hrbN
      have h2 := hmin' r b e hge
      linarith
  -- (C) `r` sees both ends of the edge
  have hseen : ∀ x, x ≠ r → inner ℝ (c x - c r) (f - c r) = inner ℝ (f - c r) (f - c r) →
      Plane.SeesOpaque c r x := by
    intro x hxr hx
    obtain ⟨x', hx'r, hsee, μ, hμ0, hμ1, hμ⟩ := SeenFirst.seen_first k c hc r x hxr
    rcases lt_or_eq_of_le hμ1 with hlt | heq
    · exfalso
      have hx'x : x' ≠ x := by
        intro h
        rw [h] at hμ
        have h2 : (1 - μ) • (c x - c r) = 0 := by rw [sub_smul, one_smul, ← hμ, sub_self]
        rcases smul_eq_zero.1 h2 with h3 | h3
        · linarith
        · exact hxr (hc (sub_eq_zero.1 h3))
      have hnx' : ¬ ExtIn c x' := not_ext_of_seg (y := r) (z := x) hx'r.symm hx'x.symm (by
        rw [openSegment_eq_image']
        exact ⟨μ, ⟨hμ0, hlt⟩, by show c r + μ • (c x - c r) = c x'; rw [← hμ]; abel⟩)
      have hq : 0 < inner ℝ (c x' - c r) (foot (c r) (c a) (c b) - c r) := by
        rw [hf, hμ, real_inner_smul_left, hx]
        exact mul_pos hμ0 hM
      obtain ⟨hg', hlt'⟩ := shift hc hH hg hnx' hq
      have h2 := hmin' x' a b hg'
      linarith
    · rw [heq, one_smul, sub_left_inj] at hμ
      rw [← hc hμ]
      exact hsee
  have har_ne : a ≠ r := by
    intro h
    rw [h, sub_self, inner_zero_left] at har
    linarith
  have hbr_ne : b ≠ r := by
    intro h
    rw [h, sub_self, inner_zero_left] at hbr
    linarith
  -- (E) no `Off` robot of the view is strictly nearer to the line
  have hoff : ∀ y ∈ gview c l r, y.2 = cOff → inner ℝ (y.1 - c r) (f - c r) ≤ 0 := by
    intro y hy hy2
    obtain ⟨j, rfl⟩ := of_mem_gview hy
    by_contra hpos
    push Not at hpos
    have hnj : ¬ ExtIn c j := by
      intro h
      have h2 := hExt j h
      simp only at hy2
      rw [h2] at hy2
      exact absurd hy2 (by decide)
    obtain ⟨hg', hlt'⟩ := shift hc hH hg hnj (by rw [hf]; exact hpos)
    have h2 := hmin' j a b hg'
    linarith
  have hcand : Cand (c r) (gview c l r) (c a) (c b) := by
    refine ⟨?_, ?_, hab', ?_, ?_, ?_, ?_⟩
    · rw [← hla]; exact mem_gview c l (Or.inr (hseen a har_ne har))
    · rw [← hlb]; exact mem_gview c l (Or.inr (hseen b hbr_ne hbr))
    · rw [hf]; exact hseg
    · rw [hf]; exact hfr
    · intro x hx
      obtain ⟨j, rfl⟩ := of_mem_pts hx
      rw [hf]
      exact hside j
    · intro y hy hy2
      rw [hf]
      exact hoff y hy hy2
  -- a nearest candidate edge
  exact ⟨r, hr, target_of_cand hcand⟩

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Eligible
