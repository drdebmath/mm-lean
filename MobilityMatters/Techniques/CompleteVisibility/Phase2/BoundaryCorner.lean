module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# Phase 2 finite hull: find two different supporting lines through each corner

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), §3.3, pp. 339–342 | `phase2_corner_supports` | PROVED |

Proof (hub task 2069).  Write `d l = p l - p i`.  The corner `p i` is not in the (closed) hull of
the other robots, so a vector `g` separates it strictly: `⟪g, d l⟫ > 0` for every `l ≠ i`
(`geometric_hahn_banach_point_closed`).  In that open half-plane the 2D cross product orders the
directions by the slope `[g, d l] / ⟪g, d l⟫` (`bc_cross_sign`).  The robots `j₁`, `j₂` of least
and greatest slope give the two lines: `n₁` is `d j₁` turned a quarter clockwise, `n₂` is `d j₂`
turned a quarter counterclockwise, both normalised.  If `d j₁` and `d j₂` were parallel, every
`d l` would be parallel to `d j₁` and the robots would be collinear (`Spread`), so
`[d j₁, d j₂] > 0`, which gives the two strict inequalities.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- The cross product of the plane. -/
def bcCross (x y : P) : ℝ := x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0

/-- A quarter turn clockwise. -/
noncomputable def bcJ (x : P) : P := !₂[x.ofLp 1, -x.ofLp 0]

/-- The inner product of two plane vectors is the sum of the products of their two coordinates. -/
theorem bc_inner (x y : P) : inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  try ring

/-- For plane vectors `x y`, the inner product of the quarter turn `bcJ x` with `y` is `-bcCross x y`. -/
theorem bc_J_inner (x y : P) : inner ℝ (bcJ x) y = - bcCross x y := by
  rw [bc_inner]
  simp [bcJ, bcCross]
  ring

/-- The quarter turn `bcJ` preserves the norm: `‖bcJ x‖ = ‖x‖`. -/
theorem bc_J_norm (x : P) : ‖bcJ x‖ = ‖x‖ := by
  have h : ‖bcJ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, bc_inner, bc_inner]
    simp [bcJ]
    ring
  have h1 := norm_nonneg (bcJ x)
  have h2 := norm_nonneg x
  nlinarith [h]

/-- The cross product is antisymmetric: `bcCross y x = - bcCross x y`. -/
theorem bc_cross_anti (x y : P) : bcCross y x = - bcCross x y := by
  unfold bcCross
  ring

/-- A vector has zero cross product with itself: `bcCross x x = 0`. -/
theorem bc_cross_self (x : P) : bcCross x x = 0 := by
  unfold bcCross
  ring

/-- The cross product of any vector with the zero vector is `0`. -/
theorem bc_cross_zero (x : P) : bcCross x 0 = 0 := by
  simp [bcCross]

/-- **The cross product orders the directions of an open half-plane by slope.** -/
theorem bc_cross_sign (g x y : P) (hx : 0 < inner ℝ g x) (hy : 0 < inner ℝ g y) :
    0 ≤ bcCross x y ↔ bcCross g x / inner ℝ g x ≤ bcCross g y / inner ℝ g y := by
  have hid : bcCross g y * inner ℝ g x - bcCross g x * inner ℝ g y =
      inner ℝ g g * bcCross x y := by
    simp only [bc_inner, bcCross]
    ring
  have hg : g ≠ 0 := by
    rintro rfl
    rw [inner_zero_left] at hx
    exact lt_irrefl _ hx
  have hG : 0 < inner ℝ g g := real_inner_self_pos.2 hg
  rw [div_le_div_iff₀ hx hy]
  constructor
  · intro h
    nlinarith [mul_nonneg hG.le h]
  · intro h
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_pos hG (neg_pos.2 hneg)]

/-- **A vector with zero cross product against a nonzero vector is a multiple of it.** -/
theorem bc_par (v w : P) (hv : v ≠ 0) (hc : bcCross v w = 0) :
    w = (inner ℝ v w / inner ℝ v v) • v := by
  have hS : 0 < inner ℝ v v := real_inner_self_pos.2 hv
  unfold bcCross at hc
  have h0 : w.ofLp 0 = inner ℝ v w / inner ℝ v v * v.ofLp 0 := by
    rw [div_mul_eq_mul_div, eq_div_iff hS.ne']
    simp only [bc_inner]
    linear_combination (-(v.ofLp 1)) * hc
  have h1 : w.ofLp 1 = inner ℝ v w / inner ℝ v v * v.ofLp 1 := by
    rw [div_mul_eq_mul_div, eq_div_iff hS.ne']
    simp only [bc_inner]
    linear_combination (v.ofLp 0) * hc
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- **Two different supporting lines through a corner of the finite hull.** Let `p` be positions of `k` robots on the boundary (`OnBoundary k p`, so they are pairwise distinct, `k ≥ 3` and not collinear), and let robot `i` be a corner, i.e. `p i` is not in the convex hull of the other robots. Then there are unit vectors `n₁ n₂` and robots `j₁ j₂` such that every robot `l` satisfies `⟪n₁, p l - p i⟫ ≤ 0` and `⟪n₂, p l - p i⟫ ≤ 0` (both lines support the hull at `p i`), robot `j₁` lies on the line of `n₁` and `j₂` on that of `n₂`, and `j₁` lies strictly inside the half-plane of `n₂` and `j₂` strictly inside that of `n₁`, so the two supporting lines are distinct. -/
theorem phase2_corner_supports {k : ℕ} (p : Fin k → P) (h : OnBoundary k p)
    (i : Fin k) (hi : p i ∉ convexHull ℝ (p '' {j | j ≠ i})) :
    ∃ (n₁ n₂ : P) (j₁ j₂ : Fin k), ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧
      (∀ l, inner ℝ n₁ (p l - p i) ≤ 0) ∧ (∀ l, inner ℝ n₂ (p l - p i) ≤ 0) ∧
      inner ℝ n₁ (p j₁ - p i) = 0 ∧ inner ℝ n₂ (p j₂ - p i) = 0 ∧
      inner ℝ n₂ (p j₁ - p i) < 0 ∧ inner ℝ n₁ (p j₂ - p i) < 0 := by
  classical
  have hinj : Function.Injective p := h.1.1.1
  have hk3 : 3 ≤ k := h.1.1.2
  -- a strictly separating direction
  have hfin : (p '' {j | j ≠ i}).Finite :=
    (Set.finite_range p).subset (Set.image_subset_range _ _)
  obtain ⟨f, u, hfi, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed hi
  set g : P := (InnerProductSpace.toDual ℝ P).symm f with hgdef
  have hgf : ∀ x, inner ℝ g x = f x := fun x => InnerProductSpace.toDual_symm_apply
  have hg : ∀ l, l ≠ i → 0 < inner ℝ g (p l - p i) := by
    intro l hl
    rw [inner_sub_right, hgf, hgf]
    have := hfu (p l) (subset_convexHull ℝ _ ⟨l, hl, rfl⟩)
    linarith
  -- the robots other than `i`
  obtain ⟨l0, hl0⟩ : ∃ l : Fin k, l ≠ i := by
    by_contra hne
    push_neg at hne
    have := Fintype.card_le_one_iff.2 (fun a b => (hne a).trans (hne b).symm)
    simp at this
    omega
  set O : Finset (Fin k) := Finset.univ.filter (fun l => l ≠ i) with hO
  have hmem : ∀ l, l ≠ i → l ∈ O := fun l hl => Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩
  have hmem' : ∀ l, l ∈ O → l ≠ i := fun l hl => (Finset.mem_filter.1 hl).2
  let s : Fin k → ℝ := fun l => bcCross g (p l - p i) / inner ℝ g (p l - p i)
  obtain ⟨j1, hj1O, hmin⟩ := O.exists_min_image s ⟨l0, hmem l0 hl0⟩
  obtain ⟨j2, hj2O, hmax⟩ := O.exists_max_image s ⟨l0, hmem l0 hl0⟩
  have hj1 := hmem' j1 hj1O
  have hj2 := hmem' j2 hj2O
  have hd1 : p j1 - p i ≠ 0 := sub_ne_zero.2 (fun e => hj1 (hinj e))
  have hd2 : p j2 - p i ≠ 0 := sub_ne_zero.2 (fun e => hj2 (hinj e))
  -- every other direction lies between `d j₁` and `d j₂`
  have hc1 : ∀ l, 0 ≤ bcCross (p j1 - p i) (p l - p i) := by
    intro l
    by_cases hl : l = i
    · subst hl
      rw [sub_self, bc_cross_zero]
    · exact (bc_cross_sign g _ _ (hg j1 hj1) (hg l hl)).2 (hmin l (hmem l hl))
  have hc2 : ∀ l, bcCross (p j2 - p i) (p l - p i) ≤ 0 := by
    intro l
    by_cases hl : l = i
    · subst hl
      rw [sub_self, bc_cross_zero]
    · have := (bc_cross_sign g _ _ (hg l hl) (hg j2 hj2)).2 (hmax l (hmem l hl))
      rw [bc_cross_anti]
      linarith
  -- the two extreme directions are not parallel
  have h12 : 0 < bcCross (p j1 - p i) (p j2 - p i) := by
    refine lt_of_le_of_ne (hc1 j2) fun h0 => h.1.2 ?_
    have hle21 : s j2 ≤ s j1 :=
      (bc_cross_sign g _ _ (hg j2 hj2) (hg j1 hj1)).1 (by rw [bc_cross_anti, ← h0]; simp)
    have hpar : ∀ l, bcCross (p j1 - p i) (p l - p i) = 0 := by
      intro l
      by_cases hl : l = i
      · subst hl
        rw [sub_self, bc_cross_zero]
      · have hl1 : 0 ≤ bcCross (p l - p i) (p j1 - p i) :=
          (bc_cross_sign g _ _ (hg l hl) (hg j1 hj1)).2 ((hmax l (hmem l hl)).trans hle21)
        rw [bc_cross_anti] at hl1
        exact le_antisymm (by linarith) (hc1 l)
    rw [collinear_iff_of_mem (Set.mem_range_self i)]
    refine ⟨p j1 - p i, ?_⟩
    rintro _ ⟨l, rfl⟩
    refine ⟨inner ℝ (p j1 - p i) (p l - p i) / inner ℝ (p j1 - p i) (p j1 - p i), ?_⟩
    rw [vadd_eq_add, ← bc_par _ _ hd1 (hpar l)]
    abel
  -- the normals
  have hJ1 : bcJ (p j1 - p i) ≠ 0 := by
    intro e
    apply hd1
    rw [← norm_eq_zero, ← bc_J_norm, e, norm_zero]
  have hJ2 : bcJ (p j2 - p i) ≠ 0 := by
    intro e
    apply hd2
    rw [← norm_eq_zero, ← bc_J_norm, e, norm_zero]
  set c1 : ℝ := ‖bcJ (p j1 - p i)‖⁻¹ with hc1def
  set c2 : ℝ := ‖bcJ (p j2 - p i)‖⁻¹ with hc2def
  have hc1pos : 0 < c1 := inv_pos.2 (norm_pos_iff.2 hJ1)
  have hc2pos : 0 < c2 := inv_pos.2 (norm_pos_iff.2 hJ2)
  have hn1 : ∀ y, inner ℝ (c1 • bcJ (p j1 - p i)) y = -(c1 * bcCross (p j1 - p i) y) := by
    intro y
    rw [real_inner_smul_left, bc_J_inner]
    ring
  have hn2 : ∀ y, inner ℝ (-(c2 • bcJ (p j2 - p i))) y = c2 * bcCross (p j2 - p i) y := by
    intro y
    rw [inner_neg_left, real_inner_smul_left, bc_J_inner]
    ring
  refine ⟨c1 • bcJ (p j1 - p i), -(c2 • bcJ (p j2 - p i)), j1, j2, norm_smul_inv_norm hJ1,
    by rw [norm_neg]; exact norm_smul_inv_norm hJ2, fun l => ?_, fun l => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn1]
    nlinarith [mul_nonneg hc1pos.le (hc1 l)]
  · rw [hn2]
    nlinarith [mul_nonneg hc2pos.le (neg_nonneg.2 (hc2 l))]
  · rw [hn1, bc_cross_self, mul_zero, neg_zero]
  · rw [hn2, bc_cross_self, mul_zero]
  · rw [hn2, bc_cross_anti]
    nlinarith [mul_pos hc2pos h12]
  · rw [hn1]
    nlinarith [mul_pos hc1pos h12]

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
