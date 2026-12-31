module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Scout
public import Mathlib.Analysis.Convex.Side

@[expose] public section

/-!
# Phase 2, round 2: edge line and its sides by heights

Hub task #2074 split (Sharma et al. 2016, pp. 339–342).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

variable {k : ℕ} {p : Fin k → P}

/-- Height along a line map is affine. -/
theorem endsLine_height_lineMap (e : Phase2Edge p) (x y : P) (t : ℝ) :
    e.height (AffineMap.lineMap x y t) = e.height x + t * (e.height y - e.height x) := by
  rw [AffineMap.lineMap_apply_module']
  show inner ℝ e.n (t • (y - x) + x - p e.a) = _
  rw [add_sub_assoc, inner_add_right, real_inner_smul_right, sc_inner_n]
  simp only [Phase2Edge.height]
  ring

/-- Moving along the normal changes the height by the step. -/
theorem endsLine_height_sub_smul (e : Phase2Edge p) (z : P) (c : ℝ) :
    e.height (z - c • e.n) = e.height z - c := by
  simp only [Phase2Edge.height]
  rw [sub_right_comm, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    e.unit_n]
  ring

/-- A height-zero point lies on the line through two distinct height-zero points. -/
theorem endsLine_mem_of (e : Phase2Edge p) {x y z : P} (hxy : x ≠ y)
    (hx : e.height x = 0) (hy : e.height y = 0) (hz : e.height z = 0) :
    z ∈ line[ℝ, x, y] := by
  have rx := sc_rel e z x
  rw [hz, hx, sub_zero, zero_smul, add_zero] at rx
  have ry := sc_rel e y x
  rw [hy, hx, sub_zero, zero_smul, add_zero] at ry
  have hd : e.along y - e.along x ≠ 0 := by
    intro h
    apply hxy
    rw [h, zero_smul] at ry
    exact (sub_eq_zero.1 ry).symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(e.along z - e.along x) / (e.along y - e.along x), ?_⟩
  rw [AffineMap.lineMap_apply_module', ry, smul_smul, div_mul_cancel₀ _ hd, ← rx, sub_add_cancel]

theorem endsLine_a_ne_b (e : Phase2Edge p) : p e.a ≠ p e.b := by
  intro h
  have hb := (sc_edge_b e).1
  rw [← h, (sc_edge_a e).1] at hb
  linarith [e.length_pos]

/-- The line through the endpoints of an edge is its height-zero set. -/
theorem ends_mem_line (e : Phase2Edge p) (z : P) :
    z ∈ line[ℝ, p e.a, p e.b] ↔ e.height z = 0 := by
  constructor
  · intro hz
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hz
    rw [endsLine_height_lineMap, (sc_edge_a e).2, (sc_edge_b e).2]
    ring
  · intro hz
    exact endsLine_mem_of e (endsLine_a_ne_b e) (sc_edge_a e).2 (sc_edge_b e).2 hz

/-- Two distinct points of height zero span the edge line. -/
theorem ends_line_of_mem (e : Phase2Edge p) {x y : P} (hxy : x ≠ y)
    (hx : e.height x = 0) (hy : e.height y = 0) :
    line[ℝ, x, y] = line[ℝ, p e.a, p e.b] := by
  apply le_antisymm
  · exact affineSpan_pair_le_of_mem_of_mem ((ends_mem_line e x).2 hx) ((ends_mem_line e y).2 hy)
  · exact affineSpan_pair_le_of_mem_of_mem (endsLine_mem_of e hxy hx hy (sc_edge_a e).2)
      (endsLine_mem_of e hxy hx hy (sc_edge_b e).2)

/-- Weakly opposite sides of the edge line, by the signs of the heights. -/
theorem ends_wOppSide_iff (e : Phase2Edge p) (x y : P) :
    (line[ℝ, p e.a, p e.b]).WOppSide x y ↔ e.height x * e.height y ≤ 0 := by
  constructor
  · rintro ⟨p₁, hp₁, p₂, hp₂, hr⟩
    have h1 := (ends_mem_line e p₁).1 hp₁
    have h2 := (ends_mem_line e p₂).1 hp₂
    rcases hr with h | h | ⟨r₁, r₂, hr₁, hr₂, h⟩
    · rw [vsub_eq_sub, sub_eq_zero] at h
      rw [h, h1, zero_mul]
    · rw [vsub_eq_sub, sub_eq_zero] at h
      rw [← h, h2, mul_zero]
    · have hi := congrArg (inner ℝ e.n) h
      simp only [vsub_eq_sub, real_inner_smul_right, sc_inner_n, h1, h2] at hi
      simp only [sub_zero, zero_sub] at hi
      have hk : e.height x * e.height y * r₁ = -(r₂ * e.height y ^ 2) := by
        calc e.height x * e.height y * r₁ = e.height y * (r₁ * e.height x) := by ring
          _ = e.height y * (r₂ * -e.height y) := by rw [hi]
          _ = -(r₂ * e.height y ^ 2) := by ring
      by_contra hc
      have := mul_pos (not_le.1 hc) hr₁
      nlinarith [mul_nonneg hr₂.le (sq_nonneg (e.height y))]
  · intro h
    refine ⟨x - e.height x • e.n, (ends_mem_line e _).2 (by rw [endsLine_height_sub_smul, sub_self]),
      y - e.height y • e.n, (ends_mem_line e _).2 (by rw [endsLine_height_sub_smul, sub_self]), ?_⟩
    simp only [vsub_eq_sub, sub_sub_cancel, sub_sub_cancel_left]
    rcases eq_or_ne (e.height x) 0 with hx0 | hx0
    · rw [hx0, zero_smul]; exact SameRay.zero_left _
    rcases eq_or_ne (e.height y) 0 with hy0 | hy0
    · rw [hy0, zero_smul, neg_zero]; exact SameRay.zero_right _
    have hneg : e.height x * e.height y < 0 := lt_of_le_of_ne h (mul_ne_zero hx0 hy0)
    refine Or.inr (Or.inr ⟨-(e.height x * e.height y), e.height x ^ 2, by linarith,
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx0)), ?_⟩)
    rw [smul_smul, smul_neg, smul_smul, ← neg_smul]
    congr 1
    ring

/-- Strictly the same side of the edge line, by the signs of the heights. -/
theorem ends_sSameSide_iff (e : Phase2Edge p) (x y : P) :
    (line[ℝ, p e.a, p e.b]).SSameSide x y ↔ 0 < e.height x * e.height y := by
  constructor
  · rintro ⟨⟨p₁, hp₁, p₂, hp₂, hr⟩, hxs, hys⟩
    have h1 := (ends_mem_line e p₁).1 hp₁
    have h2 := (ends_mem_line e p₂).1 hp₂
    have hx0 : e.height x ≠ 0 := fun h => hxs ((ends_mem_line e x).2 h)
    have hy0 : e.height y ≠ 0 := fun h => hys ((ends_mem_line e y).2 h)
    rcases hr with h | h | ⟨r₁, r₂, hr₁, hr₂, h⟩
    · rw [vsub_eq_sub, sub_eq_zero] at h
      exact absurd (h ▸ h1) hx0
    · rw [vsub_eq_sub, sub_eq_zero] at h
      exact absurd (h ▸ h2) hy0
    · have hi := congrArg (inner ℝ e.n) h
      simp only [vsub_eq_sub, real_inner_smul_right, sc_inner_n, h1, h2, sub_zero] at hi
      have hsq : 0 < e.height x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx0))
      have hk : e.height x * e.height y * r₂ = r₁ * e.height x ^ 2 := by
        calc e.height x * e.height y * r₂ = e.height x * (r₂ * e.height y) := by ring
          _ = e.height x * (r₁ * e.height x) := by rw [hi]
          _ = r₁ * e.height x ^ 2 := by ring
      have := mul_pos hr₁ hsq
      by_contra hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hr₂.le]
  · intro h
    have hx0 : e.height x ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
    have hy0 : e.height y ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h
    refine ⟨⟨x - e.height x • e.n,
      (ends_mem_line e _).2 (by rw [endsLine_height_sub_smul, sub_self]),
      y - e.height y • e.n, (ends_mem_line e _).2 (by rw [endsLine_height_sub_smul, sub_self]), ?_⟩,
      fun hm => hx0 ((ends_mem_line e x).1 hm), fun hm => hy0 ((ends_mem_line e y).1 hm)⟩
    simp only [vsub_eq_sub, sub_sub_cancel]
    refine Or.inr (Or.inr ⟨e.height x * e.height y, e.height x ^ 2, h,
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx0)), ?_⟩)
    rw [smul_smul, smul_smul]
    congr 1
    ring

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
