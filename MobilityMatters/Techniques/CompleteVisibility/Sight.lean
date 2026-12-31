module

public import MobilityMatters.Assemble.Plane.Sight
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# UCF opaque lights FSYNC, CV phase (hub task #1886 split): what an opaque robot can tell

With distinct positions, the nearest robot on every segment from a robot is in its sight
(`SeesOpaque`), so global collinearity and interior-of-hull status are decided by the robots in
sight. Used by every phase of [Sharma2016Complete] (lines of view, p. 331).

| Source | Lean | Status |
|---|---|---|
| [Sharma2016Complete] p. 331, lines of view: the first robot on a segment is seen | `exists_sees_on_segment` | PROVED |
| collinearity is decided by the robots in sight | `collinear_iff_sight` | PROVED |
| interior of the hull is decided by the robots in sight | `mem_interior_iff_sight` | PROVED |

Proofs (hub task #1942): the nearest robot on `[p i, p j]` other than `i` is seen; hence every
`p j - p i` is `μ • (p l - p i)` with `μ ≥ 1` and `l = i` or seen (`exists_seen_ray`). Collinearity
follows directly; for the interior, the homothety at `p i` of ratio `1 / ∑ μ` maps every robot into
the hull of the seen ones, and it is an open map fixing `p i`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- A point of a segment `[x, y]` written as `a • x + b • y` is `x + b • (y - x)`. -/
theorem seg_sub_aux {x y z : P} {a b : ℝ} (hab : a + b = 1) (h : a • x + b • y = z) :
    z - x = b • (y - x) := by
  rw [← h, show a = 1 - b by linarith]
  simp only [sub_smul, smul_sub, one_smul]
  abel

/-- On the segment `[p i, p j]` (with `i ≠ j`), there is a robot `l ≠ i` that `i` sees (opaquely).

`SeesOpaque p i l` means no third robot lies on the open segment `[p i, p l]`. The hypotheses
`Function.Injective p` and `i ≠ j` are what the proof uses: injectivity gives `p l ≠ p i`
for `l ≠ i`, and `i ≠ j` guarantees the set of robots on the segment is nonempty.

Downstream use: every `j ≠ i` has a seen robot `l` on the same ray direction as `p j`;
this is the step that turns collinearity and interior-of-hull questions into questions about
the robots in sight of `i`. -/
theorem exists_sees_on_segment {k : ℕ} (p : Fin k → P) (hp : Function.Injective p)
    (i j : Fin k) (hij : i ≠ j) :
    ∃ l, l ≠ i ∧ SeesOpaque p i l ∧ p l ∈ segment ℝ (p i) (p j) := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter (fun l => l ≠ i ∧ p l ∈ segment ℝ (p i) (p j))
  have hne : S.Nonempty := ⟨j, by simp [S, Ne.symm hij, right_mem_segment]⟩
  obtain ⟨l, hlS, hmin⟩ := S.exists_min_image (fun l => dist (p i) (p l)) hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hlS
  refine ⟨l, hlS.1, ?_, hlS.2⟩
  intro m hmi hml hm
  have hmseg : p m ∈ segment ℝ (p i) (p j) :=
    (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hlS.2
      (openSegment_subset_segment _ _ _ hm)
  have h1 := hmin m (by simp [S, hmi, hmseg])
  obtain ⟨a, b, ha, hb, hab, h⟩ := hm
  have hb1 : b < 1 := by linarith
  have hli : p l ≠ p i := fun e => hlS.1 (hp e)
  have hpos : 0 < ‖p l - p i‖ := norm_pos_iff.2 (sub_ne_zero.2 hli)
  have hd : dist (p i) (p m) = b * ‖p l - p i‖ := by
    rw [dist_comm, dist_eq_norm, seg_sub_aux hab h, norm_smul, Real.norm_of_nonneg hb.le]
  have hd' : dist (p i) (p l) = ‖p l - p i‖ := by rw [dist_comm, dist_eq_norm]
  rw [hd, hd'] at h1
  nlinarith

/-- Every robot `j` lies on a ray from `p i` through `p i` itself or a robot in sight of `i`,
at a factor `μ ≥ 1`. -/
theorem exists_seen_ray {k : ℕ} (p : Fin k → P) (hp : Function.Injective p) (i j : Fin k) :
    ∃ l, (l = i ∨ SeesOpaque p i l) ∧ ∃ μ : ℝ, 1 ≤ μ ∧ p j - p i = μ • (p l - p i) := by
  by_cases hij : i = j
  · subst hij; exact ⟨i, Or.inl rfl, 1, le_rfl, by simp⟩
  obtain ⟨l, hli, hs, hseg⟩ := exists_sees_on_segment p hp i j hij
  refine ⟨l, Or.inr hs, ?_⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  have hsub := seg_sub_aux hab h
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hsub
    exact hli (hp hsub)
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  refine ⟨b⁻¹, (one_le_inv₀ hbpos).2 (by linarith), ?_⟩
  rw [hsub, smul_smul, inv_mul_cancel₀ hb0, one_smul]

/-- Collinearity of all robot positions is decided by the robots in sight of `i`:
the whole set `Set.range p` is collinear iff the subset `{l | l = i ∨ SeesOpaque p i l}` is.

Hypotheses: `p` is injective (distinct positions) and `i` is a fixed robot index.
The forward direction is a subset; the reverse uses `exists_seen_ray`: every other robot
lies on the ray from `p i` through `p l` (with `l = i` or `l` in sight) at a factor `μ ≥ 1`,
so a direction vector for the seen subset extends to all points.

Downstream use: reduces collinearity of the whole configuration to the sight set,
which is what a local observer can compute. -/
theorem collinear_iff_sight {k : ℕ} (p : Fin k → P) (hp : Function.Injective p) (i : Fin k) :
    Collinear ℝ (Set.range p) ↔ Collinear ℝ (p '' {l | l = i ∨ SeesOpaque p i l}) := by
  constructor
  · intro h; exact h.subset (Set.image_subset_range _ _)
  · intro h
    have hi : p i ∈ p '' {l | l = i ∨ SeesOpaque p i l} := ⟨i, Or.inl rfl, rfl⟩
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem hi).1 h
    refine (collinear_iff_of_mem (Set.mem_range_self i)).2 ⟨v, ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨l, hl, μ, -, hμ⟩ := exists_seen_ray p hp i j
    obtain ⟨r, hr⟩ := hv (p l) ⟨l, hl, rfl⟩
    refine ⟨μ * r, ?_⟩
    rw [vadd_eq_add] at hr ⊢
    rw [hr, add_sub_cancel_right, smul_smul] at hμ
    exact sub_eq_iff_eq_add.1 hμ

/-- Interior-of-hull membership of `p i` is decided by the robots in sight of `i`:
`p i` is in the interior of the convex hull of all positions iff it is in the interior
of the convex hull of the seen positions `{l | l = i ∨ SeesOpaque p i l}`.

Hypotheses: `p` is injective (distinct positions) and `i` is a fixed robot index.
The reverse direction is a subset; the forward direction uses `exists_seen_ray` and a
homothety at `p i` of ratio `1 / ∑ μ` that maps every position into the hull of the seen
positions and is an open map fixing `p i`.

Downstream use: a local observer can decide interior-of-hull status from the sight set
alone; this is the step in the CompleteVisibility/Sight phase of [Sharma2016Complete]. -/
theorem mem_interior_iff_sight {k : ℕ} (p : Fin k → P) (hp : Function.Injective p) (i : Fin k) :
    p i ∈ interior (convexHull ℝ (Set.range p)) ↔
      p i ∈ interior (convexHull ℝ (p '' {l | l = i ∨ SeesOpaque p i l})) := by
  constructor
  · intro hx
    rw [mem_interior] at hx ⊢
    obtain ⟨U, hUsub, hUo, hxU⟩ := hx
    choose L hL μ hμ1 hμ using fun j => exists_seen_ray p hp i j
    set M : ℝ := ∑ j, μ j with hMdef
    have hM : ∀ j, μ j ≤ M := fun j =>
      Finset.single_le_sum (f := μ) (fun j _ => by linarith [hμ1 j]) (Finset.mem_univ j)
    have Mpos : 0 < M := lt_of_lt_of_le one_pos ((hμ1 i).trans (hM i))
    set h : P →ᵃ[ℝ] P := AffineMap.homothety (p i) M⁻¹ with hh
    have hA : Set.range p ⊆ h ⁻¹' convexHull ℝ (p '' {l | l = i ∨ SeesOpaque p i l}) := by
      rintro _ ⟨j, rfl⟩
      have e : h (p j) = p i + (M⁻¹ * μ j) • (p (L j) - p i) := by
        rw [hh, AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub, hμ j, smul_smul, add_comm]
      rw [Set.mem_preimage, e]
      refine (convex_convexHull ℝ _).add_smul_sub_mem
        (subset_convexHull ℝ _ (Set.mem_image_of_mem p (Or.inl rfl : i = i ∨ SeesOpaque p i i)))
        (subset_convexHull ℝ _ (Set.mem_image_of_mem p (hL j))) ⟨?_, ?_⟩
      · exact mul_nonneg (inv_nonneg.2 Mpos.le) (by linarith [hμ1 j])
      · rw [inv_mul_eq_div, div_le_one Mpos]; exact hM j
    have hAB := convexHull_min hA ((convex_convexHull ℝ _).affine_preimage h)
    refine ⟨h '' U, ?_, AffineMap.homothety_isOpenMap (p i) M⁻¹ (inv_ne_zero Mpos.ne') U hUo,
      ⟨p i, hxU, by simp [hh]⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hAB (hUsub hy)
  · exact fun hx => interior_mono (convexHull_mono (Set.image_subset_range _ _)) hx

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
