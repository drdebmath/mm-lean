module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiSlideShape
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiSlideBuild
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiSlideLower

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Biangular case (c), Pre-regular slides form an interval

Source: [Flocchini2017Uniform] (arXiv version), Thm 5.2.19 case (c) p. 46 (asserted there without
proof; its threshold `r_P` is not the right one, see the notes of #1128), with Lemmas 5.2.7, 5.2.15
pp. 43-45 and the definitions of supporting polygon and Pre-regular (§4.1 p. 19). Subtask of #1128
(#1108).

Case (c): the points on `SEC` form a whole strong class `A = strongClass S e` (a regular
`n/2`-gon on `SEC`); the other class `B` is internal. `bcSlide S M lam` slides every point of `M`
along its ray from the centre `c` of `SED(S)` to the distance `lam` (verbatim `biSlide` of
AsyncPreRegularCoverBiFinite.lean, #1128, which imports this file); `bcLams S M` is the set of
`lam ∈ [R/3, R]` whose slide is Pre-regular (verbatim `biLams`). For `M = B` every distance from
`sInf (bcLams S B)` up to `R` gives a Pre-regular slide.

Expected proof (lane-3 computation in the notes of #1128): let `μ < 2π/n` be the smaller of the two
Biangular angles (the gap from a point of `A` to its neighbour in `B`). A regular `n`-gon centred at
`c`, rotated by `ψ` and with marked edge `j` holding `A_j` and `B_j`, exists iff
`μ - π/n ≤ ψ ≤ π/n` and `lam = R cos ψ / cos (μ - ψ)`; this ratio decreases in `ψ`, so the
Pre-regular slides are exactly `lam ∈ [max (R/3) (R cos(π/n) / cos(μ - π/n)), R]` (the polygon is
centred at `c` by the rotation argument of `bi_caseC_equidistant`). Only the inclusion
"`lam ≥ sInf`, `lam ≤ R` ⇒ Pre-regular" is required, which needs the construction for every
`lam` in that interval and the lower bound (no Pre-regular slide below it, so that the infimum is
the left end); `bcLams` is nonempty (`lam = R`).

| Source | Lean name | Status |
| --- | --- | --- |
| radial slide of the moving class (copy of `biSlide`, `biLams`) | `bcSlide`, `bcLams` | DEFINITION |
| Thm 5.2.19 case (c) p. 46, Pre-regular slides from `r_P` to `R` | `bi_caseC_slide` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Every point of `M` slides along its own ray from the centre of `SED(S)` to the distance `lam`;
the other points of `S` stay (verbatim `biSlide`). -/
def bcSlide (S M : Finset P) (lam : ℝ) : Finset P :=
  S.image fun x => if x ∈ M then center S + (lam / dist x (center S)) • (x - center S) else x

/-- The distances in `[radius S / 3, radius S]` at which the slide of `M` is Pre-regular (verbatim
`biLams`). -/
def bcLams (S M : Finset P) : Set ℝ :=
  {lam | radius S / 3 ≤ lam ∧ lam ≤ radius S ∧ IsPreRegular (bcSlide S M lam)}

/-- Rescaling a vertex of a regular `m`-gon about `c`: for `r ≠ 0`, moving the vertex `polyVertex c r θ m j` along its ray from `c` to the distance `s` (that is, `c + (s / r) • (v - c)`) gives the vertex `polyVertex c s θ m j` of the polygon with the same phase `θ` and radius `s`. -/
theorem bcs1289_scale_vertex (c : P) {r : ℝ} (hr : r ≠ 0) (s θ : ℝ) (m j : ℕ) :
    c + (s / r) • (polyVertex c r θ m j - c) = polyVertex c s θ m j := by
  have h : (c + (s / r) • (polyVertex c r θ m j - c)) - c =
      polyVertex c s θ m j - c := by
    rw [add_sub_cancel_left]
    obtain ⟨hx₀, hx₁⟩ := bcs_shape_vertex_coords c r θ m j
    obtain ⟨hy₀, hy₁⟩ := bcs_shape_vertex_coords c s θ m j
    apply pfs_ext
    · rw [PiLp.smul_apply, smul_eq_mul, hx₀, hy₀, ← mul_assoc, div_mul_cancel₀ _ hr]
    · rw [PiLp.smul_apply, smul_eq_mul, hx₁, hy₁, ← mul_assoc, div_mul_cancel₀ _ hr]
  exact sub_left_injective h

/-- Shape of the slide in the Biangular case (c): if `S` is the union of a regular `m`-gon of radius `radius S` and phase `θ0` (centred at `center S`) and a second `m`-gon of phase `θ0 + α` with vertex radii `d j`, each `0 < d j < radius S`, then sliding the points strictly inside `SEC` to the distance `lam` gives the outer `m`-gon together with the `m`-gon of radius `lam` and phase `θ0 + α`. -/
theorem bcs1289_slide_shape {S : Finset P} {m : ℕ} {θ0 α : ℝ} {d : ℕ → ℝ}
    (hR : 0 < radius S) (hd : ∀ j < m, 0 < d j ∧ d j < radius S)
    (hS : S = (Finset.range m).image (fun j => polyVertex (center S) (radius S) θ0 m j) ∪
      (Finset.range m).image (fun j => polyVertex (center S) (d j) (θ0 + α) m j)) (lam : ℝ) :
    bcSlide S (S.filter fun x => dist x (center S) < radius S) lam =
      (Finset.range m).image (fun j => polyVertex (center S) (radius S) θ0 m j) ∪
        (Finset.range m).image (fun j => polyVertex (center S) lam (θ0 + α) m j) := by
  let A := fun j => polyVertex (center S) (radius S) θ0 m j
  let D := fun j => polyVertex (center S) (d j) (θ0 + α) m j
  let B := fun j => polyVertex (center S) lam (θ0 + α) m j
  let f : P → P := fun x =>
    if x ∈ S.filter (fun x => dist x (center S) < radius S) then
      center S + (lam / dist x (center S)) • (x - center S)
    else x
  change S.image f = (Finset.range m).image A ∪ (Finset.range m).image B
  change S = (Finset.range m).image A ∪ (Finset.range m).image D at hS
  have hA (j : ℕ) : f (A j) = A j := by
    have hdist : dist (A j) (center S) = radius S :=
      bcs_shape_vertex_dist _ _ _ _ _ hR.le
    have hout : A j ∉ S.filter (fun x => dist x (center S) < radius S) := by
      intro hx
      have hlt := (Finset.mem_filter.mp hx).2
      rw [hdist] at hlt
      exact (lt_irrefl _) hlt
    exact if_neg hout
  have hB (j : ℕ) (hj : j ∈ Finset.range m) : f (D j) = B j := by
    obtain ⟨hpos, hlt⟩ := hd j (Finset.mem_range.mp hj)
    have hdist : dist (D j) (center S) = d j :=
      bcs_shape_vertex_dist _ _ _ _ _ hpos.le
    have hmem : D j ∈ S :=
      (congrArg (fun T : Finset P => D j ∈ T) hS).mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem D hj))
    have hin : D j ∈ S.filter (fun x => dist x (center S) < radius S) :=
      Finset.mem_filter.mpr ⟨hmem, by rw [hdist]; exact hlt⟩
    calc
      f (D j) = center S + (lam / d j) • (D j - center S) := by
        simp only [f, if_pos hin, hdist]
      _ = B j := bcs1289_scale_vertex _ hpos.ne' _ _ _ _
  calc
    S.image f = ((Finset.range m).image A ∪ (Finset.range m).image D).image f :=
      congrArg (fun T : Finset P => T.image f) hS
    _ = (Finset.range m).image (f ∘ A) ∪ (Finset.range m).image (f ∘ D) := by
      simp only [Finset.image_union, Finset.image_image]
    _ = _ := by
      congr 1
      · exact Finset.image_congr (fun j _ => hA j)
      · exact Finset.image_congr hB

/-- Thm 5.2.19 case (c): sliding the internal class to any common distance from the least
Pre-regular one up to `R` gives a Pre-regular set. -/
theorem bi_caseC_slide {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h1 : ucfClass S = 1) (hH : ¬ IsHalfDisk S) (hc : center S ∉ S) {e : P} (he : e ∈ S)
    (heS : OnSEC S e) (hE : extPts S = strongClass S e) :
    ∀ lam : ℝ, sInf (bcLams S (S.filter fun x => dist x (center S) < radius S)) ≤ lam →
      lam ≤ radius S →
      IsPreRegular (bcSlide S (S.filter fun x => dist x (center S) < radius S) lam) := by
  obtain ⟨m, θ0, α, d, hm, hα0, hα, hd, hS⟩ := bcs_shape h5 hC h1 hH hc he heS hE
  have hR : 0 < radius S := pcd_radius_pos ⟨e, he⟩ hc
  have hslide := bcs1289_slide_shape hR hd hS
  obtain ⟨hLR, hbuild⟩ := bcs_build (c := center S) (θ0 := θ0) hm hR hα0 hα
  have hmem : radius S ∈ bcLams S (S.filter fun x => dist x (center S) < radius S) := by
    refine ⟨by linarith only [hR], le_rfl, ?_⟩
    rw [hslide]
    exact hbuild _ hLR le_rfl
  have hInf : radius S * Real.cos (Real.pi / (2 * m)) /
      Real.cos (min α (2 * Real.pi / m - α) - Real.pi / (2 * m)) ≤
      sInf (bcLams S (S.filter fun x => dist x (center S) < radius S)) := by
    refine le_csInf ⟨radius S, hmem⟩ ?_
    intro t ht
    obtain ⟨ht₃, htR, htP⟩ := ht
    rw [hslide] at htP
    exact bcs_lower hm hR hα0 hα ht₃ htR htP
  intro lam hlam hle
  rw [hslide]
  exact hbuild lam (hInf.trans hlam) hle

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
