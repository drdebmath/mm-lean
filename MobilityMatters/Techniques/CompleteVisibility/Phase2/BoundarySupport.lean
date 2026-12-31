module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# Phase 2 finite hull: find a nontrivial supporting face at a noncorner

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), §3.3, pp. 339–342 | `phase2_noncorner_support` | PROVED |

Proof (hub task 2067).  The robots are not collinear, so the convex hull `H` of their positions
has nonempty interior in the plane (`interior_convexHull_nonempty_iff_affineSpan_eq_top`).  The
robot `p i` is not in that interior (`OnBoundary`), so a continuous linear functional `f`
separates it from the interior (`geometric_hahn_banach_open_point`); since `H` is the closure of
its interior, `f ≤ f (p i)` on all of `H`.  The Riesz vector of `f`, normalised, is the unit
normal `n`.  Finally `p i` lies in the hull of the other robots: if each of them were strictly on
the negative side of the line `⟪n, · - p i⟫ = 0`, so would be their hull, and `p i` with it.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

theorem phase2_noncorner_support {k : ℕ} (p : Fin k → P) (h : OnBoundary k p)
    (i : Fin k) (hi : p i ∈ convexHull ℝ (p '' {j | j ≠ i})) :
    ∃ (n : P) (j : Fin k), ‖n‖ = 1 ∧ j ≠ i ∧
      (∀ l, inner ℝ n (p l - p i) ≤ 0) ∧ inner ℝ n (p j - p i) = 0 := by
  set S : Set P := Set.range p with hSdef
  -- the hull has nonempty interior
  have h1 : ¬ Module.finrank ℝ (vectorSpan ℝ S) ≤ 1 := fun hle =>
    h.1.2 (collinear_iff_finrank_le_one.2 hle)
  have h2 : Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 :=
    (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace_fin])
  have hvs : vectorSpan ℝ S = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega)
  have haff : affineSpan ℝ S = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty]
    · exact hvs
    · exact ⟨p i, i, rfl⟩
  have hint : (interior (convexHull ℝ S)).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.2 haff
  -- separation of `p i` from the interior
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ S).interior
    isOpen_interior (h.2 i)
  have hle : ∀ z ∈ convexHull ℝ S, f z ≤ f (p i) := by
    intro z hz
    have hz' : z ∈ closure (interior (convexHull ℝ S)) := by
      rw [Convex.closure_interior_eq_closure_of_nonempty_interior (convex_convexHull ℝ S) hint]
      exact subset_closure hz
    exact closure_minimal (fun a ha => (hf a ha).le)
      (isClosed_le f.continuous continuous_const) hz'
  -- the normal
  set v : P := (InnerProductSpace.toDual ℝ P).symm f with hv
  have hvf : ∀ x, inner ℝ v x = f x := fun x => InnerProductSpace.toDual_symm_apply
  have hv0 : v ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := hint
    have h' := hf a ha
    rw [← hvf, ← hvf, h0, inner_zero_left, inner_zero_left] at h'
    exact lt_irrefl _ h'
  set n : P := (‖v‖⁻¹ : ℝ) • v with hn
  have hnorm : ‖n‖ = 1 := norm_smul_inv_norm hv0
  have hinner : ∀ l, inner ℝ n (p l - p i) = ‖v‖⁻¹ * (f (p l) - f (p i)) := by
    intro l
    rw [hn, real_inner_smul_left, hvf, map_sub]
  have hs : ∀ l, inner ℝ n (p l - p i) ≤ 0 := by
    intro l
    rw [hinner]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _))
      (sub_nonpos.2 (hle _ (subset_convexHull ℝ S ⟨l, rfl⟩)))
  -- a second robot on the supporting line
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ inner ℝ n (p j - p i) = 0 := by
    by_contra hno
    push_neg at hno
    have hconv : Convex ℝ {w : P | inner ℝ n w < inner ℝ n (p i)} :=
      convex_halfSpace_lt (innerₛₗ ℝ n).isLinear _
    have hsub : p '' {j | j ≠ i} ⊆ {w : P | inner ℝ n w < inner ℝ n (p i)} := by
      rintro _ ⟨l, hl, rfl⟩
      have hlt : inner ℝ n (p l - p i) < 0 := lt_of_le_of_ne (hs l) (hno l hl)
      rw [inner_sub_right] at hlt
      show inner ℝ n (p l) < inner ℝ n (p i)
      linarith
    have hpi := convexHull_min hsub hconv hi
    exact lt_irrefl _ (show inner ℝ n (p i) < inner ℝ n (p i) from hpi)
  exact ⟨n, j, hnorm, hji, hs, hj⟩

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
