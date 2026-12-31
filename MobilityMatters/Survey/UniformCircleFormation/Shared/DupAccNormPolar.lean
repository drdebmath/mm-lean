module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom

@[expose] public section

/-!
# Shared: polar points, sums of equally spaced angles and the enclosing disk of a regular polygon

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform §4.1 (SEC of a regular polygon), Thm 5.4.3 pp. 73–75 (helper) | `ucf_norm_polar`, `ucf_sum_cos_sin`, `ucf_poly_norm`, `ucf_poly_center` | PROVED |

Replaces the identical proofs `acc_*` (AsyncCircleRegularDisk) and `dfps_*` (DupFsuoPolyStep), which are now thin applications.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- For `0 ≤ r`, the point `c + !₂[r * Real.cos s, r * Real.sin s]` lies at distance `r` from `c`: its norm from `c` is `r`. The angle `s` is unrestricted, and `r = 0` is allowed. -/
theorem ucf_norm_polar (c : P) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    ‖c + !₂[r * Real.cos s, r * Real.sin s] - c‖ = r := by
  have h : ‖c + !₂[r * Real.cos s, r * Real.sin s] - c‖ ^ 2 =
      dot (c + !₂[r * Real.cos s, r * Real.sin s] - c)
        (c + !₂[r * Real.cos s, r * Real.sin s] - c) := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
  have h2 : dot (c + !₂[r * Real.cos s, r * Real.sin s] - c)
      (c + !₂[r * Real.cos s, r * Real.sin s] - c) = r ^ 2 := by
    simp only [dot, add_sub_cancel_left]
    simp
    nlinarith [Real.sin_sq_add_cos_sq s]
  exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 (h.trans h2)

/-- For `1 < n`, the cosines and the sines of the `n` equally spaced angles `φ + 2 * Real.pi * j / n` for `j ∈ Finset.range n` each sum to `0`. The phase `φ` is unrestricted. -/
theorem ucf_sum_cos_sin (φ : ℝ) {n : ℕ} (hn : 1 < n) :
    ∑ j ∈ Finset.range n, Real.cos (φ + 2 * Real.pi * j / n) = 0 ∧
      ∑ j ∈ Finset.range n, Real.sin (φ + 2 * Real.pi * j / n) = 0 := by
  have hz : ∑ j ∈ Finset.range n,
      Complex.exp (((φ + 2 * Real.pi * j / n : ℝ) : ℂ) * Complex.I) = 0 := by
    have hprim := Complex.isPrimitiveRoot_exp n (by omega)
    have hg := hprim.geom_sum_eq_zero hn
    have he : ∀ j ∈ Finset.range n,
        Complex.exp (((φ + 2 * Real.pi * j / n : ℝ) : ℂ) * Complex.I) =
          Complex.exp (φ * Complex.I) * Complex.exp (2 * Real.pi * Complex.I / n) ^ j := by
      intro j _
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl he, ← Finset.mul_sum, hg, mul_zero]
  constructor
  · have h := congrArg Complex.re hz
    rw [Complex.re_sum, Complex.zero_re] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => (Complex.exp_ofReal_mul_I_re _).symm
  · have h := congrArg Complex.im hz
    rw [Complex.im_sum, Complex.zero_im] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => (Complex.exp_ofReal_mul_I_im _).symm

/-- For `0 ≤ r`, every vertex `polyVertex c r φ n j` of the regular `n`-gon with centre `c`, radius `r` and phase `φ` is at distance `r` from `c`. The indices `n` and `j` and the phase `φ` are unrestricted. -/
theorem ucf_poly_norm (c : P) {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) (n j : ℕ) :
    ‖polyVertex c r φ n j - c‖ = r :=
  ucf_norm_polar c hr _

/-- For `0 < r` and `2 ≤ n`, the finite set of vertices `polyVertex c r φ n j` for `j ∈ Finset.range n` has smallest enclosing disc centred at `c` with radius `r`: `center` of that image set is `c` and `radius` of that image set is `r`. The phase `φ` is unrestricted. -/
theorem ucf_poly_center (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    center ((Finset.range n).image (polyVertex c r φ n)) = c ∧
      radius ((Finset.range n).image (polyVertex c r φ n)) = r := by
  have hne : ((Finset.range n).image (polyVertex c r φ n)).Nonempty :=
    (Finset.nonempty_range_iff.2 (by omega)).image _
  have hd : ∀ j, dist (polyVertex c r φ n j) c = r := fun j => by
    rw [dist_eq_norm]; exact ucf_poly_norm c hr.le φ n j
  have hsed : IsSED ((Finset.range n).image (polyVertex c r φ n)) c r := by
    refine ⟨fun t ht => ?_, fun c' ρ' h => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      exact (hd j).le
    · obtain ⟨hcos, hsin⟩ := ucf_sum_cos_sin φ (n := n) (by omega)
      have hdot : ∀ j : ℕ, dot (c' - c) (polyVertex c r φ n j - c) =
          (c' - c).ofLp 0 * r * Real.cos (φ + 2 * Real.pi * j / n) +
            (c' - c).ofLp 1 * r * Real.sin (φ + 2 * Real.pi * j / n) := by
        intro j
        unfold polyVertex dot
        simp only [add_sub_cancel_left]
        simp
        ring
      have hsum : ∑ j ∈ Finset.range n, dot (c' - c) (polyVertex c r φ n j - c) =
          ∑ j ∈ Finset.range n, (0 : ℝ) := by
        simp_rw [hdot]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcos, hsin]
        simp
      obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le
        (Finset.nonempty_range_iff.2 (by omega)) hsum.le
      have hle' : dot (c' - c) (polyVertex c r φ n j - c) ≤ 0 := hle
      have e := norm_sub_sq_real (polyVertex c r φ n j - c) (c' - c)
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, hd j,
        real_inner_comm, inner_eq_dot] at e
      have hρ := h _ (Finset.mem_image_of_mem _ hj)
      have hdn := dist_nonneg (x := polyVertex c r φ n j) (y := c')
      have hD : r ≤ dist (polyVertex c r φ n j) c' := by
        by_contra hlt
        push Not at hlt
        nlinarith [sq_nonneg ‖c' - c‖]
      linarith
  have hu := isSED_unique hsed (isSED_center hne)
  exact ⟨hu.1.symm, hu.2.symm⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
