module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePolyEdges

@[expose] public section

/-!
# Shared helper: the outward edge normal of a regular polygon depends only on `k % n`

A support lemma for the supporting-polygon arguments of `Survey/UniformCircleFormation`
([Flocchini2017Uniform] (arXiv version), Lemma 5.2.34 pp. 56-57 and Lemma 5.2.26 pp. 50-51).
It replaces the identical proof bodies of `supUnique_normal_mod` (`AsyncCircleSupportingUnique.lean`),
`p4e_normal_mod` (`AsyncPreRegularCoverPeriodicFourEnd.lean`) and `p3e_normal_mod`
(`AsyncPreRegularCoverPeriodicThreeEnd.lean`), which stay as thin applications (task #5081).
No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim): edge normals are `n`-periodic in the edge index | `polyEdgesNormal_mod` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The outward normal `polyEdgesNormal φ n k` of edge `k` depends only on `k % n` (for `0 < n`),
by `2π`-periodicity of cosine and sine. -/
theorem polyEdgesNormal_mod (φ : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    polyEdgesNormal φ n k = polyEdgesNormal φ n (k % n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnn : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn'
  have hi : (k : ℝ) = (n : ℝ) * ((k / n : ℕ) : ℝ) + ((k % n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k n).symm
  have harg : φ + Real.pi * (2 * (k : ℝ) + 1) / n =
      (φ + Real.pi * (2 * ((k % n : ℕ) : ℝ) + 1) / n) + ((k / n : ℕ) : ℝ) * (2 * Real.pi) := by
    linear_combination (2 * Real.pi / n) * hi + (2 * Real.pi * ((k / n : ℕ) : ℝ)) * hnn
  unfold polyEdgesNormal
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
