module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupAccNormPolar

@[expose] public section

/-!
# Regular polygon disks

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform §4.1, SEC of a regular polygon | `acc_poly_center` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Thin application of `ucf_norm_polar`. -/
theorem acc_norm_polar (c : P) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    ‖c + !₂[r * Real.cos s, r * Real.sin s] - c‖ = r :=
  ucf_norm_polar c hr s

/-- Thin application of `ucf_sum_cos_sin`. -/
theorem acc_sum_cos_sin (φ : ℝ) {n : ℕ} (hn : 1 < n) :
    ∑ j ∈ Finset.range n, Real.cos (φ + 2 * Real.pi * j / n) = 0 ∧
      ∑ j ∈ Finset.range n, Real.sin (φ + 2 * Real.pi * j / n) = 0 :=
  ucf_sum_cos_sin φ hn

/-- Thin application of `ucf_poly_norm`. -/
theorem acc_poly_norm (c : P) {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) (n j : ℕ) :
    ‖polyVertex c r φ n j - c‖ = r :=
  ucf_poly_norm c hr φ n j

/-- The smallest enclosing disk of a regular polygon is its circumscribed disk. Thin application of `ucf_poly_center`. -/
theorem acc_poly_center (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    center ((Finset.range n).image (polyVertex c r φ n)) = c ∧
      radius ((Finset.range n).image (polyVertex c r φ n)) = r :=
  ucf_poly_center c hr φ hn

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
