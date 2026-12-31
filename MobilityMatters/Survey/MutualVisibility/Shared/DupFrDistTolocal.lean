module

public import MobilityMatters.Plane.LCM

@[expose] public section

/-!
# A frame scales distances by its unit

Shared helper of the Alsaedi `Program` module (FatFsync) and the FstaSsync `LocalMoves` module
(deduplicated from their copies `fr_dist_toLocal` / `lm_dist_toLocal`).

| Source | Lean declaration | Status |
| --- | --- | --- |
| helper (no paper statement) | `dup_dist_toLocal` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Plane

/-- A frame scales distances by its unit: the distance between `F.toLocal x` and `F.toLocal y` is `F.scale * dist x y`. -/
theorem dup_dist_toLocal (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y := by
  have h00 := congrFun (congrFun F.orthogonal 0) 0
  have h01 := congrFun (congrFun F.orthogonal 0) 1
  have h11 := congrFun (congrFun F.orthogonal 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one] at h00 h01 h11
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    ← Real.sqrt_sq F.scale_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [Frame.toLocal, Real.dist_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    WithLp.ofLp_toLp, WithLp.ofLp_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sq_abs]
  linear_combination (F.scale ^ 2 * (x.ofLp 0 - y.ofLp 0) ^ 2) * h00 +
    (2 * F.scale ^ 2 * (x.ofLp 0 - y.ofLp 0) * (x.ofLp 1 - y.ofLp 1)) * h01 +
    (F.scale ^ 2 * (x.ofLp 1 - y.ofLp 1) ^ 2) * h11

end MobilityMatters.Survey.MutualVisibility.Shared
