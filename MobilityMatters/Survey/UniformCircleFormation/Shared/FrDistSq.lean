module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared helper: squared distance along a line

A support lemma used by the smallest-enclosing-disk arguments of `Survey/UniformCircleFormation`
(moving the centre of a disk a little in a direction `d`, as in §4.1, p. 19 of
[Flocchini2017Uniform]). No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 19, engine support | `ucf_dist_sq_add_smul` | PROVED |

The seven former copies (`fr_dist_sq`, `ft_dist_sq`, `chg_dist_sq`, `iif_dist_sq`, `rif_dist_sq`,
`au_dist_sq`, `na_dist_sq`) are now one-line applications of it.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The squared distance from `x` to the point `c + t • d` expanded in `t`. -/
theorem ucf_dist_sq_add_smul (x c d : P) (t : ℝ) :
    dist x (c + t • d) ^ 2 = dist x c ^ 2 - 2 * t * dot d (x - c) + t ^ 2 * dot d d := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, dot, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    Real.dist_eq, sq_abs]
  ring

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
