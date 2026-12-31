module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Shared helper: distance between two points of a parametrised line

| Source | Lean name | Status |
| --- | --- | --- |
| Helper (no paper statement): `dist (c + t • v) (c + k • v) = |t - k| * ‖v‖` | `MobilityMatters.Survey.UniformCircleFormation.Shared.dist_line_smul_shared` | PROVED |

The proof was previously repeated in `AsyncCircleCautiousSegments` (`cautiousSeg_dist_line`),
`AsyncCirclePhaseCautious` (`pcSeg_dist_line`) and `AsyncPreRegularIntercept`
(`icvSeg_dist_line`); those names stay as thin applications at the plane `P`
(cleanup task #4971). The lemma is stated for any real normed space.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Shared

/-- Two points `c + t • v` and `c + k • v` of the line through `c` with direction `v` are at distance `|t - k| * ‖v‖`. -/
theorem dist_line_smul_shared {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c v : E) (t k : ℝ) : dist (c + t • v) (c + k • v) = |t - k| * ‖v‖ := by
  rw [dist_eq_norm, show c + t • v - (c + k • v) = (t - k) • v by module, norm_smul,
    Real.norm_eq_abs]

end MobilityMatters.Survey.UniformCircleFormation.Shared
