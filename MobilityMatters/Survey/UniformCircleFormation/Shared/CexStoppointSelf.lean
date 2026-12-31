module

public import MobilityMatters.Plane.LCM

@[expose] public section

/-!
# Shared helper: a non-rigid stop towards one's own position

| Source | Lean name | Status |
| --- | --- | --- |
| Helper (no paper statement): `stopPoint p p τ δ = p` | `MobilityMatters.Survey.UniformCircleFormation.Shared.stopPoint_self_shared` | PROVED |

The proof was previously repeated in `AsyncCirclePhaseCentralExit` (`cex_stopPoint_self`),
`AsyncCirclePhaseHalfShortDepart` (`hsdep_stop_self`), `AsyncCirclePhaseHalfShortRelayFinish`
(`hsrf_stop_self`) and `AsyncTriangleRun` (`stopPoint_self`); those names stay as thin
applications (cleanup task #4873).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Shared

open MobilityMatters.Plane

/-- A *Move* from `p` towards `p` stops at `p` for every stop parameter `τ` and `δ`: the stop point lies in the segment `[p, p]`, which is the singleton `{p}`. -/
theorem stopPoint_self_shared (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  have := stopPoint_mem_segment p p τ δ
  rwa [segment_same, Set.mem_singleton_iff] at this

end MobilityMatters.Survey.UniformCircleFormation.Shared
