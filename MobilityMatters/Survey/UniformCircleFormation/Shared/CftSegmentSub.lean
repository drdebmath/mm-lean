module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# ASYNC uniform circle formation: shared affine-combination displacement (cleanup of task #6698)

One proof that an affine combination `q = s • a + t • b` with `s + t = 1` shifts relative to any
point `c` as `q - c = s • (a - c) + t • (b - c)`. It replaces the identical copies
`cft_segment_sub` (AsyncCircleCentralHalfCoRadialFresh), `fresh_segment_sub`
(AsyncCircleCoRadialFresh) and `hxd_seg_sub` (AsyncCirclePhaseHalfExitCoRadialLeaveInnerDisk),
which stay as thin applications. No survey row is touched.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) displacement of an affine combination | `ucf_segment_sub` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- A convex combination `q = s • a + t • b` with `s + t = 1` shifts relative to any centre `c` as
`q - c = s • (a - c) + t • (b - c)`. No bounds on `s` and `t` are assumed. -/
theorem ucf_segment_sub {c a b q : P} {s t : ℝ} (hst : s + t = 1)
    (hq : s • a + t • b = q) :
    q - c = s • (a - c) + t • (b - c) := by
  rw [← hq, smul_sub, smul_sub]
  have h := add_smul s t c
  rw [hst, one_smul] at h
  calc
    s • a + t • b - c = s • a + t • b - (s • c + t • c) := by rw [← h]
    _ = s • a - s • c + (t • b - t • c) := by abel

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
