module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Uniform circle formation: extensionality for points of the plane

Source: elementary (no paper statement). The proof was repeated as `tss_pt_ext`
(`AsyncCircleSecSymmetry`), `mlg_pt_ext` (`AsyncManyLinkGeometry`) and `bao_pt_ext`
(`AsyncPreRegularCoverBiAllSECOrder`) (cleanup task #6697); those names are now thin applications
of `ucf_pt_ext`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_pt_ext` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Two points `a` and `b` of `P` with equal first coordinates (`a.ofLp 0 = b.ofLp 0`) and equal second coordinates (`a.ofLp 1 = b.ofLp 1`) are equal. -/
theorem ucf_pt_ext {a b : P} (h0 : a.ofLp 0 = b.ofLp 0) (h1 : a.ofLp 1 = b.ofLp 1) : a = b := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · exact h0
  · exact h1

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
