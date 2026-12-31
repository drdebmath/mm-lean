module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.WgArgatSmul

@[expose] public section

/-!
# Shared helper: a positive multiple of `e - c` has the argument of `e` about `c`

Shared helper for the ASYNC Half-disk files (`hxe_arg_pos`, `hs_arg_pos`, `hts_arg_pos` are thin
applications of it). It is the form `y - c = κ • (e - c)` of `ucf_argAt_smul`, which carries the
proof (`Complex.arg_real_mul`). No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform §4.1 pp. 22–32, engine support | `ucf_arg_pos` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- If `κ > 0` and `y - c = κ • (e - c)`, then `argAt c y = argAt c e`. -/
theorem ucf_arg_pos {c y e : P} {κ : ℝ} (hκ : 0 < κ) (h : y - c = κ • (e - c)) :
    argAt c y = argAt c e :=
  ucf_argAt_smul hκ h

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
