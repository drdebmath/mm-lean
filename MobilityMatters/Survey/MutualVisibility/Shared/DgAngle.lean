module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program

@[expose] public section

/-!
# Shared fact (fat robots, [Bhagat2024Fat]): the angle of the upward move

Status: PROVED.  One reusable lemma replacing four identical copies (`PhaseCertArrDodge.dg_angle`,
`PhaseCertPostLookOff.d_angle`, `PrefreeGeo.al_angle`, `SafetyOffAlign.oa_angle`).  The four
old names stay as thin applications.  New helper, no survey claim.

| source | Lean name | status |
|---|---|---|
| (geometry) `upAngle p O κ ∈ [0, π/8]` | `upAngle_mem_Icc` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.DgAngle

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- The angle of an upward move lies in `[0, π/8]`, for every position, view and side parameter. -/
theorem upAngle_mem_Icc (p : P) (O : Finset (P × Col)) (κ : ℝ) :
    0 ≤ upAngle p O κ ∧ upAngle p O κ ≤ Real.pi / 8 := by
  unfold upAngle
  split_ifs with h
  · have h1 := Real.arccos_nonneg
      (Real.sqrt (1 - ((awayLowS p O κ).sup' h (fun x => (x.1 1 - p 1) / dist x.1 p)) ^ 2))
    have h2 := Real.arccos_le_pi_div_two.2 (Real.sqrt_nonneg
      (1 - ((awayLowS p O κ).sup' h (fun x => (x.1 1 - p 1) / dist x.1 p)) ^ 2))
    constructor <;> linarith
  · constructor <;> linarith [Real.pi_pos]

end MobilityMatters.Survey.MutualVisibility.Shared.DgAngle
