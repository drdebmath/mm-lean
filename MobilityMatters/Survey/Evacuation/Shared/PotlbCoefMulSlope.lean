module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Shared coefficient identity for the potential step

For `E > 0` and `F > 0`, the arctan coefficient and slope of the potential step satisfy
`(K / (h * √(E * F))) * √(F / E) = K / (h * E)`. This was proved identically in the four
range files `Rows/DiskPriorityPotentialLeftBound`, `Rows/DiskPriorityPotentialLeftBoundLarge`,
`Rows/DiskPriorityPotentialLeftBoundMid` and `Rows/DiskPriorityPotentialLeftBoundSmall`;
it is factored here once (hub task #4827) and kept as thin aliases there.

| source | Lean name | status |
| --- | --- | --- |
| coefficient identity for the potential step, [Czyzowicz2018Priority] Thm 1 analysis (formalisation device) | `potlb_coef_mul_slope` | PROVED |
-/

namespace MobilityMatters.Survey.Evacuation.Shared

/-- `C0 * κ = K / (h * E)` with `C0 = K / (h * √(E * F))` and `κ = √(F / E)`, for
`E > 0` and `F > 0`. -/
lemma potlb_coef_mul_slope (h K E F : ℝ) (hE : 0 < E) (hF : 0 < F) :
    K / (h * Real.sqrt (E * F)) * Real.sqrt (F / E) = K / (h * E) := by
  rw [Real.sqrt_mul hE.le, Real.sqrt_div' F hE.le]
  have hsE : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  have hsF : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
  have hEE : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE.le
  rw [div_mul_div_comm, show h * (Real.sqrt E * Real.sqrt F) * Real.sqrt E =
    h * (Real.sqrt E * Real.sqrt E) * Real.sqrt F by ring, hEE]
  rw [show K * Real.sqrt F = Real.sqrt F * K by ring,
    show h * E * Real.sqrt F = Real.sqrt F * (h * E) by ring, mul_div_mul_left _ _ hsF.ne']

end MobilityMatters.Survey.Evacuation.Shared
