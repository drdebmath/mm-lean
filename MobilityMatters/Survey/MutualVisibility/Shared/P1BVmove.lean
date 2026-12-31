module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program

@[expose] public section

/-!
# Mutual visibility, fat robots: the rule of a `vertical move` robot

Shared helper of `Fat/Bhagat2024Fat/PhaseCertS1Step` (`p1_b_vmove`), `PhaseCertificateCore`
(`vmove_out`), `PivotsS1Inv` (`iv_b_vmove`) and `PivotsS2Horiz` (`sh_b_vmove`), which each had a
copy of the proof.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2, rule of a `vertical move` robot | `b_vmove` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- A robot showing `cVmove` turns `cHmove` and moves horizontally to `hDest p O`. -/
theorem b_vmove (p : P) (O : Finset (P × Col)) : bRule p cVmove O = (cHmove, hDest p O) := by
  unfold bRule
  rw [if_neg (show ¬ (cVmove = cOff ∨ cVmove = cMid) by decide),
    if_neg (show ¬ (cVmove = cCand) by decide), if_pos rfl]

end MobilityMatters.Survey.MutualVisibility.Shared
