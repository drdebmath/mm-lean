module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program

@[expose] public section

/-!
# Mutual visibility, fat robots: the rule of a `horizontal move` robot

Shared helper of `Fat/Bhagat2024Fat/PhaseCertLookS1Lead` (`ld_b_hmove`), `PhaseCertS1Step`
(`p1_b_hmove`), `PivotsS1Inv` (`iv_b_hmove`) and `PivotsS2Horiz` (`sh_b_hmove`), which each had a
copy of the proof.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2, rule of a `horizontal move` robot | `b_hmove` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- A robot showing `cHmove` is handled by `hmoveRule`: `bRule p cHmove O = hmoveRule p O`. -/
theorem b_hmove (p : P) (O : Finset (P × Col)) : bRule p cHmove O = hmoveRule p O := by
  unfold bRule
  rw [ite_eq_right (show ¬ (cHmove = cOff ∨ cHmove = cMid) by decide),
    ite_eq_right (show ¬ (cHmove = cCand) by decide),
    ite_eq_right (show ¬ (cHmove = cVmove) by decide), ite_eq_left rfl]

end MobilityMatters.Survey.MutualVisibility.Shared
