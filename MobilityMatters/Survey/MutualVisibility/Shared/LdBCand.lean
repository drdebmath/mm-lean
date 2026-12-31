module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program

@[expose] public section

/-!
# Mutual visibility, fat robots: the rule of a `cand` robot

Shared helper of `Fat/Bhagat2024Fat/PhaseCertLookS1Lead` (`ld_b_cand`), `PhaseCertS1Step`
(`p1_b_cand`) and `PivotsS1Inv` (`iv_b_cand`), which each had a copy of the proof.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2, rule of a `cand` robot | `b_cand` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- A robot showing `cCand` is handled by `candRule`: `bRule p cCand O = candRule p O`. -/
theorem b_cand (p : P) (O : Finset (P × Col)) : bRule p cCand O = candRule p O := by
  unfold bRule
  rw [ite_eq_right (show ¬ (cCand = cOff ∨ cCand = cMid) by decide), ite_eq_left rfl]

end MobilityMatters.Survey.MutualVisibility.Shared
