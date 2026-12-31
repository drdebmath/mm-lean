module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Program

@[expose] public section

/-!
# Mutual visibility, fat robots: the rule of an `off`/`mid` robot without a two-pivot view

Shared helper of `Fat/Bhagat2024Fat/PhaseCertS1Step` (`p1_b_off`), `PhaseCertificateCore`
(`b_off_eq`) and `PivotsS1Inv` (`iv_b_off`), which each had a copy of the proof.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2, `bRule` of an `off`/`mid` robot is `selectRule` | `b_off` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- For `col = cOff` or `col = cMid`, and under `¬ TwoPiv O`, the full rule `bRule p col O`
coincides with `selectRule p col O`: `bRule` dispatches to `offRule`, whose `TwoPiv` branch is
excluded. -/
theorem b_off (p : P) (col : Col) (O : Finset (P × Col)) (hc : col = cOff ∨ col = cMid)
    (hT : ¬ TwoPiv O) : bRule p col O = selectRule p col O := by
  unfold bRule offRule
  rw [if_pos hc, if_neg (fun h => hT h.1)]

end MobilityMatters.Survey.MutualVisibility.Shared
