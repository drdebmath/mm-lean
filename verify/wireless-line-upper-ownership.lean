import MobilityMatters.Survey.EvacuationLineNative.Wireless

open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationLine

-- The canonical parametric upper witness; exactness is declared cost only.
example (k : ℕ) (hk : 2 ≤ k) :
    RClaim (model_line_wireless k) Bound.finite Bound.finite Bound.finite
      (RBound.exact 3) := WirelessClonedUpper.cloned_real_exact hk

-- Older two-robot special-case derivation, not a same-type alias of the above.
example : Claims.evacuation.obligation_Bampas2019Speeds_line_wireless_1
    (model_line_wireless 2) rfl := line_wireless_result

#print axioms WirelessClonedUpper.cloned_real_exact
#print axioms line_wireless_result
#print axioms Native.Wireless.nativeModelLineWirelessUpper3
#print axioms Native.Wireless.nativeModelLineWirelessDeclaredCost3
#print axioms Native.Wireless.sourceUpperBY1995_line_wireless_0
#print axioms Native.Wireless.sourceBampas2019Speeds_line_wireless_1
