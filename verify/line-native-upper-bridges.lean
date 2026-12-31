import MobilityMatters.Survey.EvacuationLineNative.Contract

open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationLine

example (k : ℕ) (hk : 2 ≤ k) :
    RClaim MobilityMatters.Survey.Evacuation.Models.model_line_wireless
      (Bound.exact k) Bound.finite Bound.finite (RBound.atMost 3) :=
  Native.Wireless.nativeModelLineWirelessUpper3 k hk

example (k : ℕ) (hk : 2 ≤ k) :
    RClaim MobilityMatters.Survey.Evacuation.Models.model_line_f2f
      (Bound.exact k) Bound.finite Bound.finite (RBound.atMost 9) :=
  Native.F2F.nativeModelLineF2Fupper9 k hk

example : Claims.evacuation.obligation_BaezaYates1995Parallel_line_wireless_0
    MobilityMatters.Survey.Evacuation.Models.model_line_wireless
    MobilityMatters.Survey.Evacuation.Models.model_line_wireless_assumptions :=
  Native.Wireless.sourceUpperBY1995_line_wireless_0
example : Claims.evacuation.obligation_Bampas2019Speeds_line_wireless_1
    MobilityMatters.Survey.Evacuation.Models.model_line_wireless
    MobilityMatters.Survey.Evacuation.Models.model_line_wireless_assumptions :=
  Native.Wireless.sourceBampas2019Speeds_line_wireless_1
example : Claims.evacuation.obligation_BaezaYates1995Parallel_line_f2f_0
    MobilityMatters.Survey.Evacuation.Models.model_line_f2f
    MobilityMatters.Survey.Evacuation.Models.model_line_f2f_assumptions :=
  Native.F2F.generatedClaims_BaezaYates1995Parallel_line_f2f_0
example : Claims.evacuation.obligation_Chrobak2015GroupSearch_line_f2f_1
    MobilityMatters.Survey.Evacuation.Models.model_line_f2f
    MobilityMatters.Survey.Evacuation.Models.model_line_f2f_assumptions :=
  Native.F2F.generatedClaims_Chrobak2015GroupSearch_line_f2f_1

#print axioms Native.Contract.only_deadline
#print axioms Native.Contract.original_cost
#print axioms Native.Contract.original_goal
#print axioms Native.F2F.source_program_identity
#print axioms Native.F2F.native_admissible
#print axioms Native.F2F.simultaneous_arrival
#print axioms Native.F2F.nativeModelLineF2Fupper9
#print axioms Native.F2F.uniform_solver
#print axioms Native.F2F.nonvacuous
#print axioms Native.Wireless.source_program_identity
#print axioms Native.Wireless.nativeCommOk
#print axioms Native.Wireless.native_admissible
#print axioms Native.Wireless.simultaneous_arrival
#print axioms Native.Wireless.nativeModelLineWirelessUpper3
#print axioms Native.Wireless.uniform_solver
#print axioms Native.Wireless.nonvacuous
