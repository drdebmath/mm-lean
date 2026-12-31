import MobilityMatters.Survey.EvacuationLineF2FUpper

open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationLine
open DoublingAdapter

example : Claims.evacuation.obligation_BaezaYates1995Parallel_line_f2f_0
    (model_line_f2f 2) rfl := obligation_BaezaYates1995Parallel_line_f2f_0

example (k : ℕ) (hk : 2 ≤ k) :
    Claims.evacuation.obligation_Chrobak2015GroupSearch_line_f2f_1
      (model_line_f2f k) rfl := obligation_Chrobak2015GroupSearch_line_f2f_1 k hk

#print axioms synchronizedPos_physical
#print axioms synchronizedPos_f2f
#print axioms synchronizedPos_reaches
#print axioms line_f2f_atMost_nine
#print axioms obligation_BaezaYates1995Parallel_line_f2f_0
#print axioms obligation_Chrobak2015GroupSearch_line_f2f_1
#print axioms synchronized_uniform_solver
