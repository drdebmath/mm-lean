module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Algorithms 3-4): the `Off` branch of `rule`

Shared helper of `ProgressWindow` and `ProgressCoreNC`.  Status: PROVED.

| source | Lean name | status |
| --- | --- | --- |
| [Poudel2021FaultTolerant] Algorithms 3-4: an unblocked endpoint `Off` robot changes colour | `pw_rule_off` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.PwRuleOff

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program

/-- An `Off` robot that is not blocked and is an endpoint of its line changes colour. -/
theorem pw_rule_off (p : P) (O : Finset (P × Fin 3)) (hb : ¬ blocked p O) (he : endpoint p O)
    (h : (rule p cOff O).1 = cOff) : False := by
  unfold rule at h
  rw [ite_eq_right (by decide : ¬ cOff = cFinal), ite_eq_right (by decide : ¬ cOff = cTransit),
    ite_eq_right hb] at h
  by_cases hn : ¬ (lineL p O).Nonempty ∧ ¬ (southL p O).Nonempty
  · rw [ite_eq_left hn] at h
    exact absurd h (by show ¬ cFinal = cOff; decide)
  · rw [ite_eq_right hn, ite_eq_left he] at h
    exact absurd h (by show ¬ cTransit = cOff; decide)

end MobilityMatters.Survey.MutualVisibility.Shared.PwRuleOff
