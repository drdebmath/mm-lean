module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.Shared.Helpers13

@[expose] public section

/-!
# The settling round of `signalStep`

One copy of the settling branch of a signalling round of the radius-2 algorithm `r2Algo`,
shared by the observation, excursion and settling files of the variant `two_radius_2`
(`TwoRadius2BothCommon`, `TwoRadius2CycleACommon`, `TwoRadius2DepartCycleA`,
`TwoRadius2DepartCycleB`). Each keeps its old `sig_settle` as a thin application.

| Source | Lean name | Status |
|---|---|---|
| `r2Algo` (`TwoRadius2Algo`): a signalling round with a safe port that settles | `SigSettle.sig_settle` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.SigSettle

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- One round of `signalStep` in which the agent settles. If the memory has a safe port `p` (`m.sx = some p`), `off` is the observed off-base flag (the other agent is not on the walk `wvx` when away, or `wv` otherwise), and `(fSelf || away) && (fOther || off)` holds, then the next memory is in mode 4 with counter 1 and `away = false`. The move is `.move (v.entry.getD 0)` if the agent was away, and `.stay` otherwise. -/
theorem sig_settle (N : ℕ) (m : Mem) (v : View) (p : ℕ) (hsx : m.sx = some p) (off : Bool)
    (hoff : (if m.away then !(occAt v m.wvx) else !(occAt v m.wv)) = off)
    (hs : ((m.fSelf || m.away) && (m.fOther || off)) = true) :
    (signalStep N m v).1.mode = 4 ∧ (signalStep N m v).1.cnt = 1 ∧
      (signalStep N m v).1.away = false ∧
      (signalStep N m v).2 = if m.away then .move (v.entry.getD 0) else .stay := by
  subst hoff
  unfold signalStep
  cases ha : m.away
  · simp only [ha] at hs ⊢
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, hsx,
      Option.isSome_some, Bool.or_false] at hs ⊢
    rw [ite_eq_left (by simpa using hs)]
    simp [settleStep]
  · simp only [ha] at hs ⊢
    simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false, hsx,
      Option.isSome_some, Bool.or_true, Bool.true_and] at hs ⊢
    rw [ite_eq_left (by simpa using hs)]
    simp [settleStep]

end MobilityMatters.Survey.CollisionFreeExploration.SigSettle
