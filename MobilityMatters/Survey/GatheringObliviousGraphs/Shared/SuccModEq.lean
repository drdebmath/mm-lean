module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12

@[expose] public section

/-!
# Successor modulo `k` as an `if`

| Source | Lean | Status |
|---|---|---|
| helper (no survey claim) | `succ_mod_eq_ite` | PROVED |

Shared by the round-robin adversary files of the 5-ring (`FiveFourEsmiPairStayIsoMoves`,
`FiveFourEsmiPairTowardIsoStay`, `FiveFourEsmoBwdTIsoStay`, `FiveFourEsmoFwdTIsoStay`), which kept
four identical copies.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC in
/-- For `0 < k`, `(t + 1) % k` is `t % k + 1` unless that reaches `k`, and then `0`. -/
theorem succ_mod_eq_ite {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (t + 1) % k = if t % k + 1 < k then t % k + 1 else 0 := by
  have := Nat.mod_lt t hk
  rw [← Nat.mod_add_mod, mod_eq_ite_of_lt_two_mul (by omega)]
  split_ifs <;> omega

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
