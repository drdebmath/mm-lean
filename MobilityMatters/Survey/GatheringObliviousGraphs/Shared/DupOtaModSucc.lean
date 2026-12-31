module

public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Shared successor-modulo lemma of the five-ring tower cases

| source | Lean name | status |
| --- | --- | --- |
| helper of [Navarra2025Oblivious] Theorem III.3 (cases `OneSMoveInOneTAway`, `OneSMoveInOneTToward`) | `dupOtaModSucc` | PROVED |

`FiveTowerMoveSOneSMoveInOneTAway.ota_mod_succ` and `FiveTowerMoveSOneSMoveInOneTToward.ott_mod_succ`
are thin applications of it.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- The successor of the residue `t % k`: either `(t + 1) % k = t % k + 1`, or `t % k + 1 = k` and `(t + 1) % k = 0` (the residue wraps around). -/
theorem dupOtaModSucc {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (t + 1) % k = t % k + 1 ∨ ((t + 1) % k = 0 ∧ t % k + 1 = k) := by
  have h := Nat.mod_lt t hk
  have e : (t + 1) % k = (t % k + 1) % k := by
    conv_lhs => rw [← Nat.mod_add_div t k]
    rw [show t % k + k * (t / k) + 1 = (t % k + 1) + k * (t / k) by ring,
      Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (t % k + 1) k with h1 | h1
  · left
    rw [e, Nat.mod_eq_of_lt h1]
  · right
    have h2 : t % k + 1 = k := by omega
    refine ⟨?_, h2⟩
    rw [e, h2, Nat.mod_self]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
