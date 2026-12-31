module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Ring.Nat

@[expose] public section

/-!
# Round-robin activation counts: one step

Shared arithmetic of the 5-ring tower proofs of [Navarra2025Oblivious] Theorem III.3, p.5
(`FiveTowerAwayStayEndAwayInAdjIn`, `FiveTowerMoveAEndAwayInAdjIn`): in round-robin order of `k`
robots, the number of activations of the robot at index `i` before round `t + 1` is that before
round `t` plus one exactly when `t % k = i`.

| source | Lean | status |
|---|---|---|
| helper of [Navarra2025Oblivious] Thm III.3, p.5 | `rrCount_succ` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

/-- One round of round robin on `k` robots adds one activation to index `i` iff `t % k = i`. -/
theorem rrCount_succ (k t i : ℕ) (hk : 0 < k) (hi : i < k) :
    (t + 1) / k + (if i < (t + 1) % k then 1 else 0) =
      t / k + (if i < t % k then 1 else 0) + (if t % k = i then 1 else 0) := by
  have hm := Nat.mod_lt t hk
  have hd := Nat.div_add_mod t k
  generalize t / k = q at hd ⊢
  generalize t % k = m at hd hm ⊢
  subst hd
  rcases Nat.lt_or_ge (m + 1) k with h | h
  · have e1 : (k * q + m + 1) / k = q := by
      rw [show k * q + m + 1 = (m + 1) + k * q by omega, Nat.add_mul_div_left _ _ hk,
        Nat.div_eq_of_lt h, zero_add]
    have e2 : (k * q + m + 1) % k = m + 1 := by
      rw [show k * q + m + 1 = (m + 1) + k * q by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h]
    rw [e1, e2]
    split_ifs <;> omega
  · have hmk : m + 1 = k := by omega
    have e1 : (k * q + m + 1) / k = q + 1 := by
      rw [show k * q + m + 1 = 0 + k * (q + 1) by rw [Nat.mul_add]; omega,
        Nat.add_mul_div_left _ _ hk, Nat.zero_div, zero_add]
    have e2 : (k * q + m + 1) % k = 0 := by
      rw [show k * q + m + 1 = 0 + k * (q + 1) by rw [Nat.mul_add]; omega,
        Nat.add_mul_mod_self_left, Nat.zero_mod]
    rw [e1, e2]
    split_ifs <;> omega

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
