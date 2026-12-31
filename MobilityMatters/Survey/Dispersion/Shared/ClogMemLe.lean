module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# `⌈log₂ (ds·(D + 1))⌉ ≤ ⌈log₂ ds⌉ + log₂ (k + D) + 1`, shared by the dispersion engine bridges

One proof of the memory-contents arithmetic used by `AsyncLinearTimeBridge.clog_mem_le` and
`LinearTimeBridge.clog_mem_le` (hub task 5063); both keep their names as thin applications.

| source | Lean name | status |
|---|---|---|
| arithmetic helper (no source) | `clog_mem_le` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.Shared

/-- `⌈log₂ (ds·(D + 1))⌉ ≤ ⌈log₂ ds⌉ + log₂ (k + D) + 1` for `k ≥ 1`. -/
theorem clog_mem_le (ds k D : ℕ) (hk : 1 ≤ k) :
    Nat.clog 2 (1 * (ds * (D + 1))) ≤ Nat.clog 2 ds + Nat.log2 (k + D) + 1 := by
  apply Nat.clog_le_of_le_pow
  have h1 : ds ≤ 2 ^ Nat.clog 2 ds := Nat.le_pow_clog (by norm_num) ds
  have h2 : k + D < 2 ^ (Nat.log2 (k + D) + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  rw [pow_add, pow_add, one_mul]
  have h3 : D + 1 ≤ 2 ^ Nat.log2 (k + D) * 2 ^ 1 := by rw [← pow_add]; omega
  calc ds * (D + 1) ≤ 2 ^ Nat.clog 2 ds * (2 ^ Nat.log2 (k + D) * 2 ^ 1) :=
        Nat.mul_le_mul h1 h3
    _ = 2 ^ Nat.clog 2 ds * 2 ^ Nat.log2 (k + D) * 2 ^ 1 := by ring

end MobilityMatters.Survey.Dispersion.Shared
