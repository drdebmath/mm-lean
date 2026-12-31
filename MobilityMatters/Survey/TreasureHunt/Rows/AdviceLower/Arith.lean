module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The numeric step of [Miller2015Tradeoffs] Thm 4.2 (p.15) (hub task #2978 piece)

From `k^D ≤ 2^(b+1) C(M + D, D)` with `M = (C - D)/2` and `12 e ≤ D k`:
`C(M + D, D) ≤ C^D / D!`, `D^D ≤ 4^D D!`, so `(3 · 2^l)^D ≤ 2^(b+1)` with `l = log₂(e / C)`,
and `D log₂(e / C) ≤ b + 1`.
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceLower

/-- `D! · C(n, D) ≤ n^D` (the descending factorial bound). -/
theorem factorial_mul_choose_le_pow (n D : ℕ) : D.factorial * Nat.choose n D ≤ n ^ D := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n D

/-- `D^D ≤ 4^D · D!` (no Stirling: `(D+1)^D ≤ (2D)^{\underline D} = D! C(2D, D) ≤ D! 4^D`). -/
theorem pow_self_le_four_pow_mul_factorial (D : ℕ) : D ^ D ≤ 4 ^ D * D.factorial := by
  have h1 : D ^ D ≤ (2 * D + 1 - D) ^ D :=
    Nat.pow_le_pow_left (by omega) D
  have h2 := Nat.pow_sub_le_descFactorial (2 * D) D
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
  have h3 : Nat.choose (2 * D) D ≤ 4 ^ D := by
    have := Nat.choose_le_two_pow (2 * D) D
    rwa [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] at this
  calc D ^ D ≤ D.factorial * Nat.choose (2 * D) D := h1.trans h2
    _ ≤ D.factorial * 4 ^ D := Nat.mul_le_mul_left _ h3
    _ = 4 ^ D * D.factorial := Nat.mul_comm _ _

/-- The numeric step: advice of `b` bits with the count above gives `D log₂(e/C) ≤ 13 b + 13`. -/
theorem arith (D C e k b : ℕ) (hD : 1 ≤ D) (hDC : D ≤ C) (hCe : C ≤ e) (hk : 12 * e ≤ D * k)
    (hcount : k ^ D ≤ 2 ^ (b + 1) * Nat.choose ((C - D) / 2 + D) D) :
    D * Nat.log 2 (e / C) ≤ 13 * b + 13 := by
  set l := Nat.log 2 (e / C) with hl
  set F := D.factorial with hF
  have hC : 0 < C := by omega
  have hFpos : 0 < F := Nat.factorial_pos D
  -- `F · C(M + D, D) ≤ C^D`
  have hP : F * Nat.choose ((C - D) / 2 + D) D ≤ C ^ D :=
    (factorial_mul_choose_le_pow _ D).trans (Nat.pow_le_pow_left (by omega) D)
  -- `k^D F ≤ 2^(b+1) C^D`
  have hkF : k ^ D * F ≤ 2 ^ (b + 1) * C ^ D := by
    calc k ^ D * F ≤ 2 ^ (b + 1) * Nat.choose ((C - D) / 2 + D) D * F :=
          Nat.mul_le_mul_right _ hcount
      _ = 2 ^ (b + 1) * (F * Nat.choose ((C - D) / 2 + D) D) := by ring
      _ ≤ 2 ^ (b + 1) * C ^ D := Nat.mul_le_mul_left _ hP
  -- `(D k)^D ≤ 2^(b+1) (4 C)^D`
  have hDk : (D * k) ^ D ≤ 2 ^ (b + 1) * (4 * C) ^ D := by
    have h4 := pow_self_le_four_pow_mul_factorial D
    have : (D * k) ^ D * F ≤ (2 ^ (b + 1) * (4 * C) ^ D) * F := by
      calc (D * k) ^ D * F = D ^ D * (k ^ D * F) := by ring
        _ ≤ D ^ D * (2 ^ (b + 1) * C ^ D) := Nat.mul_le_mul_left _ hkF
        _ ≤ (4 ^ D * F) * (2 ^ (b + 1) * C ^ D) := Nat.mul_le_mul_right _ h4
        _ = (2 ^ (b + 1) * (4 * C) ^ D) * F := by ring
    exact Nat.le_of_mul_le_mul_right this hFpos
  -- `2^l C ≤ e`
  have hlC : 2 ^ l * C ≤ e := by
    rcases Nat.eq_zero_or_pos (e / C) with h0 | hpos
    · have : l = 0 := by rw [hl, h0]; simp
      rw [this]; simpa using hCe
    · have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hpos)
      rw [← hl] at this
      exact (Nat.le_div_iff_mul_le hC).mp this
  -- `(12 · 2^l C)^D ≤ 2^(b+1) (4 C)^D`
  have hmain : (2 ^ l) ^ D * (4 * C) ^ D ≤ 2 ^ (b + 1) * (4 * C) ^ D := by
    have hle : 3 * 4 * (2 ^ l * C) ≤ D * k := by
      have := (Nat.mul_le_mul_left 12 hlC).trans hk
      omega
    calc (2 ^ l) ^ D * (4 * C) ^ D ≤ 3 ^ D * ((2 ^ l) ^ D * (4 * C) ^ D) :=
          Nat.le_mul_of_pos_left _ (by positivity)
      _ = (3 * 4 * (2 ^ l * C)) ^ D := by simp only [mul_pow]; ring
      _ ≤ (D * k) ^ D := Nat.pow_le_pow_left hle D
      _ ≤ 2 ^ (b + 1) * (4 * C) ^ D := hDk
  have h2 : 2 ^ (l * D) ≤ 2 ^ (b + 1) := by
    rw [pow_mul]
    exact Nat.le_of_mul_le_mul_right hmain (by positivity)
  have h3 : l * D ≤ b + 1 := (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  rw [Nat.mul_comm]
  omega

end MobilityMatters.Survey.TreasureHunt.AdviceLower
