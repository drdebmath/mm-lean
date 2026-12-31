module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LeaderDefs

@[expose] public section

/-!
# bfs-agents / dispersed: the arithmetic of the block schedule (subtask of hub task 3006)

Proves `BlockBound` (LeaderDefs.lean). With `l = log₂ n`, block `3l + 8` already has
`n ≤ 2^k` and `n l + Δ (2k+2) l + 1 ≤ 2^k` (from `l < 2^l`, `n < 2^(l+1)`, `Δ ≤ n`), so the least
such block `k` (`Nat.find`) satisfies `k ≤ 3l + 8`; its budget `2(C 2^k + 1)` covers
`C (n l + Δ (2k+2) l) + C`. By minimality, `2^(k-1) ≤ 18 n l + 6 Δ l² + 1`, and
`blockStart C (k+1) + 2C = 2C 2^(k+1) + 2(k+1)` gives the end bound with `C' = 200 C + 24`.

| source | Lean name | status |
|---|---|---|
| closed form of block starts | `blockStart_add` | PROVED |
| a sufficient block below `3 log n + 8` | `block_exists` | PROVED |
| schedule arithmetic | `block_bound` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Closed form of the block starts: `blockStart C k + 2C = 2C·2^k + 2k`. -/
theorem blockStart_add (C k : ℕ) : blockStart C k + 2 * C = 2 * C * 2 ^ k + 2 * k := by
  induction k with
  | zero => simp [blockStart]
  | succ k ih =>
    simp only [blockStart, blockLen, pow_succ]
    nlinarith [ih]

/-- A sufficient block exists below `3 log n + 8`. -/
theorem block_exists (n Δ : ℕ) (hn : 1 ≤ n) (hΔ : Δ ≤ n) :
    n ≤ 2 ^ (3 * Nat.log2 n + 8) ∧
      n * Nat.log2 n + Δ * (2 * (3 * Nat.log2 n + 8) + 2) * Nat.log2 n + 1 ≤
        2 ^ (3 * Nat.log2 n + 8) := by
  set l := Nat.log2 n with hl
  have hn2 : n < 2 * 2 ^ l := by
    have := @Nat.lt_log2_self n; rw [pow_succ] at this; rw [hl]; omega
  have hla : l < 2 ^ l := Nat.lt_two_pow_self
  have ha : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hK : 2 ^ (3 * l + 8) = 256 * (2 ^ l * 2 ^ l * 2 ^ l) := by
    rw [show 3 * l + 8 = l + l + l + 8 by ring]; simp only [pow_add]; ring
  rw [hK]
  set a := 2 ^ l
  have h1 : n * l ≤ (2 * a) * a := Nat.mul_le_mul (by omega) hla.le
  have h2 : Δ * (2 * (3 * l + 8) + 2) * l ≤ (2 * a) * (6 * a + 18) * a :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hla.le
  have ha2 : a * a ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · nlinarith
  · nlinarith

/-- The block schedule of the leader election reaches a sufficient block within
`C' (n log n + Δ log² n) + C'` rounds. -/
theorem block_bound : BlockBound := by
  intro C
  refine ⟨200 * C + 24, fun n Δ hn hΔ => ?_⟩
  classical
  set l := Nat.log2 n with hl
  let P : ℕ → Prop := fun k => n ≤ 2 ^ k ∧ n * l + Δ * (2 * k + 2) * l + 1 ≤ 2 ^ k
  have hP : ∃ k, P k := ⟨_, block_exists n Δ hn hΔ⟩
  have hmin : Nat.find hP ≤ 3 * l + 8 := Nat.find_min' hP (block_exists n Δ hn hΔ)
  obtain ⟨hk1, hk2⟩ := Nat.find_spec hP
  set k := Nat.find hP with hkdef
  clear_value k
  refine ⟨k, hk1, ?_, ?_, hmin⟩
  · unfold guessLen blockLen
    have := Nat.mul_le_mul_left C hk2
    nlinarith
  · have hbs := blockStart_add C (k + 1)
    have hX : l ≤ n * l := Nat.le_mul_of_pos_left l hn
    have hnX : n ≤ n * l + 1 := by
      rcases Nat.eq_zero_or_pos l with h0 | hpos
      · have := @Nat.lt_log2_self n
        rw [← hl, h0] at this; simp at this; omega
      · nlinarith
    have hΔl : Δ * l ≤ n * l := Nat.mul_le_mul_right l hΔ
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      have : 0 ≤ (200 * C + 24) * (n * l + Δ * l ^ 2) := Nat.zero_le _
      simp at hbs
      nlinarith
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hnot : ¬ P j := Nat.find_min hP (by rw [← hkdef]; omega)
      have h2j : 2 ^ j ≤ n + n * l + Δ * (2 * j + 2) * l := by
        simp only [P, not_and_or, not_le] at hnot
        rcases hnot with h | h <;> omega
      have hj : 2 * j + 2 ≤ 6 * l + 16 := by omega
      have h3 : Δ * (2 * j + 2) * l ≤ Δ * (6 * l + 16) * l :=
        Nat.mul_le_mul_right l (Nat.mul_le_mul_left Δ hj)
      have h3' : Δ * (6 * l + 16) * l = 6 * (Δ * l ^ 2) + 16 * (Δ * l) := by ring
      have h4 : 2 ^ j ≤ 18 * (n * l) + 6 * (Δ * l ^ 2) + 1 := by omega
      have h5 := Nat.mul_le_mul_left (8 * C) h4
      have h6 : blockStart C (j + 1 + 1) + 2 * C = 8 * C * 2 ^ j + 2 * (j + 1 + 1) := by
        rw [hbs]; ring
      nlinarith [Nat.zero_le (C * (n * l)), Nat.zero_le (C * (Δ * l ^ 2))]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
