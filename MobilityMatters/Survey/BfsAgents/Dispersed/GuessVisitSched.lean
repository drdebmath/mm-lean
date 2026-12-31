module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# bfs-agents / dispersed: schedule arithmetic of gvProg (GuessVisitSched.lean, gv_sched) (subtask of hub task 3073)

Proves `GvSched` (GuessVisitDefs.lean): under the budget `C (n log n + Δ L log n) + C ≤ B` and `L ≤ 6 log₂ n + 18`, the meeting stage serves `Δ`, the tree stages exceed `2n + 1`, there are `log₂ n + 2` phases and the stages fit.

| source | Lean name | status |
|---|---|---|
| schedule arithmetic | `gv_sched` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- `B / (size B + 1)` is non-decreasing up to a factor `2`. -/
theorem gvSched_size_mono (A B : ℕ) (hAB : A ≤ B) :
    A * (Nat.size B + 1) ≤ 2 * B * (Nat.size A + 1) := by
  rcases Nat.eq_zero_or_pos A with h0 | hApos
  · subst h0; simp
  have hBpos : 0 < B := lt_of_lt_of_le hApos hAB
  have hab : Nat.size A ≤ Nat.size B := Nat.size_le_size hAB
  have hb1 : 1 ≤ Nat.size B := Nat.size_pos.mpr hBpos
  have hA2 : A < 2 ^ Nat.size A := Nat.lt_size_self A
  have hB2 : 2 ^ (Nat.size B - 1) ≤ B := Nat.lt_size.mp (by omega)
  obtain ⟨d, hd⟩ : ∃ d, Nat.size B = Nat.size A + d := ⟨Nat.size B - Nat.size A, by omega⟩
  have hd2 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h1 : Nat.size B + 1 ≤ (Nat.size A + 1) * 2 ^ d := by
    rw [hd]; nlinarith
  have h2 : 2 ^ Nat.size B = 2 ^ Nat.size A * 2 ^ d := by rw [hd, pow_add]
  have h3 : 2 ^ Nat.size B = 2 * 2 ^ (Nat.size B - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc A * (Nat.size B + 1) ≤ 2 ^ Nat.size A * ((Nat.size A + 1) * 2 ^ d) :=
        Nat.mul_le_mul hA2.le h1
    _ = (Nat.size A + 1) * 2 ^ Nat.size B := by rw [h2]; ring
    _ = (Nat.size A + 1) * 2 * 2 ^ (Nat.size B - 1) := by rw [h3]; ring
    _ ≤ (Nat.size A + 1) * 2 * B := Nat.mul_le_mul_left _ hB2
    _ = 2 * B * (Nat.size A + 1) := by ring

/-- The arithmetic core: with `lg = log₂ n`, `M = n lg + Δ L lg + 1` and
`Y = n + LΔ + L + 1`, the budget `2^16 M` is at least `64 Y (3 lg + 25)`, and its size is at
most `3 lg + 24`. -/
theorem gvSched_core (n Δ L lg : ℕ) (hn : 1 ≤ n) (hΔ : Δ ≤ n) (hL : L ≤ 6 * lg + 18)
    (hpow : 2 ^ lg ≤ n) (hlt : n < 2 ^ (lg + 1)) :
    64 * (n + L * Δ + L + 1) * (3 * lg + 25) ≤ 2 ^ 16 * (n * lg + Δ * L * lg + 1) ∧
    Nat.size (2 ^ 16 * (n * lg + Δ * L * lg + 1)) ≤ 3 * lg + 24 := by
  have hlgn : lg < n := lt_of_lt_of_le Nat.lt_two_pow_self hpow
  constructor
  · rcases Nat.eq_zero_or_pos lg with h0 | hlg1
    · subst h0
      have hn1 : n = 1 := by simp at hlt; omega
      subst hn1
      have hD : Δ ≤ 1 := hΔ
      have hLD : L * Δ ≤ 18 * 1 := Nat.mul_le_mul (by omega) hD
      nlinarith
    · have hL24 : L ≤ 24 * n := by omega
      have f1 : n ≤ n * lg := Nat.le_mul_of_pos_right n hlg1
      have f2 : L * Δ ≤ L * Δ * lg := Nat.le_mul_of_pos_right _ hlg1
      have f3 : L ≤ L * lg := Nat.le_mul_of_pos_right L hlg1
      have f4 : L * lg ≤ 24 * n * lg := Nat.mul_le_mul_right lg hL24
      have f6 : lg ≤ n * lg := Nat.le_mul_of_pos_left lg (by omega)
      nlinarith
  · rw [Nat.size_le]
    have hL24 : L ≤ 24 * n := by omega
    have e1 : Δ * L * lg ≤ n * (24 * n) * n := Nat.mul_le_mul (Nat.mul_le_mul hΔ hL24) hlgn.le
    have e2 : n * lg ≤ n * n := Nat.mul_le_mul_left n hlgn.le
    have e3 : n * n * 1 ≤ n * n * n := Nat.mul_le_mul_left _ hn
    have e4 : 1 ≤ n * n * n := by nlinarith
    have hn3 : n * n * n < 2 ^ (lg + 1) * 2 ^ (lg + 1) * 2 ^ (lg + 1) :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hlt hlt) hlt
    have hp : 2 ^ (lg + 1) * 2 ^ (lg + 1) * 2 ^ (lg + 1) * 2 ^ 21 = 2 ^ (3 * lg + 24) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    rw [← hp]
    nlinarith

/-- The schedule of `gvProg` fits the budget. -/
theorem gv_sched : GvSched := by
  refine ⟨2 ^ 16, ?_⟩
  intro n Δ L B hn hΔ hL0 hL hB
  obtain ⟨lg, hlg⟩ : ∃ lg, Nat.log2 n = lg := ⟨_, rfl⟩
  rw [hlg] at hL hB ⊢
  have hlog : lg = Nat.log 2 n := by rw [← hlg, Nat.log2_eq_log_two]
  have hpow : 2 ^ lg ≤ n := by rw [hlog]; exact Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (lg + 1) := by rw [hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  obtain ⟨hcore, hsz⟩ := gvSched_core n Δ L lg hn hΔ hL hpow hlt
  have hA : 2 ^ 16 * (n * lg + Δ * L * lg + 1) ≤ B := by linarith
  have hmono := gvSched_size_mono _ B hA
  -- `32 Y (size B + 1) ≤ B`
  have hYa : 64 * (n + L * Δ + L + 1) * (Nat.size (2 ^ 16 * (n * lg + Δ * L * lg + 1)) + 1)
      ≤ 2 ^ 16 * (n * lg + Δ * L * lg + 1) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) hcore
  have hY : (Nat.size (2 ^ 16 * (n * lg + Δ * L * lg + 1)) + 1) *
        (64 * (n + L * Δ + L + 1) * (Nat.size B + 1)) ≤
      (Nat.size (2 ^ 16 * (n * lg + Δ * L * lg + 1)) + 1) * (2 * B) := by
    have := Nat.mul_le_mul_right (Nat.size B + 1) hYa
    nlinarith
  have hY2 := Nat.le_of_mul_le_mul_left hY (Nat.succ_pos _)
  have hφ : 16 * (n + L * Δ + L + 1) ≤ gvPhi B := by
    unfold gvPhi
    rw [Nat.le_div_iff_mul_le (by positivity)]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gvK
    rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  · unfold gvT
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  · unfold gvP
    have h1 : lg + 1 < Nat.size B := by
      rw [Nat.lt_size]
      have : 32 * (n + L * Δ + L + 1) ≤ 32 * (n + L * Δ + L + 1) * (Nat.size B + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      rw [pow_succ]
      nlinarith
    omega
  · unfold gvFit gvE5 gvE4 gvE3 gvE2
    have t8 : gvT B * 8 ≤ gvPhi B := Nat.div_mul_le_self _ _
    have k8 : gvK L B * (8 * L) ≤ gvPhi B := Nat.div_mul_le_self _ _
    nlinarith

end MobilityMatters.Survey.BfsAgents.DispersedAbs
