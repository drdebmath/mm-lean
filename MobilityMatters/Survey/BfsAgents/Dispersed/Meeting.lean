module

public import Mathlib.Data.Nat.Bitwise
public import MobilityMatters.Survey.BfsAgents.Shared.LhTestbitNe
public import MobilityMatters.Survey.BfsAgents.Dispersed.Phases

@[expose] public section

/-!
# bfs-agents / dispersed: Meeting with Neighbor ([Chand2025Trees] Alg. 1, Obs. 4.1)

The combinatorial core of the meeting routine for a common length `L` (piece (a) of hub task 2989).

| source | Lean name | status |
|---|---|---|
| two labels below `2^L` differ in a bit below `L` | `exists_testBit_ne_lt` | PROVED |
| Alg. 1 / Obs. 4.1: a slot where one agent moves and the other stays | `meetMove_sep` | PROVED |
| every label `< 2^L` moves in some slot | `meetMove_some` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Two distinct labels below `2^L` differ in some bit `i < L`. -/
theorem exists_testBit_ne_lt {L a b : ℕ} (hab : a ≠ b) (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    ∃ i < L, a.testBit i ≠ b.testBit i :=
  nat_testBit_ne_lt hab ha hb

/-- [Chand2025Trees] Alg. 1: two distinct labels below `2^L` have a slot `s < 2L` where the first
agent moves and the second stays, so the first meets the second at its node. -/
theorem meetMove_sep {L a b : ℕ} (hab : a ≠ b) (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    ∃ s < 2 * L, meetMove L a s = true ∧ meetMove L b s = false := by
  obtain ⟨i, hi, hne⟩ := exists_testBit_ne_lt hab ha hb
  cases hA : a.testBit i with
  | true =>
    have hB : b.testBit i = false := by
      rw [hA] at hne; cases h : b.testBit i <;> simp_all
    exact ⟨i, by omega, by simp [meetMove, hi, hA], by simp [meetMove, hi, hB]⟩
  | false =>
    have hB : b.testBit i = true := by
      rw [hA] at hne; cases h : b.testBit i <;> simp_all
    refine ⟨L + i, by omega, ?_, ?_⟩
    · simp [meetMove, hA, show ¬ L + i < L by omega]
    · simp [meetMove, hB, show ¬ L + i < L by omega]

/-- Every label below `2^L` (`L > 0`) moves in some slot `s < 2L`, so it meets any neighbour that
stays home (used when a neighbour's label does not fit the current guess of `L`). -/
theorem meetMove_some {L a : ℕ} (hL : 0 < L) (ha : a < 2 ^ L) :
    ∃ s < 2 * L, meetMove L a s = true := by
  have _ := ha
  cases h0 : a.testBit 0 with
  | true => exact ⟨0, by omega, by simp [meetMove, hL, h0]⟩
  | false => exact ⟨L, by omega, by simp [meetMove, h0]⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
