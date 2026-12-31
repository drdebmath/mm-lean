module

public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# bfs-agents: two distinct labels differ in a low bit (shared helper, dedup of `lh_testBit_ne`)

One proof of the fact that used to be copied in `Meeting.lean` (`exists_testBit_ne_lt`) and
`LevelBfsHop.lean` (`lh_testBit_ne`), which keep their names as thin applications (task #5118).
Imports only Mathlib. No survey claim.

| statement | Lean name | status |
|---|---|---|
| distinct numbers below `2^L` differ in a bit below `L` | `nat_testBit_ne_lt` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

/-- Two distinct labels below `2^L` differ in some bit `i < L`. -/
theorem nat_testBit_ne_lt {L a b : ℕ} (hab : a ≠ b) (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    ∃ i < L, a.testBit i ≠ b.testBit i := by
  by_contra h
  push Not at h
  apply hab
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < L
  · exact h i hi
  · have hp : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (not_lt.mp hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hp),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb hp)]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
