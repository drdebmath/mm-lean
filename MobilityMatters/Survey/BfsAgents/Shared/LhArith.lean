module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs

@[expose] public section

/-!
# bfs-agents: slot-boundary arithmetic (shared helper, dedup of `lh_arith`)

One proof of the arithmetic case split that used to be copied in `LevelBfsHop.lean`
(`lh_arith`) and `LevelBfsSlot.lean` (`lvs_arith`), which keep their names as thin applications
(task #5082). Imports only `LevelBfsDefs`, like `Shared/LhBestPos.lean`. No survey claim.

| statement | Lean name | status |
|---|---|---|
| for a slot length `P > 0`, `t` is the last round of a slot or `t + 1` is in the slot of `t` | `slotBoundary_cases` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

/-- Arithmetic of slot boundaries for a positive slot length `P`: either `t + 1` is a multiple of
`P` (so `t` is the last round of a slot and `P * ((t + 1) / P) = t + 1`), or it is not and `t + 1`
lies in the same slot as `t`. -/
theorem slotBoundary_cases (t P : ℕ) (hP : 0 < P) :
    ((t + 1) % P = 0 ∧ t % P = P - 1 ∧ P * ((t + 1) / P) = t + 1) ∨
      ((t + 1) % P ≠ 0 ∧ t % P ≠ P - 1 ∧ (t + 1) / P = t / P) := by
  have h1 := Nat.div_add_mod t P
  have h2 := Nat.mod_lt t hP
  rcases Nat.lt_or_ge (t % P + 1) P with h | h
  · right
    have e : t + 1 = (t % P + 1) + P * (t / P) := by omega
    have hm : (t + 1) % P = t % P + 1 := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    refine ⟨by omega, by omega, ?_⟩
    rw [e, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt h, Nat.zero_add]
  · left
    have e : t + 1 = P * (t / P + 1) := by rw [Nat.mul_succ]; omega
    refine ⟨by rw [e, Nat.mul_mod_right], by omega, ?_⟩
    rw [e, Nat.mul_div_cancel_left _ hP]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
