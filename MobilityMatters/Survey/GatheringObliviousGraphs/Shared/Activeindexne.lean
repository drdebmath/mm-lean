module

@[expose] public section

/-!
# Consecutive round-robin activation indices differ

Shared helper of the three-robot round-robin adversaries of the hypercube rows
(`HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn`, `...WOut`).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `activeIndexNe_of_val` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activeindexne

/-- An activation index `act : ℕ → Fin 3` whose value at round `t` is `t % 3` takes different
values at rounds `t` and `t + n` for `n = 1` or `n = 2`. -/
theorem activeIndexNe_of_val (act : Nat → Fin 3) (h : ∀ t : Nat, (act t).val = t % 3)
    (t n : Nat) (hn : n = 1 ∨ n = 2) : act (t + n) ≠ act t := by
  intro he
  have hv := congrArg Fin.val he
  rw [h (t + n), h t, Nat.add_mod t n 3] at hv
  have ht : t % 3 < 3 := Nat.mod_lt _ (by decide)
  rcases hn with rfl | rfl <;> omega

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activeindexne
