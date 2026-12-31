module

@[expose] public section

/-!
# Period three of a round-robin activation index

Shared helper of the three-robot round-robin adversaries of the hypercube rows
(`HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn`, `...WOut`).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `activeIndexPeriod_of_val` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activeindexperiod

/-- An activation index `act : ℕ → Fin 3` whose value at round `t` is `t % 3` has period three. -/
theorem activeIndexPeriod_of_val (act : Nat → Fin 3) (h : ∀ t : Nat, (act t).val = t % 3) (t : Nat) :
    act (t + 3) = act t := by
  apply Fin.ext
  rw [h (t + 3), h t]
  exact Nat.add_mod_right t 3

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activeindexperiod
