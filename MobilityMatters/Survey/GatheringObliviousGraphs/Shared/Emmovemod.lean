module

@[expose] public section

/-!
# Shared round-robin index step (`emMoveMod`, `ginMod`, `midMoveMod`)

Shared by `FiveTowerMoveTTowardManyAdjOutEndInMidMove` (`emMoveMod`),
`FiveTowerMoveTTowardManyAdjOutEndInMidMoveGapIn` (`ginMod`) and
`FiveTowerMoveTTowardManyAdjOutMidMove` (`midMoveMod`): the three statements were identical.

| source | Lean name | status |
|---|---|---|
| helper of [Navarra2025Oblivious] Thm III.3, 5-ring round-robin adversaries | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Emmovemod.succ_mod_cases` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Emmovemod

/-- In round-robin order over `k` robots, the activation index `t % k` either wraps to `0`
(when `t % k + 1 = k`) or increases by one. -/
theorem succ_mod_cases {k : Nat} (hk : 0 < k) (t : Nat) :
    ((t + 1) % k = 0 ∧ t % k + 1 = k) ∨
      ((t + 1) % k = t % k + 1 ∧ t % k + 1 < k) := by
  have hmod : (t + 1) % k = (t % k + 1) % k := by
    rw [Nat.add_mod t 1 k, Nat.add_mod (t % k) 1 k, Nat.mod_mod]
  have ht := Nat.mod_lt t hk
  by_cases he : t % k + 1 = k
  · exact Or.inl ⟨by rw [hmod, he, Nat.mod_self], he⟩
  · have hlt : t % k + 1 < k := by omega
    exact Or.inr ⟨hmod.trans (Nat.mod_eq_of_lt hlt), hlt⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Emmovemod
