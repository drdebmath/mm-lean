module

@[expose] public section

/-!
# Shared residue step of a round-robin counter (`tg_step_mod`)

One copy of the proof that used to be repeated in `RingRRUC/FiveTowerToggle.lean`
(`tg_step_mod`) and `Rows/CompleteRr.lean` (`step_mod`).

| source | Lean name | status |
|---|---|---|
| arithmetic of round-robin epochs (helper of [Navarra2025Oblivious] Thm III.3 and [Cicerone2025Gathering] Thm 2) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.nat_step_mod` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- **One step of `t ↦ (t % K, t / K)`**: either the residue grows by one and the quotient stays,
or the residue wraps to `0` and the quotient grows by one. -/
theorem nat_step_mod (K t : Nat) (hK : 0 < K) :
    (t % K + 1 < K ∧ (t + 1) % K = t % K + 1 ∧ (t + 1) / K = t / K) ∨
      (t % K + 1 = K ∧ (t + 1) % K = 0 ∧ (t + 1) / K = t / K + 1) := by
  have ht := Nat.mod_add_div t K
  have ha := Nat.mod_lt t hK
  by_cases h : t % K + 1 < K
  · left
    have e1 : t + 1 = (t % K + 1) + K * (t / K) := by omega
    refine ⟨h, ?_, ?_⟩
    · rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    · rw [e1, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt h, Nat.zero_add]
  · right
    have e1 : t + 1 = 0 + K * (t / K + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [e1, Nat.add_mul_mod_self_left, Nat.zero_mod]
    · rw [e1, Nat.add_mul_div_left _ _ hK, Nat.zero_div, Nat.zero_add]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
