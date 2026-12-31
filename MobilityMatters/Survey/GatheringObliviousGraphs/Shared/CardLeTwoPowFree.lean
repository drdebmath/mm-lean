module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHCube

@[expose] public section

/-!
# Shared helper: a set of hypercube nodes has at most `2 ^ b` nodes

Source: [Cicerone2025Gathering] §5.2–5.3 (counting in the bounding sub-cube `Q_b`, used by the
phase `b ≥ 4` of algorithm `A_H`).  One proof, shared by `HypercubeAHPhaseB.card_le_two_pow_free`
and `HypercubeAHStepInv.si_card_le_two_pow_free`, which were identical copies.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) `S.card ≤ 2 ^ (free S).card` | `Shared.card_le_two_pow_free` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH.Shared

/-- A set of nodes has at most `2 ^ b` nodes (it lies in its bounding sub-cube `Q_b`): the
restriction to the free coordinates is injective on `S`. -/
theorem card_le_two_pow_free {d : ℕ} (S : Finset (W d)) : S.card ≤ 2 ^ (free S).card := by
  classical
  let f : W d → ({x // x ∈ free S} → Bool) := fun u i => u i.1
  have hinj : Set.InjOn f S := by
    intro u hu v hv huv
    funext i
    by_cases hi : i ∈ free S
    · exact congrFun huv ⟨i, hi⟩
    · by_contra hne
      exact hi (by
        simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u, hu, v, hv, hne⟩)
  have := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] using this

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH.Shared
