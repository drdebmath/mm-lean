module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# A move of a far singleton keeps it away from a tower

Documented shared entry point for the repeated private helper `farMove` of the
`HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn` and `...WOut` branches
(task #5042). If a node `p` is neither `q`, nor one flip, nor two flips from `q`, then a node `s`
that is `p` or one flip from `p` is neither `q` nor one flip from `q`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Farmove.farMove` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Farmove

open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- A move of at most one flip from a node at distance at least three from `q` stays at distance
at least two from `q`. -/
theorem farMove {d : ℕ} {p q s : Fin d → Bool} (hp : p ≠ q)
    (hn : ¬ ∃ i, p = flipR q i) (ht : ¬ ∃ i j, i ≠ j ∧ p = flipR (flipR q i) j)
    (hm : s = p ∨ ∃ i, s = flipR p i) : s ≠ q ∧ ¬ ∃ i, s = flipR q i := by
  have flipBack : ∀ {p q : Fin d → Bool} (i : Fin d), flipR p i = q → p = flipR q i := by
    intro p q i h
    rw [← h, flipR_flipR]
  rcases hm with h | ⟨i, hi⟩
  · rw [h]
    exact ⟨hp, hn⟩
  · constructor
    · intro he
      exact hn ⟨i, flipBack i (hi.symm.trans he)⟩
    · rintro ⟨j, hj⟩
      have h := flipBack i (hi.symm.trans hj)
      by_cases hji : j = i
      · exact hp (by simpa only [hji, flipR_flipR] using h)
      · exact ht ⟨j, i, hji, h⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Farmove
