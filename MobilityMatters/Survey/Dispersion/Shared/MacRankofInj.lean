module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Injectivity of ranks by label (shared helper, hub task 5065)

The rank of an agent is the number of agents with a smaller label. For injective labels the rank is
injective. Shared by `UniformRotorGlobalMacro` (`GRun.mac_rankOf_inj`) and
`UniformRotorGlobalPrephase` (`GRun.rankOf_inj`).

| Statement | Lean name | Status |
|---|---|---|
| ranks of agents with injective labels are injective | `rank_inj_of_lab` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.Shared

/-- If `lab` is injective and two agents have the same number of agents with a smaller label, they are equal: a strictly smaller label gives a strictly smaller rank. -/
theorem rank_inj_of_lab {k : ℕ} (lab : Fin k → ℕ) (hlab : Function.Injective lab) {a b : Fin k}
    (h : (Finset.univ.filter fun x => lab x < lab a).card =
      (Finset.univ.filter fun x => lab x < lab b).card) : a = b := by
  have key : ∀ x y, lab x < lab y →
      (Finset.univ.filter fun z => lab z < lab x).card <
        (Finset.univ.filter fun z => lab z < lab y).card := by
    intro x y hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, by simpa using hxy, by simp⟩
    · intro z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hz
      exact lt_trans hz hxy
  rcases lt_trichotomy (lab a) (lab b) with hab | hab | hab
  · exact absurd h (ne_of_lt (key _ _ hab))
  · exact hlab hab
  · exact absurd h (ne_of_gt (key _ _ hab))

end MobilityMatters.Survey.Dispersion.Shared
