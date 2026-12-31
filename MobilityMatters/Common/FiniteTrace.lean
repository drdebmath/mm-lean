module

public import MobilityMatters.Basic

@[expose] public section

/-!
# Coverage before stopping

A single robot can visit at most `T + 1` nodes in the configurations numbered
`0, …, T`. If its position is constant after `T`, every node it ever visits occurs
in that prefix. These facts depend only on a sequence of positions, so they live
in the common layer rather than in a particular exploration model.

The lemmas impose no assumptions on the robot's memory, graph, or scheduler.
They are counting facts, not exploration lower bounds by themselves.
-/

namespace MobilityMatters.Common.FiniteTrace

/-- A prefix with `T + 1` positions cannot cover more than `T + 1` nodes. -/
theorem card_le_of_covers_prefix {V : Type*} [Fintype V]
    (pos : ℕ → V) (T : ℕ) (hcover : ∀ v, ∃ t ≤ T, pos t = v) :
    Fintype.card V ≤ T + 1 := by
  have hsurj : Function.Surjective (fun t : Fin (T + 1) => pos t.val) := by
    intro v
    obtain ⟨t, ht, hv⟩ := hcover v
    exact ⟨⟨t, by omega⟩, hv⟩
  simpa using Fintype.card_le_of_surjective _ hsurj

/-- Every position of a run that stops moving at `T` occurs by time `T`. -/
theorem covers_prefix_of_stable_of_surjective {V : Type*}
    (pos : ℕ → V) (T : ℕ)
    (hstable : ∀ t, T ≤ t → pos t = pos T)
    (hcover : Function.Surjective pos) :
    ∀ v, ∃ t ≤ T, pos t = v := by
  intro v
  obtain ⟨t, ht⟩ := hcover v
  by_cases hle : t ≤ T
  · exact ⟨t, hle, ht⟩
  · exact ⟨T, le_rfl, (hstable t (by omega)).symm.trans ht⟩

/-- A run that visits every node and stops moving at `T` visits at most `T + 1` nodes. -/
theorem card_le_of_stable_of_surjective {V : Type*} [Fintype V]
    (pos : ℕ → V) (T : ℕ)
    (hstable : ∀ t, T ≤ t → pos t = pos T)
    (hcover : Function.Surjective pos) :
    Fintype.card V ≤ T + 1 :=
  card_le_of_covers_prefix pos T
    (covers_prefix_of_stable_of_surjective pos T hstable hcover)

end MobilityMatters.Common.FiniteTrace
