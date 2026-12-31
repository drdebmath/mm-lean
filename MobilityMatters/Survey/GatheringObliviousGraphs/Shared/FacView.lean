module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared view lemma for the 5-ring tower runs

Without multiplicity detection, the view of a robot at `x + d` in the frame `o`, on a
configuration whose occupied nodes are exactly `x + A`, is the indicator of
`d + sign o * z ∈ A`.  This is the one proof formerly copied as `fac_view`, `fat_view`,
`ftw_view` in the `RingRRUC` five-tower case files (hub task #4894).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3 (helper) | `Shared.view_none_zmod5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The view without multiplicity detection on the 5-ring, for a configuration occupying exactly
the nodes `x + A`. -/
theorem view_none_zmod5 {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) (A : Finset (ZMod 5))
    (hall : ∀ j, ∃ e ∈ A, c j = x + e) (hex : ∀ e ∈ A, ∃ j, c j = x + e) (d : ZMod 5)
    (o : Bool) : view .none c (x + d) o = fun z => if d + sign o * z ∈ A then 1 else 0 := by
  funext z
  show min (count c (x + d + sign o * z)) 1 = _
  split_ifs with h
  · obtain ⟨j, hj⟩ := hex _ h
    have : 0 < count c (x + d + sign o * z) :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj]; ring⟩⟩
    omega
  · have : count c (x + d + sign o * z) = 0 := by
      unfold count
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      obtain ⟨e, he, hje⟩ := hall j
      rw [hje] at hj
      have : e = d + sign o * z := by linear_combination hj
      exact h (this ▸ he)
    simp [this]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
