module

public import MobilityMatters.Plane.LCM

@[expose] public section

/-!
# Shared helper: what a robot sees with unlimited visibility and no multiplicity detection

Hub task 7771.  `observe_visible` is the proof common to the two former copies
`CompassAPF.observe_visible` (`CompassAllTeams.lean`, private) and
`OneAxisAPF.observe_visible` (`OneAxisAPF/Bridge.lean`); the latter keeps its old name as a
thin application, the former calls this lemma directly.

| source | Lean name | status |
|---|---|---|
| unlimited visibility, no multiplicity detection | `observe_visible` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.Shared

open Classical MobilityMatters.Plane

/-- With unlimited visibility and no multiplicity detection, a robot sees the set of all
positions, read in its frame. -/
theorem observe_visible {k : ℕ} (Fr : Frame) (c : Config k) (i : Fin k) :
    Common.Multiplicity.observe .none (visiblePositions .unlimited Fr c i) =
      (Finset.univ.image c).image Fr.toLocal := by
  ext q
  simp only [Common.Multiplicity.observe, Multiset.mem_toFinset, visiblePositions,
    Multiset.mem_cons,
    Multiset.mem_map, Finset.mem_val, visibleRobots, Finset.mem_filter, Finset.mem_univ,
    Visibility.Sees, SeesUnlimited, and_true, true_and, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, -, h⟩)
    · exact ⟨c i, ⟨i, rfl⟩, h.symm⟩
    · exact ⟨c j, ⟨j, rfl⟩, h⟩
  · rintro ⟨x, ⟨j, rfl⟩, h⟩
    by_cases hj : j = i
    · subst j; exact Or.inl h.symm
    · exact Or.inr ⟨j, hj, h⟩

end MobilityMatters.Survey.PatternFormation.Shared
