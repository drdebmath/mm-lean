module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds

@[expose] public section

/-!
# Speeds `equal`

Every robot moves at most at unit speed (`Search.EqualSpeeds`); the speeds of the instance are
not read.

The survey's assumption: `site/assumptions/a/search-in-geometric-domains--speeds--equal.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Equal speeds**. -/
def meaning : Meaning where
  ok := fun alg w => EqualSpeeds (alg.γ w alg.coins)
  profile := fun _ _ => True
  nominal := fun alg => Speeds.equal = .equal → ∀ i, alg.speed i = 1
  distinct := false

/-- The plain reading of the nominal-speed condition: every nominal speed is `1`. -/
theorem nominal_iff (alg : SearchStrategy) : meaning.nominal alg ↔ ∀ i, alg.speed i = 1 :=
  ⟨fun h => h rfl, fun h _ => h⟩

/-- The unit speeds fit the profile. -/
theorem admitsUnit : meaning.AdmitsUnit := fun _ _ => trivial

end MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
