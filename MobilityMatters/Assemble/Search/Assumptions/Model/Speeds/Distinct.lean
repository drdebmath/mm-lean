module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds

@[expose] public section

/-!
# Speeds `distinct`

Robot `i` moves at most at the speed `w.speeds i` **of the instance**, known to all and not
chosen by the strategy [Lamprou2020Fast] [Bampas2019Speeds]; the admitted speed vectors are
positive and in the range of the variant.

The survey's assumption: `site/assumptions/a/search-in-geometric-domains--speeds--distinct.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Distinct

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Distinct speeds**. -/
def meaning : Meaning where
  ok := fun alg w => DistinctSpeeds (fun i : Fin alg.k => w.speeds i.val) (alg.γ w alg.coins)
  profile := fun range v => (∀ i, 0 < v i) ∧ range v
  nominal := fun alg => Speeds.distinct = .equal → ∀ i, alg.speed i = 1
  distinct := true

/-- The plain reading of the nominal-speed condition: none. -/
theorem nominal_iff (alg : SearchStrategy) : meaning.nominal alg ↔ True :=
  ⟨fun _ => trivial, fun _ h => Speeds.noConfusion h⟩

/-- The unit speeds fit the profile when they fit the range. -/
theorem admitsUnit : meaning.AdmitsUnit := fun _ h => ⟨fun _ => one_pos, h⟩

end MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Distinct
