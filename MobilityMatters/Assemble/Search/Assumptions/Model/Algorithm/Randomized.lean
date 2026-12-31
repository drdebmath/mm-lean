module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm

@[expose] public section

/-!
# Algorithm `randomized`

A strategy is a distribution over trajectories (`SearchDistribution`) [Kao1996Randomized], and
a task is read on every outcome of the distribution.

The survey's assumption: `site/assumptions/a/search-in-geometric-domains--algorithm--randomized.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Randomized

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Randomised**. -/
def meaning : Meaning where
  ignoresCoins := fun alg => Randomness.randomized = .deterministic →
      ∀ (w : SearchInstance) (r r' : Fin alg.k → ℝ) (i : Fin alg.k) (t : ℝ),
        alg.γ w r i t = alg.γ w r' i t
  read := fun _ r => r

/-- A strategy that ignores the random choices meets the condition. -/
theorem admitsCoinFree : meaning.AdmitsCoinFree := fun _ h _ => h

/-- The plain reading: no condition. -/
theorem ignoresCoins_iff (alg : SearchStrategy) : meaning.ignoresCoins alg ↔ True :=
  ⟨fun _ => trivial, fun _ h => Randomness.noConfusion h⟩

end MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Randomized
