module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm

@[expose] public section

/-!
# Algorithm `deterministic`

The trajectories do not depend on the random choices (`Search.DeterministicStrategy`), and a
task is read on the one trajectory.

The survey's assumption: `site/assumptions/a/search-in-geometric-domains--algorithm--deterministic.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Deterministic**. -/
def meaning : Meaning where
  ignoresCoins := fun alg => Randomness.deterministic = .deterministic →
      ∀ (w : SearchInstance) (r r' : Fin alg.k → ℝ) (i : Fin alg.k) (t : ℝ),
        alg.γ w r i t = alg.γ w r' i t
  read := fun d _ => d

/-- A strategy that ignores the random choices meets the condition. -/
theorem admitsCoinFree : meaning.AdmitsCoinFree := fun _ h _ => h

/-- The plain reading: the trajectories ignore the random choices. -/
theorem ignoresCoins_iff (alg : SearchStrategy) : meaning.ignoresCoins alg ↔
    ∀ (w : SearchInstance) (r r' : Fin alg.k → ℝ) (i : Fin alg.k) (t : ℝ),
      alg.γ w r i t = alg.γ w r' i t :=
  ⟨fun h => h rfl, fun h _ => h⟩

end MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
