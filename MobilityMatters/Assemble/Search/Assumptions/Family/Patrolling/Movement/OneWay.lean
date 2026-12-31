module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement

@[expose] public section

/-!
# Movement `one-way`

On a closed fence every robot keeps its direction (`Search.OneWayMovement`), for every outcome of
the random choices; elsewhere nothing is added.

The survey's assumption: `site/assumptions/a/patrolling--movement--one-way.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **One way**. -/
def meaning : Meaning where
  constrain := fun closed alg w P => bif closed then
      ((∀ (r : Fin alg.k → ℝ) (i : Fin alg.k), OneWayMovement w.len (alg.γ w r i)) ∧ P) else P

end MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
