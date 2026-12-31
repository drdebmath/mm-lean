module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement

@[expose] public section

/-!
# Movement `two-way`

Every robot stays on the domain, in either direction (`Search.TwoWayMovement`).

The survey's assumption: `site/assumptions/a/patrolling--movement--two-way.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.TwoWay

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Two way**. -/
def meaning : Meaning where
  constrain := fun _ alg w P => (∀ (r : Fin alg.k → ℝ) (i : Fin alg.k),
      TwoWayMovement w.domain (alg.γ w r i)) ∧ P

end MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.TwoWay
