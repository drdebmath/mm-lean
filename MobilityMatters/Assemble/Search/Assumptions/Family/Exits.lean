module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Problems.Other

@[expose] public section

/-!
# The exits axis of the families of `search-in-geometric-domains`

A problem axis of `evacuation` and `chauffeuring` (shared value files).  The **meaning** of a value:
the exits condition of an instance, given what an exit of the domain is.
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Exits

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- The **meaning** of the number of exits. -/
structure Meaning where
  /-- the exits condition, given the exits of the domain -/
  ok : (SearchInstance → EuclideanSpace ℝ (Fin 2) → Prop) → SearchInstance → Prop

end MobilityMatters.Assemble.Search.Assumptions.Family.Exits
