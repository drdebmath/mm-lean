module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Search.DomainsExtra

@[expose] public section

/-!
# The movement axis of the family `patrolling`

The **meaning** of a value: the condition it adds to the task, given whether the domain is a
closed fence.  Read by every family of the engine (the others take `one-way`, which constrains
nothing off a closed fence).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- The **meaning** of the direction of movement. -/
structure Meaning where
  /-- the condition added to a task `P`, given whether the domain is a closed fence -/
  constrain : Bool → (alg : SearchStrategy) → SearchInstance → Prop → Prop

end MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement
