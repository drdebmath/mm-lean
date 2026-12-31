module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Problems.Other

@[expose] public section

/-!
# The robots axis of the families of `search-in-geometric-domains`

A problem axis of `evacuation` and `linear-search` (shared value files).  The **meaning** of a value:
the sizes of the team it admits.
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Robots

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- The **meaning** of the size of the team. -/
structure Meaning where
  /-- the sizes of the team admitted -/
  ok : ℕ → Prop

/-- **A team has a robot** (every value has it). -/
def Meaning.Positive (R : Meaning) : Prop := ∀ k, R.ok k → 1 ≤ k

end MobilityMatters.Assemble.Search.Assumptions.Family.Robots
