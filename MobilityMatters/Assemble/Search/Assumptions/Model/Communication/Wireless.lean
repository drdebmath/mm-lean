module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication

@[expose] public section

/-!
# Communication `wireless`

Every robot can send to every other robot instantly at any distance (`Search.Wireless`)
[Czyzowicz2014Evacuating].

The survey's assumption: `site/assumptions/a/search-in-geometric-domains--communication--wireless.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Wireless**: robot `i` learns from robot `j` at any distance, forward in time
(`Search.Wireless`). -/
def meaning : Meaning where
  learns := fun _S γ j i s t => Wireless γ j i s t

end MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
