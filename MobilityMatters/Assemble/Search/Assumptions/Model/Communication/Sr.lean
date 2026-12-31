module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication

@[expose] public section

/-!
# Communication `sr`: senders and receivers

The senders transmit instantly at any distance, the receivers never transmit
(`Search.SenderReceiver`) [Georgiou2022Asymmetric].

The survey's assumption: `site/assumptions/a/search-in-geometric-domains--communication--sr.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Sr

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Senders and receivers**: robot `i` learns from robot `j` by meeting it, or from a sender at
any distance (`Search.SenderReceiver`). -/
def meaning : Meaning where
  learns := fun S γ j i s t => SenderReceiver S γ j i s t

end MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Sr
