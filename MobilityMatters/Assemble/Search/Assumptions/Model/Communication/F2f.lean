module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication

@[expose] public section

/-!
# Communication `f2f`: face to face

The robots exchange information only when they are at the same point at the same time
(`Search.FaceToFace`) [Czyzowicz2014Evacuating].

The survey's assumption: `site/assumptions/a/search-in-geometric-domains--communication--f2f.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Face to face**: robot `i` learns from robot `j` only by meeting it (`Search.FaceToFace`). -/
def meaning : Meaning where
  learns := fun _S γ j i s t => FaceToFace γ j i s t

end MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
