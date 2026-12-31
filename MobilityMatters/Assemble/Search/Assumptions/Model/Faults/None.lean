module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults

@[expose] public section

/-!
# Faults `none`

Every robot reports the hidden point when it passes over it and never a false one
(`Search.NoFaults`); the instances of the same shape are compared, and a discovery by any robot
is news.

The survey's assumption: `site/assumptions/a/search-in-geometric-domains--faults--none.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **No faults**. -/
def meaning : Meaning where
  shape := SameShape
  newsReaches := fun L alg w w' r j i u s =>
    (L alg.senders (alg.γ w r) j i u s ∧ Found alg w j u) ∨
      (L alg.senders (alg.γ w' r) j i u s ∧ Found alg w' j u)
  ok := fun alg w => NoFaults (alg.γ w alg.coins) w.hidden (alg.reports w)

/-- The compared instances have the same start. -/
theorem sameStart : meaning.SameStart := fun _ _ h => h.2.2.2.2.1

/-- The compared instances have the same speeds. -/
theorem sameSpeeds : meaning.SameSpeeds := fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
