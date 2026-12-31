module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults

@[expose] public section

/-!
# Faults `crash`

The robots the adversary chooses (at most the budget of the variant) may stay silent; the
others report reliably (`CrashFaultsOf`).  The instances of the same shape **up to the faults**
are compared, and only a discovery by a robot that is not faulty in its run is news.

The survey's assumption: `site/assumptions/a/search-in-geometric-domains--faults--crash.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Crash

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- **Crash faults**. -/
def meaning : Meaning where
  shape := SameShapeUpToFaults
  newsReaches := fun L alg w w' r j i u s =>
    (L alg.senders (alg.γ w r) j i u s ∧ (j.val ∉ w.faulty ∧ Found alg w j u)) ∨
      (L alg.senders (alg.γ w' r) j i u s ∧ (j.val ∉ w'.faulty ∧ Found alg w' j u))
  ok := fun alg w => CrashFaultsOf (faultyRobots w)
      (alg.γ w alg.coins) w.hidden (alg.reports w)

/-- The compared instances have the same start. -/
theorem sameStart : meaning.SameStart := fun _ _ h => h.2.2.2.2.1

/-- The compared instances have the same speeds. -/
theorem sameSpeeds : meaning.SameSpeeds := fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2

end MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Crash
