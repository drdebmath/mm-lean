module

public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults

@[expose] public section

/-!
# Faults `byzantine`

The robots the adversary chooses may lie: their message is the claim the adversary chose
(`SearchInstance.lies`) [Czyzowicz2017Faulty].  The instances of the same shape up to the
faults are compared, and the news is a difference of the messages of a robot in the two runs.

The survey's assumption: `site/assumptions/a/search-in-geometric-domains--faults--byzantine.html`.  Part of the split of the geometric-search engine by
assumption (13 Nov 2026); the old engine's reading of the value (`Assemble/Search.lean`) is this
meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Byzantine

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- The **message** of robot `j` at the time `u` in the run of `w` with the random choices `r`: a
faulty robot sends the claim the adversary has chosen; a reliable one announces the hidden point
when it is on it. -/
noncomputable def message (alg : SearchStrategy) (w : SearchInstance)
    (r : Fin alg.k → ℝ) (j : Fin alg.k) (u : ℝ) : Option (EuclideanSpace ℝ (Fin 2)) :=
  if j.val ∈ w.faulty then
    w.lies j.val u
  else if alg.γ w r j u = w.hidden then some w.hidden else none

/-- **Byzantine faults**. -/
def meaning : Meaning where
  shape := SameShapeUpToFaults
  newsReaches := fun L alg w w' r j i u s => L alg.senders (alg.γ w r) j i u s ∧
      message alg w r j u ≠ message alg w' r j u
  ok := fun alg w => ByzantineFaultsOf (faultyRobots w)
      (alg.γ w alg.coins) w.hidden (alg.reports w)

/-- The compared instances have the same start. -/
theorem sameStart : meaning.SameStart := fun _ _ h => h.2.2.2.2.1

/-- The compared instances have the same speeds. -/
theorem sameSpeeds : meaning.SameSpeeds := fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2

end MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Byzantine
