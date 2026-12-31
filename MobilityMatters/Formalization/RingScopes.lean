module

public import MobilityMatters.Formalization.SourceScopes

@[expose] public section

/-!
# Fixed-size/team statements for terminating ring exploration

The source fixes the ring size and team before quantifying over programs. This
interface contains no operational model imports, so the generated claims can
use it without a cycle. It is an unconditional impossibility contract, not a
numerical resource lower bound that presumes a solver for the impossible class.
-/

namespace MobilityMatters.Formalization

/-- Flocchini et al. 2013, Lemma 2.1: for each ring of at least three nodes
and every positive smaller team dividing its size, no admitted program solves
the fixed-size/team class. Native proofs also construct initialized fair runs.
The source's evenly spaced start is among the adversary's tower-free choices. -/
def DivisibilityRingQuestion (M : Model) : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 0 < k → k ∣ n → k < n →
    ScopedQuestion M (fixedSizeTeamScope M n k) .finite .finite .finite .finite

end MobilityMatters.Formalization
