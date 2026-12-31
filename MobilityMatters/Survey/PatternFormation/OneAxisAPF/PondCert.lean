module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondNormalForm
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondAgreeFinal
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondAnchored
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondLeaving
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondUp
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondBrk
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondStart

@[expose] public section

/-!
# A one-axis batch certificate for every odd non-vertical pattern

Hub task 1757 (split of 1714).  The rule is **our own (repaired) rule** of `PondDesign.lean` (task 6924),
in the spirit of [Flocchini2008Arbitrary] §5.2 (pp. 425-434), not the printed Algorithm Pond.  Each
obligation of the design is proved in its own file (tasks 6944 to 6952).

| source | Lean | status |
|---|---|---|
| our own (repaired) program, in the spirit of §5.2 | `pond_cert` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open MobilityMatters.Plane

open PondDesign

/-- **A one-axis rule with a certificate** for every odd pattern of distinct points not on one vertical
line: our own rule, in the spirit of [Flocchini2008Arbitrary] §5.2. -/
theorem pond_cert : ∃ R : OneAxisRule, ∀ F : Multiset P, F.Nodup → Odd F.card →
    ¬ VerticalPattern F → ∀ n, F.card = n → Nonempty (Cert R F n) := by
  exact pond_cert_of_obligations ⟨normalFormObl, equivariantObl, agreeObl, finalObl, phaseObl_zero,
    phaseObl_one, phaseObl_two, phaseObl_three, phaseObl_four, phaseObl_five, startObl⟩

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
