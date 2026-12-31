module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.Bridge
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondCert

@[expose] public section

/-!
# Algorithm Pond ([Flocchini2008Arbitrary] §5.2, Theorem 5.1)

Hub task 929 (split, debasish).  For patterns not on one vertical line (`Υ+ ≢ Υm`), with an
odd number of robots agreeing on North only, Algorithm Pond (Algorithms 3, 4, with
`CloseToDestination`, §3, and `MoveCarefully`) forms the pattern under ASYNC with non-rigid
moves.  Interface: `OneAxisAPF.Bridge`.
-/

/-! **What is proved** (hub task 1714).  The theorem says that *some* one-axis rule forms every odd
non-vertical pattern of distinct points.  The rule used is **our own (repaired) program**, in the
spirit of §5.2, *not* the printed Algorithm Pond (Algorithms 3, 4): it is serialised, first rotates
the pattern so that its ordinates are distinct, and does not use `CloseToDestination` or
`MoveCarefully` (`PondDesign.lean`, hub task 6924, gives the rule and the reasons).

The proof combines `pond_cert` (`PondCert.lean`: the rule has a one-axis batch certificate `Cert`
for each such pattern) and `formsAt_of_cert` (`Cert.lean`: a certificate forms the pattern in every
fair `EventAbs` run, the argument of [Cicerone2020Methodology] Thm 1).  The East bit may change at
every *Look*: on good configurations the targets do not depend on it (`Cert.agree`), and a symmetric
start is left by the move of one robot (`Cert.start`).

| Source | Lean name | Status |
| --- | --- | --- |
| [Flocchini2008Arbitrary] Theorem 5.1, p. 434, as the existence of a rule | `pond_forms` | PROVED (with our own rule) |
| the printed Algorithm Pond and Lemmas 5.1-5.10, pp. 425-434 | none | NOT STATED (not formalised) |

Import closure: 78 files, over the budget of 60, because `PondCert.lean` alone has 77 (waiver
announced by the coordinator on hub task 1757, 24 Dec 2026).
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open MobilityMatters.Plane

/-- **Theorem 5.1** ([Flocchini2008Arbitrary] p.434): one rule forms every odd pattern of
distinct points that is not on one vertical line. -/
theorem pond_forms : ∃ R : OneAxisRule, ∀ F : Multiset P, F.Nodup → Odd F.card →
    ¬ VerticalPattern F → R.FormsAt F := by
  obtain ⟨R, hR⟩ := pond_cert
  exact ⟨R, fun F h1 h2 h3 => formsAt_of_cert R F (hR F h1 h2 h3)⟩

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
