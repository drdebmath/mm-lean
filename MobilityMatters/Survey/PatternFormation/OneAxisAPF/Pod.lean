module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.Bridge
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.Cert
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodCert

@[expose] public section

/-!
# Algorithm Pod ([Flocchini2008Arbitrary] §5.3, Theorem 5.2)

Hub task 929 (split, debasish).  For patterns on one vertical line (`Υ+ ≡ Υm`), with an odd
number of robots agreeing on North only, Algorithm Pod forms the pattern under ASYNC with
non-rigid moves.  Interface: `OneAxisAPF.Bridge`.
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open MobilityMatters.Plane

/-- **Theorem 5.2** ([Flocchini2008Arbitrary]): one rule forms every odd pattern of distinct
points on one vertical line. -/
theorem pod_forms : ∃ R : OneAxisRule, ∀ F : Multiset P, F.Nodup → Odd F.card →
    VerticalPattern F → R.FormsAt F := by
  obtain ⟨R, hR⟩ := pod_cert
  exact ⟨R, fun F h1 h2 h3 => formsAt_of_cert R F (hR F h1 h2 h3)⟩

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
