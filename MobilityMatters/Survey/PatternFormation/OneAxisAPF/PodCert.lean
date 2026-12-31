module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.Cert
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodAgreeFinal
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodV
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodM
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodLift
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodStart

@[expose] public section

/-!
# Algorithm Pod has a one-axis batch certificate ([Flocchini2008Arbitrary] §5.3)

Hub task 1715 (split, debasish).  The rule: Algorithm Pod (Algorithm 5, with the routines
`GetUnbalanced2`, `Towards`, `LastFix` of §5.3 and Appendix B and `FindFinalPositions2`),
written in East-agreeing coordinates and serialised where the paper moves robots
concurrently, so that its moves form batches with fixed straight-line targets (`Cert`,
`Cert.lean`).  The certificate carries Lemmas 5.11-5.14 and Property 5.1 (pp. 434-436) in
static form.
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open MobilityMatters.Plane

/-- **Algorithm Pod has a certificate** for every odd pattern of distinct points on one vertical
line ([Flocchini2008Arbitrary] Lemmas 5.11-5.14, Thm 5.2). -/
theorem pod_cert : ∃ R : OneAxisRule, ∀ F : Multiset P, F.Nodup → Odd F.card →
    VerticalPattern F → ∀ n, F.card = n → Nonempty (Cert R F n) := by
  refine ⟨Pod.podRule, fun F hnd hodd hv n hn => ⟨{
    Good := Pod.podGood
    measure := Pod.podMeasure F
    agree := fun c hG i => Pod.pod_agree F hnd hodd hv hn c hG i
    final := fun c hG hfix => Pod.pod_final F hnd hodd hv hn c hG hfix
    keep := fun c hG c' hI i b => ?_
    next := fun c hG hmv => ?_
    start := fun c hc => Pod.pod_start F hnd hodd hv hn c hc }⟩⟩
  · obtain ⟨hc, hk⟩ := hG
    have key : Pod.podGood c' ∧ ∀ i, tgt Pod.podRule F c' i true = tgt Pod.podRule F c i true := by
      have : Pod.podKind (Finset.univ.image c) = 0 ∨ Pod.podKind (Finset.univ.image c) = 1 ∨
          Pod.podKind (Finset.univ.image c) = 2 ∨ Pod.podKind (Finset.univ.image c) = 3 ∨
          Pod.podKind (Finset.univ.image c) = 4 := by omega
      rcases this with h | h | h | h | h
      · exact Pod.pod_keep_V F hnd hodd hv hn c hc h c' hI
      · exact Pod.pod_keep_M F hnd hodd hv hn c hc h c' hI
      · exact Pod.pod_keep_Q F hnd hodd hv hn c hc h c' hI
      · exact Pod.pod_keep_TP F hnd hodd hv hn c hc h c' hI
      · exact Pod.pod_keep_BU F hnd hodd hv hn c hc h c' hI
    cases b
    · rw [Pod.pod_agree F hnd hodd hv hn c' key.1 i]
      exact key.2 i
    · exact key.2 i
  · obtain ⟨hc, hk⟩ := hG
    have : Pod.podKind (Finset.univ.image c) = 0 ∨ Pod.podKind (Finset.univ.image c) = 1 ∨
        Pod.podKind (Finset.univ.image c) = 2 ∨ Pod.podKind (Finset.univ.image c) = 3 ∨
        Pod.podKind (Finset.univ.image c) = 4 := by omega
    rcases this with h | h | h | h | h
    · exact Pod.pod_next_V F hnd hodd hv hn c hc h hmv
    · exact Pod.pod_next_M F hnd hodd hv hn c hc h hmv
    · exact Pod.pod_next_Q F hnd hodd hv hn c hc h hmv
    · exact Pod.pod_next_TP F hnd hodd hv hn c hc h hmv
    · exact Pod.pod_next_BU F hnd hodd hv hn c hc h hmv

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
