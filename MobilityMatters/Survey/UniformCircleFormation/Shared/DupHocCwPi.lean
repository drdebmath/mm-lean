module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Shared helper: opposite directions are at clockwise angle `π`

One kept proof of the lemma that `hoc_cw_pi` (`AsyncCirclePhaseHandOffClean`) and `dup_cw_pi`
(`Shared/DupHfrCrossNeg`) proved separately; both are thin applications of it. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform Lemma 5.3.6 p. 62, helper | `ucf_cw_pi` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Opposite directions are at clockwise angle `π`. -/
theorem ucf_cw_pi {c x y : P} (h0 : cross (x - c) (y - c) = 0) (hd : dot (x - c) (y - c) < 0) :
    cw c x y = Real.pi := by
  obtain ⟨A, B, hA, hB, hcr, hdt⟩ := cw_cross_dot_trig c x y
  obtain ⟨hm1, hm2⟩ := ucf_cw_mem c x y
  have hAB : 0 < A * B := by
    rcases (mul_nonneg hA hB).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hdt
      linarith
  have hcos : Real.cos (cw c x y) < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hAB.le hc]
  have hsin : Real.sin (cw c x y) = 0 := by
    have h1 : -(A * B) * Real.sin (cw c x y) = 0 := by rw [← hcr, h0]
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact h
  by_contra hne
  rcases eq_or_lt_of_le hm1 with h0' | hpos
  · rw [← h0', Real.cos_zero] at hcos
    linarith
  · have := (Real.sin_eq_zero_iff_of_lt_of_lt (x := cw c x y - Real.pi) (by linarith)
      (by linarith)).1 (by rw [Real.sin_sub_pi, hsin, neg_zero])
    exact hne (by linarith)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
