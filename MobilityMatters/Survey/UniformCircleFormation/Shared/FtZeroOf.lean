module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared helper: a vector orthogonal and parallel to a nonzero vector is zero

A support lemma for the half-plane arguments of `Survey/UniformCircleFormation` (the boundary line of
a closed half-plane through the centre, §4.1 p. 19 of [Flocchini2017Uniform]). No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 19, engine support | `ucf_zero_of` | PROVED |

The three former copies (`ft_zero_of`, `chg_zero_of`, `htl_zero_of`) are now one-line applications.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- If `w ≠ 0`, `cross w p = 0` and `dot w p = 0`, then `p = 0`: in the plane, a vector both
parallel and orthogonal to a nonzero vector is zero. -/
theorem ucf_zero_of {w p : P} (hw : w ≠ 0) (hc : cross w p = 0) (hd : dot w p = 0) : p = 0 := by
  have hid : dot w w * dot p p = cross w p ^ 2 + dot w p ^ 2 := by simp only [dot, cross]; ring
  rw [hc, hd] at hid
  have hww : dot w w ≠ 0 := by
    intro h0
    apply hw
    have a0 : w.ofLp 0 = 0 := by unfold dot at h0; nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1)]
    have a1 : w.ofLp 1 = 0 := by unfold dot at h0; nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1)]
    ext i; fin_cases i
    · simpa using a0
    · simpa using a1
  have hpp : dot p p = 0 := by
    have : dot w w * dot p p = 0 := by rw [hid]; ring
    exact (mul_eq_zero.1 this).resolve_left hww
  have a0 : p.ofLp 0 = 0 := by unfold dot at hpp; nlinarith [sq_nonneg (p.ofLp 0), sq_nonneg (p.ofLp 1)]
  have a1 : p.ofLp 1 = 0 := by unfold dot at hpp; nlinarith [sq_nonneg (p.ofLp 0), sq_nonneg (p.ofLp 1)]
  ext i; fin_cases i
  · simpa using a0
  · simpa using a1

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
