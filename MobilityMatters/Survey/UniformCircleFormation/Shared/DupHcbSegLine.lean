module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterPaths

@[expose] public section

/-!
# UCF ASYNC: segment and anchor helpers shared by the Half-disk step files

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `dup_hcb_cross_add` | PROVED |
| helper (no paper statement) | `dup_hcb_seg_line` | PROVED |
| helper (no paper statement) | `dup_hcb_anchor` | PROVED |

One proof each for the lemmas that `AsyncCircleLookHalfDiskOuterCaseBStep` (`hcb_*`) and
`AsyncCircleLookHalfDiskOuterRadialStep` (`hrs_*`) both proved. Those files apply these.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- The cross product is additive in its second argument: `cross w (a + b) = cross w a + cross w b`. -/
theorem dup_hcb_cross_add (w a b : P) : cross w (a + b) = cross w a + cross w b := by
  rw [← sub_neg_eq_add, hdo_cross_sub, hdo_cross_neg_right, sub_neg_eq_add]

/-- A segment from a point off the line of `u` to a point on it meets the line only there. -/
theorem dup_hcb_seg_line {o u xj A q : P} (hxj : cross u (xj - o) ≠ 0) (hA : cross u (A - o) = 0)
    (hq : q ∈ segment ℝ xj A) (hc : cross u (q - o) = 0) : q = A := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have ho : o = s • o + t • o := by rw [← add_smul, hst, one_smul]
  have e : s • xj + t • A - o = s • (xj - o) + t • (A - o) := by
    calc s • xj + t • A - o = s • xj + t • A - (s • o + t • o) := by rw [← ho]
      _ = s • (xj - o) + t • (A - o) := by rw [smul_sub, smul_sub]; abel
  rw [e, dup_hcb_cross_add, hdo_cross_smul, hdo_cross_smul, hA, mul_zero, add_zero] at hc
  have hs0 : s = 0 := (mul_eq_zero.1 hc).resolve_right hxj
  have ht1 : t = 1 := by linarith
  rw [hs0, ht1, zero_smul, one_smul, zero_add]

/-- Two vectors of equal norm on one line through `0` are equal or opposite. -/
theorem dup_hcb_anchor {u v : P} (hu0 : u ≠ 0) (hn : ‖v‖ = ‖u‖) (hc : cross u v = 0) :
    v = u ∨ v = -u := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, v = l • u := ⟨_, hdo_parallel hu0 hc⟩
  rw [hl, norm_smul, Real.norm_eq_abs] at hn
  have h1 : |l| = 1 :=
    mul_right_cancel₀ (norm_ne_zero_iff.2 hu0) (hn.trans (one_mul _).symm)
  rcases (abs_eq zero_le_one).1 h1 with h | h
  · left; rw [hl, h, one_smul]
  · right; rw [hl, h, neg_one_smul]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
