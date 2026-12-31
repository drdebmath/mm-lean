module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Shared: a real number between `b` and `d` lies between `a` and `b` or `a` and `d`

| Source | Lean name | Status |
| --- | --- | --- |
| helper (Flocchini2017Uniform, Lemma 5.3.10 sector transport, pp. 65–66) | `ucf_fb_interval` | PROVED |

Replaces the identical proofs `fb_interval` (AsyncCircleFinishTransport), `fg_fb_interval`
(AsyncCirclePhaseFinishGeom) and `mht_interval` (AsyncManyLinkLockedBiPairHalfTurn), which are
now thin applications of `ucf_fb_interval`. The statement is about real intervals only, so no
local definition needs abstracting.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- If `z` lies in the closed interval between `b` and `d` (in either order), then `z` lies in the closed interval between `a` and `b` or in the one between `a` and `d`. No hypothesis orders `a`, `b`, `d`. -/
theorem ucf_fb_interval {a b d z : ℝ} (h : z ∈ Set.Icc (min b d) (max b d)) :
    z ∈ Set.Icc (min a b) (max a b) ∨ z ∈ Set.Icc (min a d) (max a d) := by
  obtain ⟨h1, h2⟩ := h
  simp only [Set.mem_Icc, min_le_iff, le_max_iff] at h1 h2 ⊢
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases le_total z a with h3 | h3 <;> tauto

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
