module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymClassify

@[expose] public section

/-!
# Shared helper: an axis gives `alphaMin = betaMin` (non-Co-radial)

| Source | Lean statement | Status |
| --- | --- | --- |
| helper: an axis reverses the angle sequences | `dup_fslb_axis_min` | PROVED |

Shared by `AsyncFiveSymFinishLandedBi` (`fslb_axis_min`) and `AsyncFiveSymLockedTBi`
(`fslTB_axis_min`), which apply it (cleanup #6629).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Helper: an axis reverses the angle sequences, so `alphaMin = betaMin` (for a non-Co-radial set). -/
theorem dup_fslb_axis_min {A : Finset P} (hC : ¬ IsCoRadial A) (hne : A.Nonempty) {v : P}
    (hax : IsAxis A v) : alphaMin A = betaMin A := by
  obtain ⟨hv, hvS⟩ := hax
  have hvv : dot v v ≠ 0 := by
    intro h0
    apply hv
    unfold dot at h0
    exact mlg_pt_ext (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
      (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
  obtain ⟨F, hF⟩ : ∃ F : Frame, F = mlgFrame (center A) (mlgRef v v) (mlgRef_orth hvv rfl) :=
    ⟨_, rfl⟩
  have hFv : ∀ z, F.toLocal z = reflect (center A) v z := by
    intro z
    rw [hF]
    exact mlgRef_reflect hvv z
  have hFS : A.image F.toLocal = A := by
    conv_rhs => rw [← hvS]
    exact Finset.image_congr (fun z _ => hFv z)
  have hdet : ¬ 0 < F.R.det := by rw [hF]; exact mlgRef_det hvv rfl
  obtain ⟨x0, hx0⟩ := hne
  have hRx : reflect (center A) v x0 ∈ A := by
    rw [← hFv, ← hFS]
    exact Finset.mem_image_of_mem _ hx0
  have hal : alphaSeq A (reflect (center A) v x0) = betaSeq A x0 := by
    have := alphaSeq_frame F ⟨x0, hx0⟩ hC hx0
    rwa [ite_eq_right hdet, hFS, hFv] at this
  exact lcl_min_eq ⟨x0, hx0⟩ (lcl_img_eq hC hx0 hRx hal)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
