module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# Shared helper: nonneg dot products place a set in a closed half-disk

Cleanup: one proof of the helper formerly duplicated as the private `fsg_halfdisk`
(`AsyncFiveSymFinishRelocGeom`) and `mllbe_nonneg_halfdisk`
(`AsyncManyLinkLockedBiPairExistsReloc`). No survey claim.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- If `v ≠ 0` and every point `x` of `A` satisfies `0 ≤ dot v (x - center A)`, then `A` lies in a closed half-disk (`IsHalfDisk A`), witnessed by the direction perpendicular to `v`. -/
theorem ucf_halfdisk_of_nonneg_dot {A : Finset P} {v : P} (hv : v ≠ 0)
    (h : ∀ x ∈ A, 0 ≤ dot v (x - center A)) : IsHalfDisk A := by
  let w : P := WithLp.toLp 2 ![-v.ofLp 1, v.ofLp 0]
  have hw : w ≠ 0 := by
    intro he
    apply hv
    have h0 := congrArg (fun p : P => p.ofLp 1) he
    have h1 := congrArg (fun p : P => p.ofLp 0) he
    apply mlg_pt_ext
    · simpa [w] using h0
    · simpa [w] using h1
  refine ⟨w, hw, fun x hx => ?_⟩
  have he : cross w (x - center A) = -dot v (x - center A) := by
    simp [cross, dot, w]
    ring
  rw [he]
  exact neg_nonpos.mpr (h x hx)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
