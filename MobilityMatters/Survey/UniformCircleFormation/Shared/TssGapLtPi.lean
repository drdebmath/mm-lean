module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets

@[expose] public section

/-!
# Uniform circle formation: clockwise gaps of a non-half-disk set are below `π`

Source: elementary plane geometry (no paper statement). The lemma was proved identically as
`tss_gap_lt_pi` (`AsyncCircleSecSymmetry`), `mlg_gap_lt_pi` (`AsyncManyLinkGeometry`) and
`bas_tss_gap_lt_pi` (`AsyncPreRegularCoverBiAllSECPairs`) (cleanup task #6556); those names are now
thin applications of `ucf_gap_lt_pi`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_gap_lt_pi` | PROVED |

Proof: a gap of at least `π` puts the set in a closed half-plane, so it is a Half-disk.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- If `S` is neither co-radial (`hC`) nor a half-disk (`hH`), and `p ∈ S` with `S.erase p` nonempty, then the clockwise gap `cw (center S) p (cwNext S p)` is strictly less than `Real.pi`. -/
theorem ucf_gap_lt_pi {S : Finset P} (hC : ¬ IsCoRadial S) (hH : ¬ IsHalfDisk S) {p : P}
    (hp : p ∈ S) (he : (S.erase p).Nonempty) :
    cw (center S) p (cwNext S p) < Real.pi := by
  by_contra hge
  push Not at hge
  obtain ⟨-, hmin⟩ := fc_next_spec he
  obtain ⟨q, hq⟩ := he
  have hpc : p ≠ center S :=
    fc_ne_center hC hp (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq).symm
  apply hH
  refine ⟨-(p - center S), neg_ne_zero.2 (sub_ne_zero.2 hpc), fun z hz => ?_⟩
  have hneg : cross (-(p - center S)) (z - center S) = -cross (p - center S) (z - center S) := by
    simp only [cross, PiLp.neg_apply]; ring
  rw [hneg]
  by_cases hzp : z = p
  · rw [hzp]
    have : cross (p - center S) (p - center S) = 0 := by simp only [cross]; ring
    linarith
  · have hzc : z ≠ center S := fc_ne_center hC hz hp hzp
    have hge' : Real.pi ≤ cw (center S) p z := le_trans hge (hmin z (Finset.mem_erase.2 ⟨hzp, hz⟩))
    have hlt := (fc_cw_mem (center S) p z).2
    have hsin : Real.sin (cw (center S) p z) ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := cw (center S) p z - Real.pi)
        (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    have hs := ft_sin_cw hpc hzc
    have hpos : 0 < ‖(⟨(p - center S).ofLp 0, (p - center S).ofLp 1⟩ : ℂ)‖ *
        ‖(⟨(z - center S).ofLp 0, (z - center S).ofLp 1⟩ : ℂ)‖ :=
      mul_pos (norm_pos_iff.2 (ft_cplx_ne hpc)) (norm_pos_iff.2 (ft_cplx_ne hzc))
    nlinarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
