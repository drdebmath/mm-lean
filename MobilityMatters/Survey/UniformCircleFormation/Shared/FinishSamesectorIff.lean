module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FaComm

@[expose] public section

/-!
# Shared: anchored characterisation of `SameSector`

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 (helper) | `fsi_iff_le` | PROVED |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 (helper) | `fsi_sameSector_iff` | PROVED |

One copy of the proof that, for an anchor `e ∈ E`, two points lie in the same main sector of `E`
around `c` exactly when no point of `E` has its anchored clockwise angle between theirs. The files
`AsyncCircleFinishAngles`, `AsyncCircleFinishReachTwo`, `AsyncCirclePhaseFinishGeom` and
`AsyncManyLinkLockedBiPairHalfTurn` keep their old names as thin applications.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- For `e ∈ E` and `x`, `y` ordered by `cw c e x ≤ cw c e y`, `x` and `y` lie in the same main sector of `E` around `c` if and only if no point `z ∈ E` has its clockwise angle from `e` in the closed interval between `cw c e x` and `cw c e y`. -/
theorem fsi_iff_le {c e : P} {E : Finset P} (he : e ∈ E) {x y : P}
    (hab : cw c e x ≤ cw c e y) :
    SameSector c E x y ↔ ∀ z ∈ E, cw c e z ∉ Set.Icc (cw c e x) (cw c e y) := by
  obtain ⟨ha0, ha1⟩ := ucf_cw_mem c e x
  obtain ⟨hb0, hb1⟩ := ucf_cw_mem c e y
  have hθe : cw c e e = 0 := fc_cw_self c e
  constructor
  · rintro (h | h) z hz ⟨hz1, hz2⟩
    · have h2 := h z hz
      rw [ucf_cw_ge hab, ucf_cw_ge hz1] at h2
      linarith
    · rcases eq_or_lt_of_le hab with hab' | hab'
      · have h2 := h z hz
        rw [ucf_cw_ge (show cw c e y ≤ cw c e x by linarith),
          ucf_cw_ge (show cw c e y ≤ cw c e z by linarith)] at h2
        linarith
      · have h2 := h e he
        rw [ucf_cw_lt hab', ucf_cw_lt (show cw c e e < cw c e y by linarith)] at h2
        linarith
  · intro h
    refine Or.inl fun z hz => ?_
    have hz := h z hz
    obtain ⟨hz0, hz1⟩ := ucf_cw_mem c e z
    rw [ucf_cw_ge hab]
    rcases le_or_gt (cw c e x) (cw c e z) with h1 | h1
    · rw [ucf_cw_ge h1]
      have : cw c e y < cw c e z := by
        by_contra h3
        exact hz ⟨h1, not_lt.1 h3⟩
      linarith
    · rw [ucf_cw_lt h1]
      linarith

/-- The unordered form of `fsi_iff_le`: for `e ∈ E`, `x` and `y` lie in the same main sector of `E` around `c` if and only if no point `z ∈ E` has its clockwise angle from `e` in the closed interval between `cw c e x` and `cw c e y`, with the endpoints ordered by `min` and `max`. -/
theorem fsi_sameSector_iff {c e : P} {E : Finset P} (he : e ∈ E) (x y : P) :
    SameSector c E x y ↔ ∀ z ∈ E,
      cw c e z ∉ Set.Icc (min (cw c e x) (cw c e y)) (max (cw c e x) (cw c e y)) := by
  rcases le_total (cw c e x) (cw c e y) with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    exact fsi_iff_le he hab
  · rw [min_eq_right hab, max_eq_left hab, sameSector_comm]
    exact fsi_iff_le he hab

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
