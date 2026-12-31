module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared fact: every point of a set lies in its smallest enclosing disk

Source: definition of `SED(S)`, [Flocchini2017Uniform] §4.1, p. 19 (`IsSED`, `center`, `radius`
in `AsyncCircleClasses`). Previously proved separately in three files of
`Survey/UniformCircleFormation` (`cs1_disk`, `chsbo_disk`, `hsa_disk_bound`; cleanup task #4974),
which are now thin applications of this lemma.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1, p. 19 (SED contains the set) | `ucf_mem_sed_disk` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- If the radius of `SED(S)` is positive (so a smallest enclosing disk exists and `center`,
`radius` read it), every point of `S` is within `radius S` of `center S`. -/
theorem ucf_mem_sed_disk {S : Finset P} (hr : 0 < radius S) :
    ∀ x ∈ S, dist x (center S) ≤ radius S := by
  by_cases h : ∃ c ρ, IsSED S c ρ
  · simpa only [center, radius, dite_eq_left h] using
      (Classical.choose_spec (Classical.choose_spec h)).1
  · simp [radius, h] at hr

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
