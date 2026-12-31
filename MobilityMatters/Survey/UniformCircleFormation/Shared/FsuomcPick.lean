module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared helper: a nonempty picked analogy class has the selecting property

A support lemma for the walker selection of Algorithm UCF ([Flocchini2017Uniform], §4.1,
`pickClass`, p. 29). It replaces the identical proofs of `fsuomc_pick`
(`AsyncFiveSymUnlockedOrdMiddleCases`), `fsuomt_pick` (`AsyncFiveSymUnlockedOrdMiddleTarget`) and
`manyLink_radial_pick` (`AsyncManyLinkRadial`), which are kept as thin applications. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 29, engine support (`pickClass`) | `pickClass_prop_of_nonempty` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- If `pickClass A Q` is nonempty, the picked class satisfies `Q`: `pickClass` selects the
analogy class of least `mu` among those satisfying `Q`, and is empty when none does. -/
theorem pickClass_prop_of_nonempty {A : Finset P} {Q : Finset P → Prop}
    (h : (pickClass A Q).Nonempty) : Q (pickClass A Q) := by
  by_cases hQ : (A.filter fun x => Q (analogyClass A x)).Nonempty
  · obtain ⟨x, hx, he⟩ :=
      Finset.mem_image.1 (Finset.min'_mem _ (hQ.image (mu A)))
    rw [pickClass, dite_eq_left_of_eq_true (eq_true hQ), ← he]
    exact (Finset.mem_filter.1 hx).2
  · simp [pickClass, hQ] at h

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
