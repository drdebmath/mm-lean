module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02

@[expose] public section

/-!
# Shared helper: an analogy class is a subset of its set

A support lemma for the similarity-invariance proofs of `Survey/UniformCircleFormation`
([Flocchini2017Uniform] (arXiv version), §4.1). It replaces the identical proofs of
`std_class_subset` (`AsyncCircleStdEquivariant.lean`), `ffe_class_subset`
(`AsyncFiveFinishEquivariant.lean`) and `fiveq_class_subset`
(`AsyncFiveWalkerEquivariant.lean`), which stay as thin applications. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1, analogy classes | `ucf_class_subset` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- An analogy class `C` of `S` (`IsAnalogyClass S C`) is a subset of `S`, since it is `analogyClass S x` for some `x ∈ S`, which is defined by filtering `S`. -/
theorem ucf_class_subset {S C : Finset P} (h : IsAnalogyClass S C) : C ⊆ S := by
  rcases h with ⟨x, _, rfl⟩
  exact Finset.filter_subset _ _

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
