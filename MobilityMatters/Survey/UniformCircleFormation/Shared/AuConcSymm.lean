module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Shared helper: concordance is symmetric

A support lemma for the concordance arguments of `Survey/UniformCircleFormation` (concordance, §4.1
p. 22 of [Flocchini2017Uniform]). `Concordant S x y` is a disjunction over the two orientations, so
exchanging `x` and `y` swaps the disjuncts. It replaces five identical private or local copies
(`au_conc_symm`, `axf_conc_symm`, `mhx_symm`, `mlta_symm`, `mlug_conc_symm`). No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 22, engine support | `ucf_conc_symm` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Concordance of `x` and `y` in `S` is symmetric: a witness `k` for `x, y` in one orientation is a witness for `y, x` in the other. No hypothesis on `S` is needed. -/
theorem ucf_conc_symm {S : Finset P} {x y : P} (h : Concordant S x y) : Concordant S y x := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨k, Or.inr h⟩
  · exact ⟨k, Or.inl h⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
