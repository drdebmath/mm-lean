module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SatisfiedConcordance

@[expose] public section

/-!
# The satisfied points of a Valid set on its SEC are pairwise concordant

| Source | Lean name | Status |
| --- | --- | --- |
| Target definition pp. 25–26, Obs. 4.1.15 p. 26, Lemma 5.3.11 pp. 67–68 | `satisfied_sub_concordanceClass` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem satisfied_sub_concordanceClass {S : Finset P} (hv : IsValid S)
    (hS : ∀ x ∈ S, OnSEC S x) (ha : ¬ HasAxis S) :
    ∃ x ∈ S, S.filter (Satisfied S) ⊆ concordanceClass S x := by
  have hn : 0 < S.card := by have := hv.1; omega
  by_cases hF : (S.filter (Satisfied S)).Nonempty
  · obtain ⟨x0, hx0⟩ := hF
    obtain ⟨hx0S, hsx0⟩ := Finset.mem_filter.1 hx0
    refine ⟨x0, hx0S, fun x hx => ?_⟩
    obtain ⟨hxS, hsx⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hxS, satisfied_concordant_pair hv hS ha hx0S hxS hsx0 hsx⟩
  · obtain ⟨x0, hx0S⟩ := Finset.card_pos.1 hn
    refine ⟨x0, hx0S, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.1 hF]
    exact Finset.empty_subset _

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
