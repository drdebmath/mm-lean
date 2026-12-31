module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymMiddle

@[expose] public section

/-!
# Five robots: one antipodal pair is added and existing pairs persist

Source: Flocchini2017Uniform, arXiv Theorem 5.4.3 (p. 75), asymmetric case.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, p. 75 (asymmetric case: the antipodal finish adds a pair, keeps the others) | `five_asym_antipodal_grows` | PROVED |

Proof: let `M = fiveAsymMid A w`, `E = extPts M = A.erase w`. The relocated point `antipode A q`
lies on `SEC(M)` (`fr_reloc_onSEC`) and outside `E` (`fr_sameSector_ne`), so
`B = E ∪ {antipode A q}` has `SED(B) = SED(M) = SED(A)` (`ft_center_radius`) and antipodality in
`A` transfers to `B`. An antipodal pair of `A` avoids `w` (`hwn`), so it lies in `E ⊆ B`:
`antipodalPts A ⊆ antipodalPts B`. The point `q` is paired in `B` with `antipode A q`, but not in
`A`: its partner would be `antipode A q`, which is not in `E` and is not `w` (`w` is unpaired).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A reachable antipodal finish introduces a pair without losing an existing pair. -/
theorem five_asym_antipodal_grows {A B : Finset P} {w p q : P}
    (hA : IsValid A) (hsec : ∀ x ∈ A, OnSEC A x)
    (hm : FiveAsymMiddle A w p) (hwn : w ∉ antipodalPts A)
    (hq : q ∈ A.erase w) (hrel : IsRelocation (fiveAsymMid A w) {antipode A q})
    (hB : B = insert (antipode A q) (A.erase w)) :
    (antipodalPts A).card < (antipodalPts B).card := by
  have _u := hA
  have hext := hm.external
  -- the relocated point is not an external point of `M`
  have hnotE : antipode A q ∉ A.erase w := by
    obtain ⟨f, hf, hR⟩ := hrel
    have h1 : antipode A q ∈ (intPts (fiveAsymMid A w)).image f := by
      rw [← hR]; exact Finset.mem_singleton_self _
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 h1
    have h2 := fr_sameSector_ne (hf.2 x hx).2
    rw [hfx, hext] at h2
    exact h2
  -- `B` keeps the smallest enclosing disk of `A`
  have hBeq : extPts (fiveAsymMid A w) ∪ {antipode A q} = B := by
    rw [hext, hB, Finset.union_comm, ← Finset.insert_eq]
  have hMne : (fiveAsymMid A w).Nonempty :=
    Finset.card_pos.1 (by have := hm.middle_card; omega)
  have haM : OnSEC (fiveAsymMid A w) (antipode A q) :=
    fr_reloc_onSEC hrel (Finset.mem_singleton_self _)
  obtain ⟨hcB, hrB⟩ := ft_center_radius (T := B) hMne
    (by rw [← hBeq]; exact Finset.subset_union_left)
    (by
      intro t ht
      rw [← hBeq] at ht
      rcases Finset.mem_union.1 ht with h | h
      · exact (fc_ext_mem h).2
      · rw [Finset.mem_singleton.1 h]; exact haM)
  rw [hm.middle_center] at hcB
  rw [hm.middle_radius] at hrB
  have honB : ∀ x, OnSEC A x → OnSEC B x := by
    intro x hx
    unfold OnSEC at hx ⊢
    rw [hcB, hrB]
    exact hx
  have hAB : ∀ x y, Antipodal A x y → Antipodal B x y := by
    rintro x y ⟨h1, h2, h3⟩
    exact ⟨honB x h1, honB y h2, by rw [hcB]; exact h3⟩
  -- old pairs persist
  have hsub : antipodalPts A ⊆ antipodalPts B := by
    intro x hx
    obtain ⟨hxA, y, hyA, hxy⟩ := Finset.mem_filter.1 hx
    have hxw : x ≠ w := fun h => hwn (by rw [← h]; exact hx)
    have hyw : y ≠ w := by
      intro h
      apply hwn
      rw [← h]
      exact Finset.mem_filter.2 ⟨hyA, x, hxA, hxy.2.1, hxy.1, by rw [hxy.2.2, neg_neg]⟩
    have hxB : x ∈ B := by
      rw [hB]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxw, hxA⟩)
    have hyB : y ∈ B := by
      rw [hB]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hyw, hyA⟩)
    exact Finset.mem_filter.2 ⟨hxB, y, hyB, hAB x y hxy⟩
  -- `q` is newly paired
  have hqA : q ∈ A := Finset.mem_of_mem_erase hq
  have hqn : q ∉ antipodalPts A := by
    intro hqa
    obtain ⟨-, y, hyA, hqy⟩ := Finset.mem_filter.1 hqa
    have hy : y = antipode A q := by
      unfold antipode
      rw [hqy.2.2]
      abel
    by_cases hyw : y = w
    · apply hwn
      rw [← hyw]
      exact Finset.mem_filter.2 ⟨hyA, q, hqA, hqy.2.1, hqy.1, by rw [hqy.2.2, neg_neg]⟩
    · apply hnotE
      rw [← hy]
      exact Finset.mem_erase.2 ⟨hyw, hyA⟩
  have hqB : q ∈ antipodalPts B := by
    have hqB' : q ∈ B := by rw [hB]; exact Finset.mem_insert_of_mem hq
    have haB : antipode A q ∈ B := by rw [hB]; exact Finset.mem_insert_self _ _
    refine Finset.mem_filter.2 ⟨hqB', antipode A q, haB, honB q (hsec q hqA), ?_, ?_⟩
    · have h := haM
      unfold OnSEC at h ⊢
      rw [hm.middle_center, hm.middle_radius] at h
      rw [hcB, hrB]
      exact h
    · rw [hcB]
      unfold antipode
      abel
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨q, hqB, hqn⟩)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
