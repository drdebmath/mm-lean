module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkShape
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkNext
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkLand

@[expose] public section

/-!
# Five robots in ASYNC: Bi walker exception satisfies the other pair

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_link_sym_bi_walker` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem five_link_sym_bi_walker {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hcase : FiveBiWalkerCase A) :
    (antipodalPts B).card = 2 ∧
      ∀ x ∈ B, Satisfied B x ↔ x ∉ antipodalPts B := by
  obtain ⟨hcB, hrB, hBeq⟩ := five_bi_walk_next h hvA hvB ht hfix hcase
  have hland := five_bi_walk_land_target h hvA hvB ht hfix hcase hcB hrB hBeq
  obtain ⟨hn, hval, hon, -, -⟩ := h
  obtain ⟨hcard, hdisj, hsatA, htargets⟩ := five_bi_walk_shape hn hval hon hvA hcase
  have hrA : 0 < radius A := ft_radius_pos hval
  have hrBpos : 0 < radius B := by rw [hrB]; exact hrA
  have hmemB : ∀ x, x ∈ B ↔ x ∈ A \ fiveWalker A ∨
      ∃ w ∈ fiveWalker A, target A w = x := by
    intro x
    rw [hBeq, Finset.mem_union, Finset.mem_image]
  have hantiB : ∀ x y, Antipodal B x y ↔ Antipodal A x y := by
    intro x y
    unfold Antipodal OnSEC
    rw [hcB, hrB]
  have hsym : ∀ {x y}, Antipodal A x y → Antipodal A y x := by
    rintro x y ⟨hx, hy, hxy⟩
    exact ⟨hy, hx, by rw [hxy, neg_neg]⟩
  have hremain : antipodalPts A ⊆ A \ fiveWalker A := by
    intro x hx
    exact Finset.mem_sdiff.2
      ⟨(Finset.mem_filter.1 hx).1, Finset.disjoint_left.1 hdisj hx⟩
  have hnoAnti : ∀ w ∈ fiveWalker A, ∀ y ∈ B, ¬ Antipodal A (target A w) y := by
    intro w hw y hy ha
    rcases (hmemB y).1 hy with hy | ⟨w', hw', rfl⟩
    · exact (htargets w hw).2.1 y hy ha.2.2
    · exact (htargets w hw).2.2 w' hw' ha.2.2
  have hPeq : antipodalPts B = antipodalPts A := by
    ext x
    simp only [antipodalPts, Finset.mem_filter, hantiB]
    constructor
    · rintro ⟨hxB, y, hyB, ha⟩
      rcases (hmemB x).1 hxB with hx | ⟨w, hw, rfl⟩
      · rcases (hmemB y).1 hyB with hy | ⟨w, hw, rfl⟩
        · exact ⟨(Finset.mem_sdiff.1 hx).1, y, (Finset.mem_sdiff.1 hy).1, ha⟩
        · exact (hnoAnti w hw x hxB (hsym ha)).elim
      · exact (hnoAnti w hw y hyB ha).elim
    · rintro ⟨hxA, y, hyA, ha⟩
      have hx : x ∈ antipodalPts A := Finset.mem_filter.2 ⟨hxA, y, hyA, ha⟩
      have hy : y ∈ antipodalPts A := Finset.mem_filter.2 ⟨hyA, x, hxA, hsym ha⟩
      exact ⟨(hmemB x).2 (Or.inl (hremain hx)), y,
        (hmemB y).2 (Or.inl (hremain hy)), ha⟩
  refine ⟨by rw [hPeq]; exact hcard, ?_⟩
  have hfootB : ∀ x, OnSEC A x → foot B x = x := by
    intro x hx
    have hx' : OnSEC B x := by
      unfold OnSEC
      rw [hcB, hrB]
      exact hx
    exact mlg_foot_self hrBpos hx'
  intro x hxB
  rw [hPeq]
  rcases (hmemB x).1 hxB with hx | ⟨w, hw, rfl⟩
  · have hxsec := hon x (Finset.mem_sdiff.1 hx).1
    rw [← hsatA x hx]
    unfold Satisfied
    rw [hfootB x hxsec, mlg_foot_self hrA hxsec, hfix x hx]
  · unfold Satisfied
    rw [hfootB _ (htargets w hw).1, hland w hw]
    refine iff_of_true rfl ?_
    intro hm
    obtain ⟨hmA, y, hyA, ha⟩ := Finset.mem_filter.1 hm
    have hy : y ∈ antipodalPts A := Finset.mem_filter.2 ⟨hyA, _, hmA, hsym ha⟩
    exact hnoAnti w hw y ((hmemB y).2 (Or.inl (hremain hy))) ha

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
