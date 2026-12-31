module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicJob
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupP4jJob

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-3 Bi-periodic completions, the job fixes the n/3 class on SEC

Source: [Flocchini2017Uniform] (arXiv version), Thm 5.2.29 p. 52, Obs. 4.1.19, Obs. 5.2.25 p. 50. Subtask of #1131 (Lemma 5.2.26, #1120, Thm 5.2.29).

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.29 p. 52, Obs. 4.1.19, Obs. 5.2.25 p. 50 | `pt3_job` | PROVED |

Proof: the cautious job is Move All to SEC (`M = selectC S`, for class 3 the pickClass of a
smallest analogy class with a point off SEC) or Move Walkers to SEC/3 (`M = stdWalker S`, taken
only when every internal point is a walker). Either way `M` is one analogy class (`pickClass_eq_empty_or_analogyClass`,
`pjc_walker`), so a class of size `n/3` is disjoint from `M` (size `2n/3`); a point of it off
SEC would either be a walker or make `M` not a smallest class with a point off SEC.
Helpers `p3j_job` (the two branches of `cautiousJob`) and `p3j_sel` are thin applications of `Shared/DupP4jJob`.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The moving set of a cautious job (thin application of `dup_p4j_job`). -/
theorem p3j_job {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    M = selectC S ∨ (M = stdWalker S ∧ intPts S ⊆ stdWalker S) := dup_p4j_job h

/-- For class 3, `selectC` is empty or a smallest analogy class with a point off SEC (thin application of `dup_p4j_sel`). -/
theorem p3j_sel {S : Finset P} (h3 : ucfClass S = 3) :
    selectC S = ∅ ∨ ∃ w ∈ S, (∀ z ∈ S, (∃ y ∈ analogyClass S z, ¬ OnSEC S y) →
      (analogyClass S w).card ≤ (analogyClass S z).card) ∧ selectC S = analogyClass S w :=
  dup_p4j_sel h3

/-- Period-3 case of the cautious job (Thm 5.2.29): for more than 5 points, not co-radial, class 3 and period 3, if the job moves a set `M` with `3 * |M| = 2 * |S|`, then `M ⊆ S` and every point whose analogy class has size `|S|/3` lies outside `M` and on the SEC. -/
theorem pt3_job {S M : Finset P} {dir : Bool} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3)
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hp : period S = 3) (hM : 3 * M.card = 2 * S.card) :
    M ⊆ S ∧ ∀ x ∈ S, 3 * (S.filter fun y => mu S y = mu S x).card = S.card →
      x ∉ M ∧ OnSEC S x := by
  have _hp := hp
  have hc : center S ∉ S := (pcd_job hjob).1
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
  have hA : ∃ w ∈ S, M = analogyClass S w ∧ ∀ x ∈ S, ¬ OnSEC S x →
      x ∈ M ∨ (analogyClass S w).card ≤ (analogyClass S x).card := by
    rcases p3j_job hjob with rfl | ⟨rfl, hsub⟩
    · rcases p3j_sel h3 with he | ⟨w, hw, hmin, he⟩
      · rw [he] at hMne; exact absurd hMne Finset.not_nonempty_empty
      · exact ⟨w, hw, he, fun x hx hxo =>
          Or.inr (hmin x hx ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩, hxo⟩)⟩
    · rcases pjc_walker hS hC hc with he | ⟨w, hw, he⟩
      · rw [he] at hMne; exact absurd hMne Finset.not_nonempty_empty
      · exact ⟨w, hw, he, fun x hx hxo => Or.inl (hsub (Finset.mem_filter.2 ⟨hx, hxo⟩))⟩
  obtain ⟨w, hw, hMw, hmin⟩ := hA
  refine ⟨by rw [hMw]; exact Finset.filter_subset _ _, fun x hx hcl => ?_⟩
  have hxc : 3 * (analogyClass S x).card = S.card := hcl
  have hxM : x ∉ M := by
    intro hxM
    rw [hMw] at hxM hM
    rw [fc_analogy_uniq S w x hxM] at hxc
    omega
  refine ⟨hxM, ?_⟩
  by_contra hxo
  rcases hmin x hx hxo with h | h
  · exact hxM h
  · rw [← hMw] at h
    omega

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
