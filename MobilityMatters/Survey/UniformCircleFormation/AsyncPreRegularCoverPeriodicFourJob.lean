module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicJob
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupP4jJob

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-4 Bi-periodic completions, the job fixes the n/4 classes on SEC

Source: [Flocchini2017Uniform] (arXiv version), Thm 5.2.29 p. 52 (cases k = 4, a = 1 and a = 2), Obs. 4.1.19, Obs. 5.2.27 p. 51. Subtask of #1132 (Lemma 5.2.28, #1120, Thm 5.2.29).

Restubbed 24 Nov 2026 after #1147 found the old consequences too weak (they allowed a
Uni-periodic set with non-movers in a half-plane): the job also gives that `S` is Bi-periodic and
that `M` is one analogy class. Reason: with `ucfClass S = 3` (not Biangular, not
Double-biangular), `selectC S` is `pickClass`, an analogy class, and the walkers `W S` read on
the footprints are an analogy class (Obs. 4.1.19); in a Uni-periodic set of period 4 the analogy
classes are the strong classes, of size `n/4`, so `2 |M| = n` forces Bi-periodicity.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.29 p. 52, Obs. 4.1.19, Obs. 5.2.27 p. 51 | `pt4_job` | PROVED |

Proof: the cautious job is Move All to SEC (`M = selectC S`, for class 3 the pickClass of a
smallest analogy class with a point off SEC) or Move Walkers to SEC/3 (`M = stdWalker S`, taken
only when every internal point is a walker); either way `M` is one analogy class
(`pickClass_eq_empty_or_analogyClass`, `pjc_walker` of #1129). The strong classes have size `n/4` (`pjc_card_mul`), so
`M` (size `n/2`) is two strong classes with mutually reversed angle sequences; the reverse of
every clockwise sequence is then a clockwise sequence (`p4j_rev_mem`), so `alphaMin = betaMin`
(`p4j_biperiodic`). A class disjoint from `M` of size `n/2` would leave exactly two analogy
classes, i.e. a Double-biangular set (excluded by `ucfClass S = 3`); so it has size `n/4`, and a
point of it off SEC would be a walker or make `M` not a smallest class with a point off SEC.
Helpers `p4j_*` (thin applications of `Shared/DupP4jJob`). Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The moving set of a cautious job (thin application of `dup_p4j_job`). -/
theorem p4j_job {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    M = selectC S ∨ (M = stdWalker S ∧ intPts S ⊆ stdWalker S) := dup_p4j_job h

/-- For class 3, `selectC` is empty or a smallest analogy class with a point off SEC (thin application of `dup_p4j_sel`). -/
theorem p4j_sel {S : Finset P} (h3 : ucfClass S = 3) :
    selectC S = ∅ ∨ ∃ w ∈ S, (∀ z ∈ S, (∃ y ∈ analogyClass S z, ¬ OnSEC S y) →
      (analogyClass S w).card ≤ (analogyClass S z).card) ∧ selectC S = analogyClass S w :=
  dup_p4j_sel h3

/-- If one clockwise sequence is the reverse of another, the reverse of every clockwise
sequence is a clockwise sequence. -/
theorem p4j_rev_mem {S : Finset P} (hC : ¬ IsCoRadial S) {w z : P} (hw : w ∈ S) (hz : z ∈ S)
    (hwz : alphaSeq S z = (alphaSeq S w).reverse) {y : P} (hy : y ∈ S) :
    ∃ y' ∈ S, alphaSeq S y' = (alphaSeq S y).reverse := by
  obtain ⟨i, -, rfl⟩ := osc_seq_surj hC hw hy
  rw [osc_alpha_rot hC hw, List.reverse_rotate, ← hwz]
  exact ⟨_, fc_seq_mem hz _, osc_alpha_rot hC hz _⟩

/-- A reversed pair of clockwise sequences makes the smallest clockwise and counterclockwise
sequences equal. -/
theorem p4j_biperiodic {S : Finset P} (hC : ¬ IsCoRadial S) {w z : P} (hw : w ∈ S) (hz : z ∈ S)
    (hwz : alphaSeq S z = (alphaSeq S w).reverse) : alphaMin S = betaMin S := by
  have himg : S.image (betaSeq S) = S.image (alphaSeq S) := by
    ext L
    simp only [Finset.mem_image, betaSeq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨y', hy', h⟩ := p4j_rev_mem hC hw hz hwz hy
      exact ⟨y', hy', h⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨y', hy', h⟩ := p4j_rev_mem hC hw hz hwz hy
      exact ⟨y', hy', by rw [h, List.reverse_reverse]⟩
  have hS : S.Nonempty := ⟨w, hw⟩
  unfold alphaMin betaMin
  rw [dite_eq_left hS, dite_eq_left hS]
  exact fc_min'_congr himg.symm _ _

/-- Period-4 job (Thm 5.2.29, cases k = 4, a = 1, 2). Assume more than 5 points, not co-radial, `ucfClass S = 3`, a cautious job `(dir, M)`, `period S = 4` and `2 |M| = |S|`. Then `M ⊆ S`; every point outside `M` is on SEC and its class has size `|S|/4`; `S` is Bi-periodic; and `M` is one analogy class. -/
theorem pt4_job {S M : Finset P} {dir : Bool} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3)
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hp : period S = 4) (hM : 2 * M.card = S.card) :
    M ⊆ S ∧ (∀ x ∈ S, x ∉ M →
      OnSEC S x ∧ 4 * (S.filter fun y => mu S y = mu S x).card = S.card) ∧
    IsBiPeriodic S ∧ ∃ z ∈ S, M = analogyClass S z := by
  have hc : center S ∉ S := (pcd_job hjob).1
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
  have hA : ∃ w ∈ S, M = analogyClass S w ∧ ∀ x ∈ S, ¬ OnSEC S x →
      x ∈ M ∨ (analogyClass S w).card ≤ (analogyClass S x).card := by
    rcases p4j_job hjob with rfl | ⟨rfl, hsub⟩
    · rcases p4j_sel h3 with he | ⟨w, hw, hmin, he⟩
      · rw [he] at hMne; exact absurd hMne Finset.not_nonempty_empty
      · exact ⟨w, hw, he, fun x hx hxo =>
          Or.inr (hmin x hx ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩, hxo⟩)⟩
    · rcases pjc_walker hS hC hc with he | ⟨w, hw, he⟩
      · rw [he] at hMne; exact absurd hMne Finset.not_nonempty_empty
      · exact ⟨w, hw, he, fun x hx hxo => Or.inl (hsub (Finset.mem_filter.2 ⟨hx, hxo⟩))⟩
  obtain ⟨w, hw, hMw, hmin⟩ := hA
  have hcard : S.card = 4 * (strongClass S w).card := by
    rw [← hp]; exact pjc_card_mul hC hw
  have hAw : (analogyClass S w).card = 2 * (strongClass S w).card := by
    rw [← hMw]; omega
  -- `M` is two strong classes with reversed sequences
  obtain ⟨z, hz, hzw⟩ : ∃ z ∈ S, alphaSeq S z = (alphaSeq S w).reverse := by
    by_contra hno
    push Not at hno
    have hsub : analogyClass S w ⊆ strongClass S w := by
      intro y hy
      obtain ⟨hyS, hyw⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨hyS, ?_⟩
      rcases osc_alpha_cases hyw.symm with h | h
      · exact h
      · exact absurd h (hno y hyS)
    have := Finset.card_le_card hsub
    omega
  have hP : IsPeriodic S := by
    unfold ucfClass at h3
    split_ifs at h3 <;> omega
  have hBi : IsBiPeriodic S := ⟨hP, p4j_biperiodic hC hw hz hzw⟩
  refine ⟨by rw [hMw]; exact Finset.filter_subset _ _, fun x hx hxM => ?_, hBi, w, hw, hMw⟩
  have hxw : mu S x ≠ mu S w := fun h => hxM (by rw [hMw]; exact Finset.mem_filter.2 ⟨hx, h⟩)
  have hscx : (strongClass S x).card = (strongClass S w).card := pjc_sc_card hC hw hx
  have hAx : (analogyClass S x).card = (strongClass S w).card := by
    rcases pjc_analogy_card hC hx with h | h
    · rw [h, hscx]
    · exfalso
      have hdisj : Disjoint (analogyClass S w) (analogyClass S x) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact hxw ((Finset.mem_filter.1 hy2).2.symm.trans (Finset.mem_filter.1 hy1).2)
      have hU : analogyClass S w ∪ analogyClass S x = S := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        · rw [Finset.card_union_of_disjoint hdisj, hAw, h, hscx]; omega
      have hnum : numClasses S = 2 := by
        unfold numClasses
        have e : S.image (mu S) = {mu S w, mu S x} := by
          ext L
          simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨y, hy, rfl⟩
            rw [← hU] at hy
            rcases Finset.mem_union.1 hy with hy | hy
            · exact Or.inl (Finset.mem_filter.1 hy).2
            · exact Or.inr (Finset.mem_filter.1 hy).2
          · rintro (rfl | rfl)
            · exact ⟨w, hw, rfl⟩
            · exact ⟨x, hx, rfl⟩
        rw [e, Finset.card_pair (Ne.symm hxw)]
      have hD : IsDoubleBiangular S := ⟨hBi, hp, hnum⟩
      simp [ucfClass, IsEquiangular, IsBiangular, hp, hD] at h3
  refine ⟨?_, show 4 * (analogyClass S x).card = S.card by rw [hAx, hcard]⟩
  by_contra hxo
  rcases hmin x hx hxo with h | h
  · exact hxM h
  · rw [hAx, hAw] at h
    omega

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
