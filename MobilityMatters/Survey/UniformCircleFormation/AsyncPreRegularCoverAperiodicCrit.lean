module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverAperiodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverAperiodicSix

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the Aperiodic critical rule (Lemma 5.2.31, Thm 5.2.32)

Source: [Flocchini2017Uniform] (arXiv version), §5.2 Lemmas 5.2.14, 5.2.23, 5.2.30, 5.2.31 and
Thm 5.2.32 pp. 53-56, §4.2.1 pp. 33-34, §5.1 pp. 37-40. Subtask of #1091 (#1068 D). The
finite-stops obligation of `ClassCover 4` is derived in `AsyncPreRegularCoverAperiodic` (through
`bi_finite_stops`) from the finite envelope stated here.

The rule is `Ck S = radialRule S ∪ C6 S`, a function of the current configuration: `radialRule`
(#1121) takes the Pre-regular radial completions of the selected cautious job when there are
finitely many (Thm 5.1.2), which is the case for n ≥ 7 (#1122, Thm 5.2.32); `C6` (#1123) is the
extra n = 6 rule of Lemma 5.2.31 for the companion continuum (Lemma 5.2.30). The envelope is
`radialRule (cfgAt r start) ∪ B6` (the completion set is constant along a cautious prefix); the
cover splits on finiteness of the completions at the start. Both directions (`dir = true`, Move
All to SEC; `dir = false`, Move Walkers to SEC/3) are handled uniformly.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31, Thm 5.2.32 | `exists_aperiodic_crit` | PROVED (from subtasks #1121 `radialRule_frame`, `radialCompletions_prefix`, `radialCompletions_step`; #1122 `aperiodic_completions_finite`; #1123 `exists_aperiodic_six_crit`, all proved, sorry-free) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem ap_card {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {s : ℕ} (h : Function.Injective (r.posAt s)) : (cfgAt r s).card = n := by
  unfold cfgAt
  rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]

theorem ap_rule_inf {S M : Finset P} {dir : Bool}
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (h : ¬ (radialCompletions S M).Finite) : radialRule S = ∅ := by
  unfold radialRule
  rw [hjob]
  exact dite_eq_right h

theorem ap_rule_mem {S M T : Finset P} {dir : Bool}
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hT : T ∈ radialCompletions S M) (h : (radialCompletions S M).Finite) :
    T ⊆ radialRule S := by
  unfold radialRule
  rw [hjob]
  simp only [dite_eq_left h]
  exact Finset.le_sup (f := id) (h.mem_toFinset.2 hT)

/-- Lemma 5.2.31 (n = 6) and Thm 5.2.32 (n ≥ 8): an Aperiodic critical rule, equivariant, whose
values along one cautious move from a frozen start of class 4 stay in one finite set, and which
covers every Pre-regular configuration formed by the move. -/
theorem exists_aperiodic_crit : ∃ Ck : CritRule,
    (∀ (F : Frame) (S : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
      Ck (S.image F.toLocal) = (Ck S).image F.toLocal) ∧
    ∀ n, 5 < n → ∀ Cr : CritRule,
      (∀ S, ¬ IsCoRadial S → ucfClass S = 4 → Cr S = crHalf S ∪ Ck S) →
      ∀ {tg : View .none → P}, GenSpec tg stdWalker stdFinish Cr →
      ∀ (r : PlaneEventRun axes_async (localAlgo n tg)) {start : ℕ} {dir : Bool}
        {movers : Finset (Fin n)}, FrozenAt r start → ucfClass (cfgAt r start) = 4 →
        (∃ B : Finset P, ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
          (∀ s ≤ t, Function.Injective (r.posAt s)) → Ck (cfgAt r t) ⊆ B) ∧
        ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
          (∀ s ≤ t + 1, Function.Injective (r.posAt s)) →
          IsPreRegular (cfgAt r (t + 1)) →
          ∀ s, start ≤ s → s ≤ t → cfgAt r (t + 1) ⊆ Cr (cfgAt r s) := by
  obtain ⟨C6, hC6f, hC6⟩ := exists_aperiodic_six_crit
  refine ⟨fun S => radialRule S ∪ C6 S, ?_, ?_⟩
  · intro F S hC h4
    simp only [Finset.image_union, radialRule_frame F S hC, hC6f F S hC h4]
  intro n hn Cr hCr tg hG r start dir movers hF h4
  have hCr6 : ∀ (S : Finset P) (dir : Bool) (M : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
      cautiousJob stdWalker stdFinish S = some (dir, M) → ¬ (radialCompletions S M).Finite →
      Cr S = crHalf S ∪ C6 S := by
    intro S d M hC h4' hjob hinf
    rw [hCr S hC h4']
    show crHalf S ∪ (radialRule S ∪ C6 S) = _
    rw [ap_rule_inf hjob hinf, Finset.empty_union]
  obtain ⟨⟨B6, hB6⟩, hcov6⟩ := hC6 n hn Cr hCr6 hG r hF h4
  refine ⟨⟨radialRule (cfgAt r start) ∪ B6, ?_⟩, ?_⟩
  · intro t hP hI
    refine Finset.union_subset_union (le_of_eq ?_) (hB6 hP hI)
    have hj := (hP.2 t hP.1 le_rfl).1
    have hj0 := (hP.2 start le_rfl hP.1).1
    unfold radialRule
    rw [hj, hj0]
    simp only [radialCompletions_prefix hP hI hP.1 le_rfl]
  · intro t hP hI hR s h1 h2
    have hIt : ∀ s ≤ t, Function.Injective (r.posAt s) := fun s hs => hI s (hs.trans t.le_succ)
    have hj := (hP.2 s h1 h2).1
    have hCs : ¬ IsCoRadial (cfgAt r s) := (pcd_job hj).2
    have h4s : ucfClass (cfgAt r s) = 4 := (ucfClass_prefix hP hIt h1 h2).trans h4
    have hEq := radialCompletions_prefix hP hIt h1 h2
    by_cases hfin : (radialCompletions (cfgAt r start) (movers.image (r.posAt start))).Finite
    · rw [hCr _ hCs h4s]
      show _ ⊆ crHalf _ ∪ (radialRule _ ∪ C6 _)
      refine Finset.subset_union_right.trans' (Finset.subset_union_left.trans' ?_)
      refine ap_rule_mem hj (radialCompletions_step hn hG r hF hP hI hR h1 h2) ?_
      rw [hEq]; exact hfin
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h6 | h6
      · exact hcov6 h6.symm hfin hP hI hR s h1 h2
      · exfalso
        have hj0 := (hP.2 start le_rfl hP.1).1
        have hcard := ap_card r (hI start (hP.1.trans t.le_succ))
        exact hfin (aperiodic_completions_finite (by omega) (pcd_job hj0).2 h4 hj0)


end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
