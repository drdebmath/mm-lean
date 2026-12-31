module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousEntry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautiousEnd
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseMoveAllStart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseMoveAllStep

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Move All to SEC keeps the footprint set (Lemma 5.3.9)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.9 pp. 64-65 and the second paragraph of
the proof of Lemma 5.3.13 p. 70 (the non-walkers move radially to `SEC`, so the footprint set is
unchanged). Subtask of #974 (part C2 of #964). The statement is `waiting_moves_all` (#1225,
`AsyncCirclePhaseMoveAll`) with the footprint set added to the Valid-and-Waiting outcome; #1225
follows from it by dropping that conjunct once it carries the same fourth outcome.

Flocchini2017Uniform Lemma 5.3.9 proof, pp. 64-65, omits the Biangular partial move; the formal
statement adds this outcome (fourth disjunct: a frozen Valid Ready configuration with some internal
robot off its finish line, the same footprint set, and `E` grown by the moved robots `M`; coordinator
ruling of 25 Nov 2026, option (b)).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.9, radial moves keep `F(R)` | `waiting_moves_all_foot` | PROVED (from #1653, #1654, #1655) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The outcomes of Move All to SEC from `S`, read at the later configuration `T`. -/
def WalkAllOut (Fs : FinishRule) (S T : Finset P) : Prop :=
  IsRegular T ∨ IsPreRegular T ∨
    (IsValid T ∧ IsWaiting T ∧ ¬ IsCentral T ∧ (∀ x ∈ T, OnSEC T x) ∧ footSet T = footSet S) ∨
    (IsValid T ∧ IsReady T ∧ ¬ IsCentral T ∧
      (∃ x ∈ intPts T, ¬ OnFinishLine Fs T x) ∧
      footSet T = footSet S ∧
      ∃ M ⊆ intPts S, M.Nonempty ∧
        extPts T = extPts S ∪ M.image (foot S) ∧
        intPts T = intPts S \ M)

private theorem walkAll_foot_eq {S T : Finset P} (hc : center T = center S)
    (hr : radius T = radius S) : foot T = foot S := by
  funext x
  simp only [foot, hc, hr]

/-- Outcomes after an intermediate class move compose with that move. -/
private theorem walkAll_chain {Fs : FinishRule} {S S1 T : Finset P}
    (hc : center S1 = center S) (hr : radius S1 = radius S) (hf : footSet S1 = footSet S)
    (M : Finset P) (hM : M ⊆ intPts S) (hMne : M.Nonempty)
    (hE : extPts S1 = extPts S ∪ M.image (foot S)) (hInt : intPts S1 = intPts S \ M)
    (h : WalkAllOut Fs S1 T) : WalkAllOut Fs S T := by
  rcases h with h | h | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e, M', hM', hM'ne, hE', hI'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, c, d, e.trans hf⟩))
  · obtain ⟨m, hm⟩ := hMne
    refine Or.inr (Or.inr (Or.inr ⟨a, b, c, d, e.trans hf, M ∪ M', ?_,
      ⟨m, Finset.mem_union_left _ hm⟩, ?_, ?_⟩))
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hM hx
      · have hx1 := hM' hx
        rw [hInt] at hx1
        exact (Finset.mem_sdiff.mp hx1).1
    · rw [hE', hE, walkAll_foot_eq hc hr, Finset.image_union, Finset.union_assoc]
    · rw [hI', hInt]
      exact sdiff_sdiff_left

/-- The iteration of Move All to SEC, by strong induction on the number of internal robots. -/
private theorem walkAll_iter {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) :
    ∀ k s, (intPts (cfgAt r s)).card = k → FrozenAt r s →
      cautiousJob W Fs (cfgAt r s) = some (true, selectC (cfgAt r s)) →
      (intPts (cfgAt r s) ∩ selectC (cfgAt r s)).Nonempty →
      (intPts (cfgAt r s) ⊆ selectC (cfgAt r s) ∨ numClasses (footSet (cfgAt r s)) = 1) →
      ∃ t', s ≤ t' ∧ FrozenAt r t' ∧ WalkAllOut Fs (cfgAt r s) (cfgAt r t') := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk hz hjob hne hgap
  have hcard (u : ℕ) : (cfgAt r u).card = n := by
    simp [cfgAt, Finset.card_image_of_injective _ (hI u)]
  generalize hS : cfgAt r s = S at hk hjob hne hgap ⊢
  let movers : Finset (Fin n) := Finset.univ.filter fun i => r.posAt s i ∈ selectC S
  have hmv : movers.image (r.posAt s) = selectC S := by
    ext x
    simp only [movers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      have hxS := selectC_subset S hx
      rw [← hS] at hxS
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxS
      exact ⟨i, hx, rfl⟩
  have hjob' : cautiousJob W Fs (cfgAt r s) = some (true, movers.image (r.posAt s)) := by
    rw [hmv, hS]
    exact hjob
  obtain ⟨t1, hst1, hz1, hout1⟩ :=
    cautious_phase_end hn hR hC hT r hI hF hz (dir := true) (movers := movers) hjob'
  rcases hout1 with hpre | hpos
  · exact ⟨t1, hst1, hz1, Or.inr (Or.inl hpre)⟩
  have hcfg : cfgAt r t1 = (S \ selectC S) ∪ (selectC S).image (foot S) := by
    ext x
    change x ∈ Finset.univ.image (r.posAt t1) ↔ _
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : r.posAt s i ∈ selectC S
      · have hm : i ∈ movers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [hpos i]
        simp only [hm, ↓reduceIte, hS]
        exact Or.inr ⟨_, hi, rfl⟩
      · have hm : i ∉ movers := fun h => hi (Finset.mem_filter.mp h).2
        rw [hpos i]
        simp only [hm, ↓reduceIte]
        refine Or.inl ⟨?_, hi⟩
        rw [← hS]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · rintro (⟨hx, hxC⟩ | ⟨y, hy, rfl⟩)
      · rw [← hS] at hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        have hm : i ∉ movers := fun h => hxC (Finset.mem_filter.mp h).2
        exact ⟨i, by rw [hpos i]; simp only [hm, ↓reduceIte]⟩
      · have hyS := selectC_subset S hy
        rw [← hS] at hyS
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hyS
        have hm : i ∈ movers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        exact ⟨i, by rw [hpos i]; simp only [hm, ↓reduceIte, hS]⟩
  have hcardS : S.card = n := by
    rw [← hS]
    exact hcard s
  have hG := moveAll_step_geometry hn hR hcardS hjob hgap
  simp only [← hcfg] at hG
  obtain ⟨_, hc1, hr1, hf1, hnc1, hE1, hI1, hcls⟩ := hG
  have hM : intPts S ∩ selectC S ⊆ intPts S := fun x hx => (Finset.mem_inter.mp hx).1
  have hInt' : intPts (cfgAt r t1) = intPts S \ (intPts S ∩ selectC S) := by
    rw [hI1, Finset.sdiff_inter_self_left]
  rcases hcls with h | h | ⟨hv, hw, hall⟩ | ⟨hv, hrd, hoff⟩ | ⟨hjob1, hne1, hcl1⟩
  · exact ⟨t1, hst1, hz1, Or.inl h⟩
  · exact ⟨t1, hst1, hz1, Or.inr (Or.inl h)⟩
  · exact ⟨t1, hst1, hz1, Or.inr (Or.inr (Or.inl ⟨hv, hw, hnc1, hall, hf1⟩))⟩
  · exact ⟨t1, hst1, hz1,
      Or.inr (Or.inr (Or.inr ⟨hv, hrd, hnc1, hoff, hf1, _, hM, hne, hE1, hInt'⟩))⟩
  · have hlt : (intPts (cfgAt r t1)).card < k := by
      rw [← hk, hInt']
      obtain ⟨m, hm⟩ := hne
      apply Finset.card_lt_card
      exact (Finset.ssubset_iff_of_subset (fun x hx => (Finset.mem_sdiff.mp hx).1)).mpr
        ⟨m, (Finset.mem_inter.mp hm).1, fun h => (Finset.mem_sdiff.mp h).2 hm⟩
    obtain ⟨t', ht1', hz', hout⟩ := ih _ hlt t1 rfl hz1 hjob1 hne1 (Or.inr hcl1)
    exact ⟨t', hst1.trans ht1', hz', walkAll_chain hc1 hr1 hf1 _ hM hne hE1 hInt' hout⟩

/-- Lemma 5.3.9 with footprints: frozen in a Valid and Waiting configuration (internal robots on
their finish lines if it is also Ready) in which some internal robot is not a walker, a fair
collision-free run freezes later either Regular or Pre-regular, or Valid and Waiting, not Central,
with every robot on `SEC` and the same footprint set (all moves of Move All to SEC are radial and
keep `SED`); or, after a Biangular partial move, frozen Valid and Ready, not Central, with some
internal robot off its finish line, the same footprint set, and the moved robots `M` added to the
external points at their feet. -/
theorem waiting_moves_all_foot {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hz : FrozenAt r t)
    (hV : IsValid (cfgAt r t)) (hW : IsWaiting (cfgAt r t))
    (hFL : IsReady (cfgAt r t) → ∀ x ∈ intPts (cfgAt r t), OnFinishLine Fs (cfgAt r t) x)
    (hsub : ¬ intPts (cfgAt r t) ⊆ W (cfgAt r t))
    (hNR : ¬ IsRegular (cfgAt r t)) (hNP : ¬ IsPreRegular (cfgAt r t))
    (hNC : ¬ IsCentral (cfgAt r t)) :
    ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (IsRegular (cfgAt r t') ∨ IsPreRegular (cfgAt r t') ∨
      (IsValid (cfgAt r t') ∧ IsWaiting (cfgAt r t') ∧ ¬ IsCentral (cfgAt r t') ∧
        (∀ x ∈ cfgAt r t', OnSEC (cfgAt r t') x) ∧
        footSet (cfgAt r t') = footSet (cfgAt r t)) ∨
      (IsValid (cfgAt r t') ∧ IsReady (cfgAt r t') ∧ ¬ IsCentral (cfgAt r t') ∧
        (∃ x ∈ intPts (cfgAt r t'), ¬ OnFinishLine Fs (cfgAt r t') x) ∧
        footSet (cfgAt r t') = footSet (cfgAt r t) ∧
        ∃ M ⊆ intPts (cfgAt r t), M.Nonempty ∧
          extPts (cfgAt r t') = extPts (cfgAt r t) ∪ M.image (foot (cfgAt r t)) ∧
          intPts (cfgAt r t') = intPts (cfgAt r t) \ M)) := by
  -- `h0` and `hG` belong to the fixed statement; this route does not use them.
  have _ := h0
  have _ := hG
  have hcard : (cfgAt r t).card = n := by
    simp [cfgAt, Finset.card_image_of_injective _ (hI t)]
  obtain ⟨hjob, hne, hgap⟩ := moveAll_start_job hn hR hcard hV hW hFL hsub hNR hNP hNC
  exact walkAll_iter hn hR hC hT r hI hF _ t rfl hz hjob hne hgap

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
