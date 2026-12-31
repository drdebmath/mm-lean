module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverAperiodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverNonCompanion
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixLaggardRun
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixLaggardAnchor

@[expose] public section

/-!
# Uniform circle formation in ASYNC: finite envelope of `sixLaggard` along a cautious move

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1134 (envelope of `sixRule`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31 invariant: finitely many laggard completions along the move | `sixLaggard_envelope` | PROVED (from `sixLaggard_run_anchor` #1141 via #1149, `sixCompanion_anchor_finite` #1142 and `sixNonCompanion_finite` #1138, all done; build sorry-free) |
| Lemma 5.2.31, `n > 6` excluded by Aperiodic finiteness | `sixLaggard_card_six` (helper) | PROVED |

The envelope is the union of the non-companion completions of the start configuration and the
companion completions of the start configuration with an anchored moved point (a mover's start
position, or a mover's start ray at level `sixLow` / `sixHigh`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A cautious prefix with infinitely many completions at its end has `n = 6` (for `n > 6` the
Aperiodic completions are finite, Lemma 5.2.31 / `aperiodic_completions_finite`). -/
theorem sixLaggard_card_six {n : ℕ} (hn : 5 < n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (h4 : ucfClass (cfgAt r start) = 4)
    (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s))
    (hinf : ¬ (radialCompletions (cfgAt r t) (movers.image (r.posAt t))).Finite) : n = 6 := by
  have h4t : ucfClass (cfgAt r t) = 4 := by
    rw [ucfClass_prefix hP hI hP.1 le_rfl, h4]
  have hjob := (hP.2 t hP.1 le_rfl).1
  have hC := (pcd_job hjob).2
  have hc : (cfgAt r t).card = n := by
    simp [cfgAt, Finset.card_image_of_injective _ (hI t le_rfl)]
  by_contra hne
  exact hinf (aperiodic_completions_finite (by omega) hC h4t hjob)

theorem sixLaggard_envelope {n : ℕ} (hn : 5 < n) {Cr : CritRule}
    (hCr : ∀ (S : Finset P) (dir : Bool) (M : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
      cautiousJob stdWalker stdFinish S = some (dir, M) → ¬ (radialCompletions S M).Finite →
      Cr S = crHalf S ∪ sixRule S)
    {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start) (h4 : ucfClass (cfgAt r start) = 4) :
    ∃ B : Finset P, ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
      (∀ s ≤ t, Function.Injective (r.posAt s)) →
      ¬ (radialCompletions (cfgAt r t) (movers.image (r.posAt t))).Finite →
      sixFinSup (sixLaggard (cfgAt r t) (movers.image (r.posAt t)) dir) ⊆ B := by
  by_cases hex : ∃ t, CautiousPrefix stdWalker stdFinish r start t dir movers ∧
      (∀ s ≤ t, Function.Injective (r.posAt s)) ∧
      ¬ (radialCompletions (cfgAt r t) (movers.image (r.posAt t))).Finite
  swap
  · exact ⟨∅, fun hP hI hinf => absurd ⟨_, hP, hI, hinf⟩ hex⟩
  obtain ⟨t0, hP0, hI0, hinf0⟩ := hex
  have hn6 : n = 6 := sixLaggard_card_six hn r h4 hP0 hI0 hinf0
  subst hn6
  set S0 := cfgAt r start with hS0
  set M0 := movers.image (r.posAt start) with hM0
  have hjob : cautiousJob stdWalker stdFinish S0 = some (dir, M0) := (hP0.2 start le_rfl hP0.1).1
  have hC := (pcd_job hjob).2
  have hc : S0.card = 6 := by
    simp [hS0, cfgAt, Finset.card_image_of_injective _ (hI0 start hP0.1)]
  set c := center S0
  let A0 : Finset P := movers.image (r.posAt start) ∪
    movers.image (fun i => c + (sixLow S0 M0 / dist (r.posAt start i) c) • (r.posAt start i - c)) ∪
    movers.image (fun i => c + (sixHigh S0 M0 / dist (r.posAt start i) c) • (r.posAt start i - c))
  have hNC := sixNonCompanion_finite hc hC h4 hjob
  have hKC : {T | T ∈ sixCompanion S0 M0 ∧ ∃ q ∈ T \ (S0 \ M0), q ∈ A0}.Finite := by
    have : {T | T ∈ sixCompanion S0 M0 ∧ ∃ q ∈ T \ (S0 \ M0), q ∈ A0} ⊆
        ⋃ p ∈ (A0 : Set P), {T | T ∈ sixCompanion S0 M0 ∧ p ∈ T \ (S0 \ M0)} := by
      rintro T ⟨hT, q, hq, hqA⟩
      exact Set.mem_biUnion (x := q) hqA ⟨hT, hq⟩
    exact (Set.Finite.biUnion A0.finite_toSet fun p _ =>
      sixCompanion_anchor_finite hc hC h4 hjob p).subset this
  refine ⟨(hNC.toFinset ∪ hKC.toFinset).sup id, fun {t} hP hI hinf => ?_⟩
  unfold sixFinSup
  split_ifs with hfin
  · refine Finset.sup_le fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    have hmem : T ∈ hNC.toFinset ∪ hKC.toFinset := by
      rcases sixLaggard_run_anchor hCr hG r hF h4 hP hI hinf hT with h | ⟨h, q, hq, i, hi, hqi⟩
      · exact Finset.mem_union_left _ (hNC.mem_toFinset.2 h)
      · refine Finset.mem_union_right _ (hKC.mem_toFinset.2 ⟨h, q, hq, ?_⟩)
        rcases hqi with h1 | h1 | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, hi, h1.symm⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, hi, h1.symm⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, hi, h1.symm⟩)
    exact Finset.le_sup (f := id) hmem
  · exact Finset.empty_subset _

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
