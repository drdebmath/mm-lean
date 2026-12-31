module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeCentre
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeEnd
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeSix
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeRest

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-3 Bi-periodic completions, Lemma 5.2.26

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.26 pp. 50-51 (Obs. 5.2.25, Lemma 5.2.24, Obs. 5.2.6, Lemma 5.2.7). Subtask of #1131 (Lemma 5.2.26, #1120, Thm 5.2.29).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.26 pp. 50-51 (Obs. 5.2.25, Lemma 5.2.24, Obs. 5.2.6, Lemma 5.2.7) | `pt3_core` | PROVED (every `n > 5`: `12 ∣ n` by `pt3_centre` + `pt3_end`, the other cases by `pt3_six`, `pt3_rest`; subtasks #1171-#1174 done, build sorry-free) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem pt3_core {S M T : Finset P} {g : P → P} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3) (hp : period S = 3)
    (hM : 3 * M.card = 2 * S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, 3 * (S.filter fun y => mu S y = mu S x).card = S.card →
      x ∉ M ∧ OnSEC S x)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S)
    (hcT : center T = center S) (hrT : radius T = radius S) (hCT : ¬ IsCoRadial T)
    (hα : ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x) :
    ¬ IsPreRegular T := by
  rintro ⟨-, o, ρ, φ, p, hsup⟩
  by_cases h12 : 12 ∣ S.card
  · exact pt3_end (pt3_centre h12 h5 hC h3 hp hM hMS hF hinj hT hfix hray hcT hrT hCT hα hsup) h5 hC h3 hp hM hMS hF hinj hT hfix hray hcT hrT hCT hα hsup
  · by_cases h6 : S.card = 6
    · exact pt3_six h6 h5 hC h3 hp hM hMS hF hinj hT hfix hray hcT hrT hCT hα hsup
    · exact pt3_rest h12 h6 h5 hC h3 hp hM hMS hF hinj hT hfix hray hcT hrT hCT hα hsup

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
