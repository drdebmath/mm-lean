module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourCentre
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourEnd

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-4 Bi-periodic completions, Lemma 5.2.28

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.28 pp. 51-52 (Obs. 5.2.27, Lemma 5.2.24, Obs. 5.2.6, Lemma 5.2.7). Subtask of #1132 (Lemma 5.2.28, #1120, Thm 5.2.29).

Restubbed 24 Nov 2026 (with #1146/#1147): added the hypotheses `IsBiPeriodic S` and that `M` is
one analogy class (Obs. 5.2.27: `M` is the Biangular class of `n/2` points, the non-movers the two
Equiangular classes of `n/4` points on `SEC`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.28 pp. 51-52 (Obs. 5.2.27, Lemma 5.2.24, Obs. 5.2.6, Lemma 5.2.7) | `pt4_core` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem pt4_core {S M T : Finset P} {g : P → P} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3) (hp : period S = 4)
    (hM : 2 * M.card = S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, x ∉ M →
      OnSEC S x ∧ 4 * (S.filter fun y => mu S y = mu S x).card = S.card)
    (hB : IsBiPeriodic S) (hMc : ∃ z ∈ S, M = analogyClass S z)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S)
    (hcT : center T = center S) (hrT : radius T = radius S) (hCT : ¬ IsCoRadial T)
    (hα : ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x) :
    ¬ IsPreRegular T := by
  rintro ⟨-, o, ρ, φ, p, hsup⟩
  exact pt4_end (pt4_centre h5 hC h3 hp hM hMS hF hB hMc hinj hT hfix hray hcT hrT hCT hα hsup)
    h5 hC h3 hp hM hMS hF hB hMc hinj hT hfix hray hcT hrT hCT hα hsup

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
