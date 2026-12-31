module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeCentreStruct
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeCentreGeom

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-3 completions, polygon centre equals SED centre (12 | n)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.24 p. 50 (Lemma 5.2.7). Subtask of #1145 (`pt3_core`, Lemma 5.2.26).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.24 p. 50 (Lemma 5.2.7) | `pt3_centre` | PROVED (for `12 ∣ n`, the case the task states; `pt3c_geom` of `pt3c_struct`, subtasks #1207-#1210) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem pt3_centre {S M T : Finset P} {g : P → P} {o : P} {ρ φ : ℝ} {p : ℕ} (h12 : 12 ∣ S.card) (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3) (hp : period S = 3)
    (hM : 3 * M.card = 2 * S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, 3 * (S.filter fun y => mu S y = mu S x).card = S.card →
      x ∉ M ∧ OnSEC S x)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S)
    (hcT : center T = center S) (hrT : radius T = radius S) (hCT : ¬ IsCoRadial T)
    (hα : ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x)
    (hsup : IsMarkedSupporting T o ρ φ p) :
    o = center S := by
  have _h1 := h3
  have _h2 := hcT
  have _h3 := hrT
  have _h4 := hCT
  have _h5 := hα
  obtain ⟨m, θ, hm, hm4, hTc, hR, hV, hY⟩ :=
    pt3c_struct h12 h5 hC hp hM hMS hF hinj hT hfix hray
  exact pt3c_geom hm hm4 hTc hR hV hY hsup

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
