module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiStillCount
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiStillRot
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiStillShift

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.2.20, the still points on the marked edges

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.20 pp. 46-47. Subtask of #1348.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.20 (one still point per marked edge; rotation by `8π/n` about the centre shifts them by two marked edges) | `dbc_still_rot` | PROVED (from #1804 `dbc_one_still`, #1805 `dbc_rot_still`, #1806 `dbc_shift`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Lemma 5.2.20, setup: in a non-companion Pre-regular completion of a Double-biangular set,
`4 ∣ n`, and each marked edge `2j + pm` holds a still point `s j`; `s (j + 2) - c` is `s j - c`
rotated counterclockwise by `8π/n` about `c = center S`. -/
theorem dbc_still_rot {S M T : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hH : ¬ IsHalfDisk S) (hMS : M ⊆ S)
    (hMc : ∃ z ∈ S, M = analogyClass S z) (hF : ∀ x ∈ S, x ∉ M → OnSEC S x)
    (hT : T ∈ pfsComp S M) (hcT : center T = center S) (hrT : radius T = radius S)
    {o : P} {ρ φ : ℝ} {pm : ℕ} (hms : IsMarkedSupporting T o ρ φ pm)
    (hnc : ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
      p ∈ supEdge o ρ φ T.card (2 * i + pm) → q ∈ supEdge o ρ φ T.card (2 * i + pm) → p = q) :
    4 ∣ T.card ∧ ∃ s : ℕ → P, ∀ j : ℕ, s j ∈ S ∧ s j ∉ M ∧
      s j ∈ supEdge o ρ φ T.card (2 * j + pm) ∧
      (s (j + 2)).ofLp 0 - (center S).ofLp 0 =
        Real.cos (8 * Real.pi / T.card) * ((s j).ofLp 0 - (center S).ofLp 0) -
          Real.sin (8 * Real.pi / T.card) * ((s j).ofLp 1 - (center S).ofLp 1) ∧
      (s (j + 2)).ofLp 1 - (center S).ofLp 1 =
        Real.sin (8 * Real.pi / T.card) * ((s j).ofLp 0 - (center S).ofLp 0) +
          Real.cos (8 * Real.pi / T.card) * ((s j).ofLp 1 - (center S).ofLp 1) := by
  have hcard : T.card = S.card := pfs_card hT
  obtain ⟨h4, hrot⟩ := dbc_rot_still h5 hC h2 hMS hMc hF
  choose s hsS hsM hsE using dbc_one_still h5 hC h2 hH hMS hMc hF hT hcT hrT hms hnc
  refine ⟨by rw [hcard]; exact h4, s, fun j => ⟨hsS j, hsM j, hsE j, ?_⟩⟩
  obtain ⟨y, hyS, hyM, hy0, hy1⟩ := hrot (s j) (hsS j) (hsM j)
  rw [← hcard] at hy0 hy1
  have hyE := dbc_shift h5 hC h2 hH hMS hMc hF hT hcT hrT hms hnc j (s j) y (hsS j) (hsM j)
    (hsE j) hyS hyM hy0 hy1
  have heq : y = s (j + 2) := hnc (j + 2) y (s (j + 2)) hyS (hsS (j + 2)) hyM (hsM (j + 2)) hyE
    (hsE (j + 2))
  rw [← heq]
  exact ⟨hy0, hy1⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
