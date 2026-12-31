module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousSegments
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ReadyFinishedWaitingCommon
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFgRadialAlphaseq

@[expose] public section

/-!
# Entry facts of a cautious phase

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.1 angle sequences | `radial_alphaSeq` | PROVED |
| Flocchini2017Uniform, Props. 4.1.20, 4.1.22 | `ready_finished_waiting` | PROVED |
| Flocchini2017Uniform, §4.2.1, p. 35 | `selectC_subset` | PROVED (now in `Shared/Helpers05`) |
| Flocchini2017Uniform, §4.2.1, pp. 33–36 | `cautious_job_cases` | PROVED |

Proof notes. Radial motion keeps the arguments around the common centre, hence the clockwise
successors (`fc_next_eq`) and the angles (`InnerProductGeometry.angle_smul_left_of_pos`).
A Ready set whose internal points lie on their finish lines is the radial image of
`E(S) ∪ F` (`RulesOk.finish_corr`), whose finish points have equal angle sequences
(`RulesOk.finish_analogous`); so all internal points have one angle sequence (`ce_mu_eq`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Moving every point along its own ray from the common centre keeps the clockwise angle
sequences. -/
theorem radial_alphaSeq {I S : Finset P} {f : P → P} (hc : center S = center I)
    (hCI : ¬ IsCoRadial I) (hCS : ¬ IsCoRadial S) (h2 : 2 ≤ I.card)
    (himg : I.image f = S) (hinj : Set.InjOn f (I : Set P))
    (hray : ∀ x ∈ I, ∃ t : ℝ, 0 < t ∧ f x - center I = t • (x - center I)) :
    ∀ x ∈ I, alphaSeq S (f x) = alphaSeq I x :=
  dup_fg_radial_alphaSeq hc hCI hCS h2 himg hinj hray

/-- Radial images with the same centre have the same angle sequences `μ`. -/
theorem ce_mu_eq {S B : Finset P} {h : P → P} (hbij : Set.BijOn h (S : Set P) (B : Set P))
    (hc : center B = center S) (hCS : ¬ IsCoRadial S) (hCB : ¬ IsCoRadial B) (h2 : 2 ≤ S.card)
    (hray : ∀ x ∈ S, ∃ t : ℝ, 0 < t ∧ h x - center S = t • (x - center S)) :
    ∀ x ∈ S, mu B (h x) = mu S x :=
  rfw_mu_eq hbij hc hCS hCB h2 hray

/-- A Valid Ready set with no point strictly inside SED/3 and every internal point on its finish
line is Waiting. -/
theorem ready_finished_waiting {n : ℕ} {W : WalkerRule} {Fs : FinishRule} (hR : RulesOk W Fs n)
    {S : Finset P} (hcard : S.card = n) (hV : IsValid S) (hRd : IsReady S)
    (hno : ∀ x ∈ S, ¬ InInt3 S x) (hfin : ∀ x ∈ intPts S, OnFinishLine Fs S x) :
    IsWaiting S :=
  rfw_ready_finished_waiting hR hcard hV hRd hno hfin

/-- The two cautious branches: inward walkers of a Valid Waiting set holding every internal point,
or the selected class moving outward from a Valid Waiting set whose walkers miss an internal point
or from a set that is neither Ready nor Waiting. -/
theorem cautious_job_cases {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    (hR : RulesOk W Fs n) {S M : Finset P} {dir : Bool}
    (hcard : S.card = n) (hjob : cautiousJob W Fs S = some (dir, M)) :
    ¬ IsRegular S ∧ ¬ IsPreRegular S ∧ ¬ IsCentral S ∧ ¬ IsHalfDisk S ∧ ¬ IsCoRadial S ∧
      (∀ x ∈ S, ¬ InInt3 S x) ∧
      ((dir = false ∧ M = W S ∧ IsValid S ∧ IsWaiting S ∧ intPts S ⊆ W S) ∨
       (dir = true ∧ M = selectC S ∧
         ((IsValid S ∧ IsWaiting S ∧ ¬ intPts S ⊆ W S) ∨ (¬ IsReady S ∧ ¬ IsWaiting S)))) := by
  dsimp only [cautiousJob] at hjob
  by_cases hReg : IsRegular S
  · simp [hReg] at hjob
  simp only [hReg, ↓reduceIte] at hjob
  by_cases hPre : IsPreRegular S
  · simp [hPre] at hjob
  simp only [hPre, ↓reduceIte] at hjob
  by_cases hCen : IsCentral S
  · simp [hCen] at hjob
  simp only [hCen, ↓reduceIte] at hjob
  by_cases hHD : IsHalfDisk S
  · simp [hHD] at hjob
  simp only [hHD, ↓reduceIte] at hjob
  by_cases hCR : IsCoRadial S
  · simp [hCR] at hjob
  simp only [hCR, ↓reduceIte] at hjob
  refine ⟨hReg, hPre, hCen, hHD, hCR, ?_⟩
  by_cases hVR : IsValid S ∧ IsReady S
  · simp only [hVR, and_self, ↓reduceIte] at hjob
    by_cases hInt : ∃ x ∈ S, InInt3 S x
    · simp [hInt] at hjob
    simp only [hInt, ↓reduceIte] at hjob
    by_cases hOff : ∃ x ∈ intPts S, ¬ OnFinishLine Fs S x
    · simp [hOff] at hjob
    simp only [hOff, ↓reduceIte] at hjob
    have hno : ∀ x ∈ S, ¬ InInt3 S x := fun x hx h => hInt ⟨x, hx, h⟩
    have hW := ready_finished_waiting hR hcard hVR.1 hVR.2 hno
      (fun x hx => by by_contra h; exact hOff ⟨x, hx, h⟩)
    by_cases hsub : intPts S ⊆ W S
    · simp only [hsub, ↓reduceIte] at hjob
      cases hjob
      exact ⟨hno, Or.inl ⟨rfl, rfl, hVR.1, hW, hsub⟩⟩
    · simp only [hsub, ↓reduceIte] at hjob
      cases hjob
      exact ⟨hno, Or.inr ⟨rfl, rfl, Or.inl ⟨hVR.1, hW, hsub⟩⟩⟩
  simp only [hVR, ↓reduceIte] at hjob
  by_cases hVW : IsValid S ∧ IsWaiting S
  · simp only [hVW, and_self, ↓reduceIte] at hjob
    have hno : ∀ x ∈ S, ¬ InInt3 S x := hVW.2.1
    have hInt : ¬ ∃ x ∈ S, InInt3 S x := fun ⟨x, hx, h⟩ => hno x hx h
    by_cases hsub : intPts S ⊆ W S
    · simp only [hsub, ↓reduceIte] at hjob
      cases hjob
      exact ⟨hno, Or.inl ⟨rfl, rfl, hVW.1, hVW.2, hsub⟩⟩
    · simp only [hsub, hInt, ↓reduceIte] at hjob
      cases hjob
      exact ⟨hno, Or.inr ⟨rfl, rfl, Or.inl ⟨hVW.1, hVW.2, hsub⟩⟩⟩
  simp only [hVW, ↓reduceIte] at hjob
  by_cases hInt : ∃ x ∈ S, InInt3 S x
  · simp [hInt] at hjob
  simp only [hInt, ↓reduceIte] at hjob
  cases hjob
  have h5 : 5 ≤ S.card := by rw [hcard]; exact hn
  exact ⟨fun x hx h => hInt ⟨x, hx, h⟩, Or.inr ⟨rfl, rfl, Or.inr
    ⟨fun hRd => hVR ⟨⟨h5, hCR, hHD, Or.inl hRd⟩, hRd⟩,
      fun hWt => hVW ⟨⟨h5, hCR, hHD, Or.inr hWt⟩, hWt⟩⟩⟩⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
