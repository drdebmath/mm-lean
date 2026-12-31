module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiStillRot
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiAdj

@[expose] public section

/-!
# Uniform circle formation in ASYNC: n = 8 Double-biangular, the still class (Lemma 5.2.21)

Source: [Flocchini2017Uniform] (arXiv version), §4.1 (Double-biangular: period 4, two analogy
classes), Lemma 5.2.21 pp. 48-49 (n = 8: the class c, d, g, h on SEC is centrally symmetric).
Subtask of #1345 (#1282).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 (n = 8, period 4: an analogy class has at most 4 points) | `d8s_class_le` | PROVED |
| §4.1 / Lemma 5.2.21 (n = 8: the other class has 4 points, symmetric about the centre) | `d8_still_symm` | PROVED |

Proof notes. Period 4 gives `α^(cwSeq x i) = α^(x).rotate i` with exactly four distinct shifts
(`p4e_rot`, `dba_rot_ne`); equal `μ` means equal or reversed `α` (`dba_mu`), so an analogy class
is contained in the points of index `0, 4, k, k + 4` (mod 8) from any of its points: at most 4.
Two classes cover the 8 points, so each has 4. The symmetry is `dbc_rot_still` (proved, uses
`hF`) with `8π/n = π`. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- For `n = 8` and period 4, an analogy class has at most four points. -/
theorem d8s_class_le {S : Finset P} (h8 : S.card = 8) (hC : ¬ IsCoRadial S)
    (hp : period S = 4) {u : P} (hu : u ∈ S) : (analogyClass S u).card ≤ 4 := by
  obtain ⟨A, hAdef⟩ : ∃ A, alphaSeq S u = A := ⟨_, rfl⟩
  obtain ⟨h4, h1, h2, h3⟩ := p4e_rot hC hp hu
  rw [hAdef] at h4 h1 h2 h3
  have hal : ∀ a, alphaSeq S (cwSeq S u a) = A.rotate a := fun a => by
    rw [p4s_alpha_rot hC hu, hAdef]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ i, A.rotate i = A.reverse → i % 4 = k % 4 := by
    by_cases hex : ∃ a, A.rotate a = A.reverse
    · obtain ⟨a0, ha0⟩ := hex
      exact ⟨a0, fun i hi => dba_rot_ne h4 h1 h2 h3 (hi.trans ha0.symm)⟩
    · exact ⟨0, fun i hi => (hex ⟨i, hi⟩).elim⟩
  have hsub : analogyClass S u ⊆
      ({0, 4, k % 4, k % 4 + 4} : Finset ℕ).image (cwSeq S u) := by
    intro y hy
    obtain ⟨hyS, hmu⟩ := Finset.mem_filter.1 hy
    obtain ⟨i, hi, rfl⟩ := p4s_seq_surj hC hu hyS
    rw [h8] at hi
    refine Finset.mem_image.2 ⟨i, ?_, rfl⟩
    unfold mu betaSeq at hmu
    rw [hal, hAdef] at hmu
    have hmu' : min (A.rotate i) (A.rotate i).reverse = min (A.rotate 0) (A.rotate 0).reverse := by
      rw [List.rotate_zero]; exact hmu
    rcases dba_mu hmu' with e | e
    · have := dba_rot_ne h4 h1 h2 h3 e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · rw [List.rotate_zero] at e
      have := hk i e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  refine (Finset.card_insert_le _ _).trans ?_
  have := (Finset.card_insert_le 4 ({k % 4, k % 4 + 4} : Finset ℕ)).trans
    (Nat.add_le_add_right ((Finset.card_insert_le (k % 4) {k % 4 + 4}).trans
      (by rw [Finset.card_singleton])) 1)
  omega

/-- For `n = 8` Double-biangular `S` and an analogy class `M` whose complement lies on `SEC`,
the complement `S \ M` has four points and is symmetric about the centre of `SED(S)`. -/
theorem d8_still_symm {S M : Finset P} (h8 : S.card = 8) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hMS : M ⊆ S) (hMc : ∃ z ∈ S, M = analogyClass S z)
    (hF : ∀ x ∈ S, x ∉ M → OnSEC S x) :
    (S \ M).card = 4 ∧ ∀ x ∈ S, x ∉ M →
      center S - (x - center S) ∈ S ∧ center S - (x - center S) ∉ M := by
  have hD : IsDoubleBiangular S := by
    unfold ucfClass at h2
    split_ifs at h2 <;> first | assumption | omega
  obtain ⟨-, hp, hnc⟩ := hD
  obtain ⟨-, hrot⟩ := dbc_rot_still (by omega) hC h2 hMS hMc hF
  refine ⟨?_, fun x hx hxM => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hMc
    have hM4 := d8s_class_le h8 hC hp hz
    have hsd := Finset.card_sdiff_add_card_eq_card hMS
    have hR4 : (S \ analogyClass S z).card ≤ 4 := by
      rcases (S \ analogyClass S z).eq_empty_or_nonempty with he | ⟨w, hw⟩
      · rw [he, Finset.card_empty]; omega
      obtain ⟨hwS, hwM⟩ := Finset.mem_sdiff.1 hw
      have hwz : mu S w ≠ mu S z := fun e => hwM (Finset.mem_filter.2 ⟨hwS, e⟩)
      refine (Finset.card_le_card (fun y hy => ?_)).trans (d8s_class_le h8 hC hp hwS)
      obtain ⟨hyS, hyM⟩ := Finset.mem_sdiff.1 hy
      have hyz : mu S y ≠ mu S z := fun e => hyM (Finset.mem_filter.2 ⟨hyS, e⟩)
      refine Finset.mem_filter.2 ⟨hyS, ?_⟩
      by_contra hyw
      have hsub : ({mu S y, mu S w, mu S z} : Finset (List ℝ)) ⊆ S.image (mu S) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ ‹_›
      have hc3 : ({mu S y, mu S w, mu S z} : Finset (List ℝ)).card = 3 :=
        Finset.card_eq_three.2 ⟨_, _, _, hyw, hyz, hwz, rfl⟩
      have hle := Finset.card_le_card hsub
      unfold numClasses at hnc
      omega
    omega
  · obtain ⟨y, hyS, hyM, e0, e1⟩ := hrot x hx hxM
    have hpi : 8 * Real.pi / (S.card : ℝ) = Real.pi := by
      rw [h8]; push_cast; ring
    rw [hpi, Real.cos_pi, Real.sin_pi] at e0 e1
    have hy : y = center S - (x - center S) := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply]; linarith
      · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply]; linarith
    exact hy ▸ ⟨hyS, hyM⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
