module

public import MobilityMatters.Survey.Separation.Async.SevenSeenService

@[expose] public section

/-!
# Shared proof of `half_four` for `SevenLastHomeInRest` and `SevenRecentSignal`

Hub task 7953.  `Async/SevenLastHomeInRest.lean` and `Async/SevenRecentSignal.lean` proved
the same lemma, word for word: for even `n ≥ 10` every base has four followers or more.
This file proves it once; both files keep their old public name `half_four` as a thin
application with the statement unchanged.  The names in the statement and proof (`half`,
`base_even`, `Own`, `Base`, `Team.foll_at`, `halfOf`, `mem_half`) resolve to the same
declarations in all three files, via `SevenSeenService` and its imports.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel
open scoped Classical

namespace DupHalfFour

open SevenSeenService (halfOf mem_half)

/-- For even `n ≥ 10` every leader has four followers. -/
theorem half_four_of {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} (h : Team x col e) (ho : ¬ Odd n) (hn : 10 ≤ n) (hb : Base n b) : 4 ≤ (halfOf x b).card := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hr : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∃ g : Fin 4 → ℕ, Function.Injective g ∧ ∀ j, g j < n ∧ ¬ Base n ((g j : ℝ) - half n) ∧ Own b ((g j : ℝ) - half n) := by
    rcases (base_even ho).1 hb with rfl | rfl
    · refine ⟨fun j => n - 5 + j, fun j j' h1 => Fin.ext (by simp only at h1; omega), fun j => ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = n - 5 + (j : ℕ) := ⟨_, rfl⟩
      have hj := j.isLt
      have a1 : n ≤ y + 5 := by omega
      have a2 : y + 2 ≤ n := by omega
      have a1 : (n : ℝ) ≤ y + 5 := by exact_mod_cast a1
      have a2 : (y : ℝ) + 2 ≤ n := by exact_mod_cast a2
      simp only [← hy]
      refine ⟨by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith
      · unfold Own; rw [hh]; exact mul_nonneg (by linarith) (by linarith)
    · refine ⟨fun j => 1 + j, fun j j' h1 => Fin.ext (by simp only at h1; omega), fun j => ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = 1 + (j : ℕ) := ⟨_, rfl⟩
      have hj := j.isLt
      have a1 : 1 ≤ y := by omega
      have a2 : y ≤ 4 := by omega
      have a1 : (1 : ℝ) ≤ y := by exact_mod_cast a1
      have a2 : (y : ℝ) ≤ 4 := by exact_mod_cast a2
      simp only [← hy]
      refine ⟨by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith
      · unfold Own; rw [hh]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  obtain ⟨g, hg, hi⟩ := key
  choose f hf ef using fun j => h.foll_at (hi j).1 (hi j).2.1
  have inj : Function.Injective f := fun j j' h1 => hg (by
    have := (ef j).symm.trans ((congrArg (fun y => (x y).1) h1).trans (ef j'))
    exact_mod_cast (by linarith : (g j : ℝ) = g j'))
  have := Finset.card_le_card (show Finset.univ.image f ⊆ halfOf x b from fun y hy => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact mem_half.2 ⟨hf j, by rw [ef j]; exact (hi j).2.2⟩)
  rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at this

end DupHalfFour

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
