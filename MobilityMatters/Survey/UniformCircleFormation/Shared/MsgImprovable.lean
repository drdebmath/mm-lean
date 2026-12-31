module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# Shared: the standard walkers of an unlocked link source are improvable

Source: Flocchini2017Uniform.arxiv.pdf, Lemma 5.3.11 (pp. 66–67) with Observation 4.1.19 and the
walker selection of Algorithm UCF (walkers on SEC: the least improvable analogy class when the set
is not locked).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 66–67, walker selection (unlocked source) | `stdWalker_isImprovable_of_unlocked` | PROVED |

Shared helper (cleanup #4989): it replaces the identical private proofs `msg_improvable`
(AsyncManyLinkSymGain), `mslc_improvable` (AsyncManyLinkSymLandingCorr) and `msr_improvable`
(AsyncManyLinkSymRelocSatisfied), which are now thin applications.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- In a valid chain link `A → B` of standard walkers and finishes whose source `A` is not
locked, the standard walkers of `A` form an improvable analogy class: all points of `A` lie on
`SEC`, so `stdWalker A = walkersOnSEC A`, which is nonempty and hence the least improvable class
picked by `pickClass`. -/
theorem stdWalker_isImprovable_of_unlocked {n : ℕ} {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) (hu : ¬ IsLocked A) :
    IsImprovable A (stdWalker A) := by
  classical
  have hfoot : ∀ x ∈ A, foot A x = x :=
    fun x hx => mlg_foot_self (ft_radius_pos h.2.1) (h.2.2.1 x hx)
  have hfs : footSet A = A := by
    change A.image (foot A) = A
    calc
      A.image (foot A) = A.image id := Finset.image_congr hfoot
      _ = A := Finset.image_id
  have hw : stdWalker A = walkersOnSEC A := by
    ext x
    change (x ∈ A.filter fun y => foot A y ∈ walkersOnSEC (footSet A)) ↔ _
    rw [Finset.mem_filter, hfs]
    constructor
    · rintro ⟨hx, hw⟩
      rwa [hfoot x hx] at hw
    · intro hx
      have hxA : x ∈ A := by
        unfold walkersOnSEC pickClass at hx
        split_ifs at hx <;> simp_all
      exact ⟨hxA, by rwa [hfoot x hxA]⟩
  have hne : (walkersOnSEC A).Nonempty := hw ▸ h.2.2.2.1
  have hn : ¬ numClasses A ≤ 1 := by
    intro hn
    simp [walkersOnSEC, hn] at hne
  rw [hw, walkersOnSEC, ite_eq_right hn, ite_eq_left hu]
  let F := A.filter fun x => IsImprovable A (analogyClass A x)
  by_cases hF : F.Nonempty
  · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hF.image (mu A)))
    rw [pickClass, dite_eq_left hF, ← he]
    exact (Finset.mem_filter.mp hx).2
  · have hnone : pickClass A (IsImprovable A) = ∅ := dite_eq_right hF
    rw [walkersOnSEC, ite_eq_right hn, ite_eq_left hu, hnone] at hne
    simp at hne

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
