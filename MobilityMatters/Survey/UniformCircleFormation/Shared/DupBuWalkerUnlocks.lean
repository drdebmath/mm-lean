module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses

@[expose] public section

/-!
# Shared helpers of the locked Bi- and Uni-aperiodic many-link cases (cleanup #6611)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 pp. 68-70 (elementary helpers). The two
statements were proved separately in `AsyncManyLinkLockedBiUnlock` (`bu_walker_unlocks`,
`bu_consecutive_map`) and `AsyncManyLinkLockedUni` (`lu_walker_unlocks`, `lu_consecutive_map`);
those names remain as thin applications.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 (standard walkers of a locked set are unlocking) | `dupbu_walker_unlocks` | PROVED |
| Lemma 5.3.12 (order isomorphisms preserve consecutiveness) | `dupbu_consecutive_map` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- In a valid, locked `A` with all points on the smallest enclosing circle, more than five points and a nonempty standard walker set, `stdWalker A` is an unlocking class of `A`. -/
theorem dupbu_walker_unlocks {A : Finset P} (hv : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) (hl : IsLocked A) (hn : 5 < A.card)
    (hw : (stdWalker A).Nonempty) : IsUnlocking A (stdWalker A) := by
  have hf (x : P) (hx : x ∈ A) : foot A x = x := mlg_foot_self (ft_radius_pos hv) (hsec x hx)
  have hfeet : footSet A = A := by
    unfold footSet
    rw [Finset.image_congr hf]
    exact Finset.image_id
  let Q : Finset P → Prop := fun C => IsUnlocking A C ∧ ∃ x ∈ C, ¬ Satisfied A x
  have he : walkersOnSEC A = pickClass A Q := by
    simp only [walkersOnSEC, ite_eq_right (not_le.2 hl.1), ite_eq_right (not_not.2 hl),
      ite_eq_left hn, Q]
  have hw' : stdWalker A = pickClass A Q := by
    unfold stdWalker
    rw [hfeet, he]
    have hsub : pickClass A Q ⊆ A := by
      unfold pickClass
      split
      · exact Finset.filter_subset _ _
      · exact Finset.empty_subset _
    ext x
    rw [Finset.mem_filter]
    exact ⟨fun ⟨hx, hm⟩ => hf x hx ▸ hm, fun hx => ⟨hsub hx, (hf x (hsub hx)).symm ▸ hx⟩⟩
  rw [hw'] at hw ⊢
  unfold pickClass
  split
  · rename_i hQ
    obtain ⟨x, hx, hmin⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hQ.image (mu A)))
    rw [← hmin]
    have hm := (@Finset.mem_filter P (fun a => Q (analogyClass A a))
      (fun _ => Classical.propDecidable _) (s := A) (a := x)).1 hx
    exact hm.2.1
  · rename_i hQ
    unfold pickClass at hw
    split at hw
    · contradiction
    · exact (Finset.not_nonempty_empty hw).elim

/-- An order isomorphism `f : S → T` preserves and reflects consecutiveness: `f x` and `f y` are consecutive in `T` iff `x` and `y` are consecutive in `S`. -/
theorem dupbu_consecutive_map {S T : Finset P} {f : P → P}
    (hf : IsOrderIso S T f) {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    Consecutive T (f x) (f y) ↔ Consecutive S x y := by
  unfold Consecutive
  rw [← hf.2 x hx, ← hf.2 y hy]
  exact and_congr
    ⟨fun h he => h (congrArg f he), fun h he => h (hf.1.injOn hx hy he)⟩
    (or_congr ⟨fun h => hf.1.injOn (fc_next_mem hx) hy h, congrArg f⟩
      ⟨fun h => hf.1.injOn (fc_next_mem hy) hx h, congrArg f⟩)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
