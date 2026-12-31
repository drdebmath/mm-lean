module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedOrbit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets

@[expose] public section

/-!
# Five robots: selection of the asymmetric singleton walker

Source: Flocchini2017Uniform, arXiv Theorem 5.4.3 (p. 75), asymmetric case.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, p. 75 (asymmetric case: the walker is one movable point, with its selector facts) | `five_asym_one_walker` | PROVED |

Proof: `A` lies on `SEC`, so it is Waiting, `footSet A = A`, `foot = id` and
`fiveWalker A = walkersOnSEC5 A`. The walkers are non-empty, so `A` has more than one class
(`fiveWalker_none`) and they form a movable analogy class (`fiveWalker_movable`), which is a
singleton `{w}` in a Uni-aperiodic set (`lcl_uni_class`). `w ∈ walkersOnSEC5 A` in the
Uni-aperiodic branch gives the selector facts: with no antipodal pair, `{w}` is the picked class
(`pickClass_eq_empty_or_analogyClass`), whose predicate gives the reachable antipode; with one pair,
`w` is not antipodal and is consecutive to both; with two pairs, `w` is the point antipodal to no
other.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Extract the walker, its movability, and the relevant selector facts. -/
theorem five_asym_one_walker {A : Finset P} (hcard : A.card = 5) (hA : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) (hU : IsUniAperiodic A)
    (hW : (fiveWalker A).Nonempty)
    (hc : antipodalPts A = ∅ ∨ (antipodalPts A).card = 2 ∨ (antipodalPts A).card = 4) :
    ∃ w ∈ A, fiveWalker A = {w} ∧ IsMovable A {w} ∧ w ∉ antipodalPts A ∧
      (antipodalPts A = ∅ → ∃ q ∈ A.erase w, Reachable A w (antipode A q)) ∧
      ((antipodalPts A).card = 2 → ∀ y ∈ antipodalPts A, Consecutive A w y) := by
  have hr := ft_radius_pos hA
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAwait : IsWaiting A := by
    refine ⟨fun x hx hlt => ?_, fun x hx => ?_⟩
    · have hd : dist x (center A) = radius A := hsec x hx
      unfold InInt3 at hlt
      linarith
    · exact False.elim ((fc_int_mem hx).2 (hsec x (fc_int_mem hx).1))
  have hk : 1 < numClasses A := by
    have hpos : 0 < numClasses A := by
      show 0 < (A.image (mu A)).card
      exact Finset.card_pos.2 (hAne.image _)
    by_contra hk
    have hw := hW
    rw [fiveWalker_none A hcard hA hAwait (by omega)] at hw
    exact Finset.not_nonempty_empty hw
  have hM := fiveWalker_movable A hcard hA hAwait hsec hk
  obtain ⟨w, hwA, hWeq⟩ := hM.1
  rw [lcl_uni_class hA hU hwA] at hWeq
  have hMw : IsMovable A {w} := by rw [← hWeq]; exact hM
  -- walkers read on `A` itself
  have hff : footSet A = A := by
    show A.image (foot A) = A
    conv_rhs => rw [← Finset.image_id (s := A)]
    exact Finset.image_congr (fun t _ => mlg_foot_self hr (hsec t ‹_›))
  have hw5 : w ∈ walkersOnSEC5 A := by
    have h : w ∈ fiveWalker A := by rw [hWeq]; exact Finset.mem_singleton_self w
    have h' := (Finset.mem_filter.1 h).2
    rw [hff, mlg_foot_self hr (hsec w hwA)] at h'
    exact h'
  unfold walkersOnSEC5 at hw5
  rw [ite_eq_left (show A.card = 5 ∧ IsUniAperiodic A from ⟨hcard, hU⟩)] at hw5
  rcases hc with h0 | h2 | h4
  · rw [ite_eq_left h0] at hw5
    rcases pickClass_eq_empty_or_analogyClass A (fun C => IsMovable A C ∧
        ∃ x ∈ C, ∃ y ∈ A, y ≠ x ∧ Reachable A x (antipode A y)) with hE | ⟨z, hz, hQ, hEq⟩
    · rw [hE] at hw5
      simp at hw5
    · rw [hEq, lcl_uni_class hA hU hz, Finset.mem_singleton] at hw5
      rw [lcl_uni_class hA hU hz, ← hw5] at hQ
      obtain ⟨-, x, hx, y, hy, hyx, hreach⟩ := hQ
      rw [Finset.mem_singleton] at hx
      subst hx
      refine ⟨x, hwA, hWeq, hMw, by rw [h0]; simp, fun _ => ⟨y, Finset.mem_erase.2 ⟨hyx, hy⟩,
        hreach⟩, fun h => ?_⟩
      rw [h0, Finset.card_empty] at h
      omega
  · have hne : antipodalPts A ≠ ∅ := by
      intro h; rw [h, Finset.card_empty] at h2; omega
    rw [ite_eq_right hne, ite_eq_left h2] at hw5
    obtain ⟨-, hwn, hcon⟩ := Finset.mem_filter.1 hw5
    exact ⟨w, hwA, hWeq, hMw, hwn, fun h => absurd h hne, fun _ => hcon⟩
  · have hne : antipodalPts A ≠ ∅ := by
      intro h; rw [h, Finset.card_empty] at h4; omega
    have h2' : ¬ (antipodalPts A).card = 2 := by omega
    rw [ite_eq_right hne, ite_eq_right h2', ite_eq_left h4] at hw5
    have hwn := (Finset.mem_sdiff.1 hw5).2
    exact ⟨w, hwA, hWeq, hMw, hwn, fun h => absurd h hne, fun h => absurd h h2'⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
