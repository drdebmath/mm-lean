module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookEarly
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFinishStep
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFirstFrozenAlignedTargets

@[expose] public section

/-!
# Finish-line window: the first frozen time

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv Lemma 5.3.10, pp. 65-66 | `finish_line_first_frozen` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Inside the finish-line window, if the configuration at time `s` is not frozen (and positions are injective, with the window state holding), then the window is still active: some node lies strictly inside the third-radius disk (`InInt3`), or some interior node is off its finish line. Otherwise every robot would be stationary or its path would collapse to its current position, which would make the configuration frozen. -/
private theorem first_frozen_window_active {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (hpath : LookPathLaws r W Fs Cr path) {s : ℕ} (hI : Function.Injective (r.posAt s))
    (hstate : FinishLineWindowState r Fs path s) (hnf : ¬ FrozenAt r s) :
    (∃ x ∈ cfgAt r s, InInt3 (cfgAt r s) x) ∨
      (∃ x ∈ intPts (cfgAt r s), ¬ OnFinishLine Fs (cfgAt r s) x) := by
  classical
  by_cases hin : ∃ x ∈ cfgAt r s, InInt3 (cfgAt r s) x
  · exact Or.inl hin
  right
  by_contra hoff
  apply hnf
  apply (hpath.frozen s).2
  let S := cfgAt r s
  have hcard : S.card = n := fls_card hI
  have hr : 0 < radius S := ft_radius_pos hstate.valid
  intro i
  rcases hstate.bounded i with heq | ⟨hint, hseg⟩
  · exact heq
  have hpt : r.posAt s i ∈ S ∧ ¬ OnSEC S (r.posAt s i) := Finset.mem_filter.1 hint
  have hbdy : dist (r.posAt s i) (center S) = radius S / 3 :=
    le_antisymm ((hstate.ready.1 _ hpt.1).resolve_left hpt.2)
      (le_of_not_gt (fun h => hin ⟨_, hpt.1, h⟩))
  have hFl := (hR.finish_corr S hcard hstate.valid hstate.ready).2 _ hint
  have haF : OnFinishLine Fs S (r.posAt s i) := by
    by_contra h
    exact hoff ⟨_, hint, h⟩
  obtain ⟨hfinish, hanti⟩ := dup_first_frozen_aligned_targets hr hbdy hFl haF
  dsimp only [S] at hfinish hanti
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (hpath.pos_mem s i))
  rcases hseg with h | h
  · simpa only [hfinish, segment_same] using h
  · simpa only [hanti, segment_same] using h

/-- Flocchini2017Uniform arXiv Lemma 5.3.10, pp. 65-66. Let the configuration at time `u` be frozen, valid and ready, with an inner-disk entry, no node strictly inside the third-radius disk, and some interior node off its finish line. If `v > u` is the next frozen time (no frozen configuration strictly between `u` and `v`), and the paths are pairwise disjoint up to `v`, then at time `v` we have either an inner-disk entry or a matching entry (regular or pre-regular frozen configuration). -/
theorem finish_line_first_frozen {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {tg : View .none → P}
    (hT : GenSpec tg W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (hpath : LookPathLaws r W Fs Cr path)
    (v : ℕ) (hD : ∀ s ≤ v, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (u : ℕ) (huv : u < v) (hentry : InnerDiskEntry r path u)
    (hfrozen : FrozenAt r u) (hvalid : IsValid (cfgAt r u)) (hready : IsReady (cfgAt r u))
    (houtside : ¬ ∃ x ∈ cfgAt r u, InInt3 (cfgAt r u) x)
    (hoff : ∃ x ∈ intPts (cfgAt r u), ¬ OnFinishLine Fs (cfgAt r u) x)
    (hfv : FrozenAt r v) (hnf : ∀ w, u < w → w < v → ¬ FrozenAt r w) :
    InnerDiskEntry r path v ∨ MatchingEntry r v := by
  have hinj (s : ℕ) (hs : s ≤ v) : Function.Injective (r.posAt s) := by
    intro i j heq
    by_contra hne
    have hj : r.posAt s i ∈ path s j := by
      rw [heq]
      exact hpath.pos_mem s j
    exact Set.disjoint_left.mp (hD s hs i j hne) (hpath.pos_mem s i) hj
  have hinit : FinishLineWindowState r Fs path u :=
    ⟨hvalid, hready, hentry.2.2.1, hentry.2.2.2.2.2.2,
      fun i => Or.inl ((hpath.frozen u).1 hfrozen i)⟩
  have hinv : ∀ s, u ≤ s → s ≤ v → FinishLineWindowState r Fs path s := by
    intro s
    induction s with
    | zero =>
        intro hle _
        have he : u = 0 := by omega
        exact he ▸ hinit
    | succ s ih =>
        intro hle hv
        by_cases he : u = s + 1
        · exact he ▸ hinit
        have hus : u ≤ s := by omega
        have hs : s ≤ v := by omega
        have hstate := ih hus hs
        have hactive : (∃ x ∈ cfgAt r s, InInt3 (cfgAt r s) x) ∨
            (∃ x ∈ intPts (cfgAt r s), ¬ OnFinishLine Fs (cfgAt r s) x) := by
          rcases eq_or_lt_of_le hus with rfl | hlt
          · exact Or.inr hoff
          · exact first_frozen_window_active hR r path hpath (hinj s hs) hstate
              (hnf s hlt (by omega))
        exact finish_line_window_step hR hT r path hpath.pos_mem hpath.idle hpath.shrink
          hpath.fresh hpath.moving hpath.looked (hinj s hs) (hinj (s + 1) hv) hstate hactive
  have hlast := hinv v huv.le le_rfl
  by_cases hmatching : IsRegular (cfgAt r v) ∨ IsPreRegular (cfgAt r v)
  · exact Or.inr ⟨hfv, hmatching⟩
  exact Or.inl ⟨fun h => hmatching (Or.inl h), fun h => hmatching (Or.inr h),
    hlast.noncentral, hlast.valid.2.2.1, hlast.valid.2.1,
    fun i => Or.inl ((hpath.frozen v).1 hfv i), hlast.rays⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
