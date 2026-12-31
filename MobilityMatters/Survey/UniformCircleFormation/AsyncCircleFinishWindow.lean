module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookEarly
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFinishStep
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFirstFrozenAlignedTargets

@[expose] public section

/-!
# Finish-line window: safe Looks before the next frozen time

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv Lemma 5.3.10, pp. 65-66 | `finish_line_window_safe` | PROVED (uses `finish_line_window_step`, #1022, proved) |

The invariant `FinishLineWindowState` holds from the frozen entry `u` up to `t` by
`finish_line_window_step` (every time in `(u, t]` is not frozen, so the configuration is still
active), and once more after the Look at `t`. A Look changes no position and no other robot's
phase, so the other robots' paths at `t + 1` contain their paths at `t`, and the ray separation
of the invariant at `t + 1` makes the new path disjoint from them.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A non-frozen time with the window invariant is still active. -/
private theorem window_active {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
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
  have hcard : S.card = n := by
    simp [S, cfgAt, Finset.card_image_of_injective _ hI]
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.1 (show 1 < S.card from by rw [hcard]; omega)
  have hr : 0 < radius S := radius_pos ha hb hab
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

/-- Finish-line window safety (Lemma 5.3.10). Let the frozen time `u ≤ t` be an inner-disk entry with a valid, ready configuration, no node inside the inner third, and some interior node off its finish line, and let no time in `(u, t]` be frozen. If the paths are pairwise disjoint up to `t`, then a Look by an idle robot `i` at time `t` yields paths safe with respect to every other robot `j`, i.e. `LookPathsSafe r path t`. -/
theorem finish_line_window_safe {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {tg : View .none → P}
    (hT : GenSpec tg W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (hpath : LookPathLaws r W Fs Cr path)
    (t : ℕ) (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (u : ℕ) (hu : u ≤ t) (hentry : InnerDiskEntry r path u)
    (hfrozen : FrozenAt r u) (hvalid : IsValid (cfgAt r u)) (hready : IsReady (cfgAt r u))
    (houtside : ¬ ∃ x ∈ cfgAt r u, InInt3 (cfgAt r u) x)
    (hoff : ∃ x ∈ intPts (cfgAt r u), ¬ OnFinishLine Fs (cfgAt r u) x)
    (hnf : ∀ w, u < w → w ≤ t → ¬ FrozenAt r w) :
    LookPathsSafe r path t := by
  have _hC := hC
  have _houtside := houtside
  intro i hidle hev j hji
  have hinj (s : ℕ) (hs : s ≤ t) : Function.Injective (r.posAt s) := by
    intro a b heq
    by_contra hne
    have hb : r.posAt s a ∈ path s b := by
      rw [heq]
      exact hpath.pos_mem s b
    exact Set.disjoint_left.mp (hD s hs a b hne) (hpath.pos_mem s a) hb
  have hinit : FinishLineWindowState r Fs path u :=
    ⟨hvalid, hready, hentry.2.2.1, hentry.2.2.2.2.2.2,
      fun i => Or.inl ((hpath.frozen u).1 hfrozen i)⟩
  have hactive : ∀ s, u ≤ s → s ≤ t → FinishLineWindowState r Fs path s →
      (∃ x ∈ cfgAt r s, InInt3 (cfgAt r s) x) ∨
        (∃ x ∈ intPts (cfgAt r s), ¬ OnFinishLine Fs (cfgAt r s) x) := by
    intro s hus hst hstate
    rcases eq_or_lt_of_le hus with rfl | hlt
    · exact Or.inr hoff
    · exact window_active hn hR r path hpath (hinj s hst) hstate (hnf s hlt hst)
  have hinv : ∀ s, u ≤ s → s ≤ t → FinishLineWindowState r Fs path s := by
    intro s
    induction s with
    | zero =>
        intro hle _
        have hEq : u = 0 := by omega
        exact hEq ▸ hinit
    | succ s ih =>
        intro hle hv
        by_cases he : u = s + 1
        · exact he ▸ hinit
        have hus : u ≤ s := by omega
        have hs : s ≤ t := by omega
        exact finish_line_window_step hR hT r path hpath.pos_mem hpath.idle hpath.shrink
          hpath.fresh hpath.moving hpath.looked (hinj s hs) (hinj (s + 1) hv) (ih hus hs)
          (hactive s hus hs (ih hus hs))
  -- the Look at `t` changes no configuration and no other phase
  have hconf : (r.state (t + 1)).conf = (r.state t).conf := by
    show ((r.state t).run _ _ (r.adv t) (r.ev t)).conf = _
    rw [hev]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hidle]
  have hph : (r.state (t + 1)).phase j = (r.state t).phase j := by
    show ((r.state t).run _ _ (r.adv t) (r.ev t)).phase j = _
    rw [hev]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hidle]
    exact Function.update_of_ne hji _ _
  have hpos : r.posAt (t + 1) = r.posAt t := by
    funext k
    show (((r.state (t + 1)).conf k).1.1 : P) = (((r.state t).conf k).1.1 : P)
    rw [hconf]
  have hnext : FinishLineWindowState r Fs path (t + 1) :=
    finish_line_window_step hR hT r path hpath.pos_mem hpath.idle hpath.shrink
      hpath.fresh hpath.moving hpath.looked (hinj t le_rfl) (hpos ▸ hinj t le_rfl)
      (hinv t hu le_rfl) (hactive t hu le_rfl (hinv t hu le_rfl))
  have hsub : path t j ⊆ path (t + 1) j := by
    cases hp : (r.state t).phase j with
    | idle =>
        rw [hpath.idle t j hp, Set.singleton_subset_iff, ← congrFun hpos j]
        exact hpath.pos_mem (t + 1) j
    | moving d =>
        rw [hpath.moving t j d hp, hpath.moving (t + 1) j d (hph.trans hp), hpos]
    | looked a cf =>
        rw [hpath.looked t j a cf hp, hpath.looked (t + 1) j a cf (hph.trans hp), hpos, hconf]
  refine Set.disjoint_left.mpr fun x hxi hxj => ?_
  exact hnext.rays i j hji.symm x hxi x (hsub hxj) SameRay.rfl

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
