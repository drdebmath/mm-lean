module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialFresh
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Order.CompletePartialOrder
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialShrink

@[expose] public section

/-!
# ASYNC uniform circle formation: Co-radial phase

Subtask of `early_look_or_entry` (AsyncCircleLookEarly). The hypotheses `pos_mem` … `looked`
are the fields of `LookPathLaws`; the conclusion is `LookPathsSafe r path t ∨
∃ u ≤ t, InnerDiskEntry r path u ∨ MatchingEntry r u` with those definitions unfolded
(they live in the parent file, which imports this one).

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.5, pp. 59–61 | `coRadial_look_or_entry` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- If robot `i` has the same configuration entry and the same phase at times `u` and `v`, then its position and its path are the same at both times. The path is recovered from the idle, moving and looked path laws. -/
private theorem coRadial986_path_of_same_state {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i})
    (moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d)
    (looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
      path u i = segment ℝ (r.posAt u i)
        ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2))
    {u v : ℕ} {i : Fin n} (hc : (r.state v).conf i = (r.state u).conf i)
    (hp : (r.state v).phase i = (r.state u).phase i) :
    r.posAt v i = r.posAt u i ∧ path v i = path u i := by
  have hpos : r.posAt v i = r.posAt u i := by
    unfold PlaneEventRun.posAt MobilityMatters.Assemble.PlaneEvents.ERun.pos
    rw [hc]
  refine ⟨hpos, ?_⟩
  cases hq : (r.state u).phase i with
  | idle => rw [idle u i hq, idle v i (hp.trans hq), hpos]
  | looked a cf => rw [looked u i a cf hq, looked v i a cf (hp.trans hq), hpos, hc]
  | moving d => rw [moving u i d hq, moving v i d (hp.trans hq), hpos]

/-- A Look event of an idle robot `i` leaves every position unchanged and leaves the paths of all other robots unchanged; only `path (u + 1) i` may differ from `path u i`. -/
private theorem coRadial986_after_look {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i})
    (moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d)
    (looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
      path u i = segment ℝ (r.posAt u i)
        ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2))
    {u : ℕ} {i : Fin n} (he : r.ev u = .look i) (hi : (r.state u).phase i = .idle) :
    r.posAt (u + 1) = r.posAt u ∧
      path (u + 1) = Function.update (path u) i (path (u + 1) i) := by
  have hs : r.state (u + 1) = (r.state u).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv u) (r.ev u) := rfl
  have hconf : (r.state (u + 1)).conf = (r.state u).conf := by
    rw [hs, he]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hi]
  have hphase : ∀ j, j ≠ i → (r.state (u + 1)).phase j = (r.state u).phase j := by
    intro j hj
    rw [hs, he]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hi, Function.update_of_ne hj]
  constructor
  · funext j
    unfold PlaneEventRun.posAt MobilityMatters.Assemble.PlaneEvents.ERun.pos
    rw [hconf]
  · funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact (coRadial986_path_of_same_state r path idle moving looked
        (congrFun hconf j) (hphase j hj)).2

/-- For any step that is not a Look of an idle robot `i`, the next path of `i` is either the singleton at its next position, or the old and the new path are segments from the old and new position to the same destination `d`. -/
private theorem coRadial986_residual_path {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i})
    (moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d)
    (looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
      path u i = segment ℝ (r.posAt u i)
        ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2))
    {u : ℕ} {i : Fin n}
    (he : ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle)) :
    path (u + 1) i = {r.posAt (u + 1) i} ∨
      ∃ d, path u i = segment ℝ (r.posAt u i) d ∧
        path (u + 1) i = segment ℝ (r.posAt (u + 1) i) d := by
  have hs : r.state (u + 1) = (r.state u).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv u) (r.ev u) := rfl
  have K : (r.state (u + 1)).phase i = .idle ∨
      (∃ d, path u i = segment ℝ (r.posAt u i) d ∧ (r.state (u + 1)).phase i = .moving d) ∨
      ((r.state (u + 1)).conf i = (r.state u).conf i ∧
        (r.state (u + 1)).phase i = (r.state u).phase i) := by
    rw [hs]
    cases hev : r.ev u with
    | idle => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | look j =>
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · rename_i hj
        by_cases hij : i = j
        · subst hij
          exact (he ⟨hev, hj⟩).elim
        · exact Or.inr (Or.inr ⟨rfl, Function.update_of_ne hij _ _⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | compute j =>
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · rename_i a cf hj
        by_cases hij : i = j
        · subst hij
          refine Or.inr (Or.inl ⟨_, looked u i a cf hj, ?_⟩)
          exact Function.update_self _ _ _
        · exact Or.inr (Or.inr ⟨Function.update_of_ne hij _ _,
            Function.update_of_ne hij _ _⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | progress j q =>
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · rename_i y hj
        split
        · by_cases hij : i = j
          · subst hij
            exact Or.inr (Or.inl ⟨y, moving u i y hj, hj⟩)
          · exact Or.inr (Or.inr ⟨Function.update_of_ne hij _ _, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | arrive j =>
      simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split
      · rename_i y hj
        by_cases hij : i = j
        · subst hij
          exact Or.inl (Function.update_self _ _ _)
        · exact Or.inr (Or.inr ⟨Function.update_of_ne hij _ _,
            Function.update_of_ne hij _ _⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  rcases K with h | ⟨d, hd, h⟩ | ⟨hc, hp⟩
  · exact Or.inl (idle _ _ h)
  · exact Or.inr ⟨d, hd, moving _ _ _ h⟩
  · obtain ⟨hpos, hpath⟩ := coRadial986_path_of_same_state r path idle moving looked hc hp
    cases hq : (r.state u).phase i with
    | idle => exact Or.inl (idle _ _ (hp.trans hq))
    | looked a cf =>
      refine Or.inr ⟨_, looked u i a cf hq, ?_⟩
      rw [hpath, looked u i a cf hq, hpos]
    | moving d => exact Or.inr ⟨d, moving u i d hq, by rw [hpath, moving u i d hq, hpos]⟩

/-- Lemma 5.3.5 from a frozen start: Looks stay safe until an inner-disk or matching entry. -/
theorem coRadial_look_or_entry {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P)
    (pos_mem : ∀ u i, r.posAt u i ∈ path u i)
    (idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i})
    (frozen : ∀ u, FrozenAt r u ↔ ∀ i, path u i = {r.posAt u i})
    (shrink : ∀ u i, ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle) →
      path (u + 1) i ⊆ path u i)
    (fresh : ∀ u i, (r.state u).phase i = .idle → r.ev u = .look i →
      r.posAt (u + 1) i = r.posAt u i ∧
        ∃ d ∈ genDest W Fs Cr (cfgAt r u) (r.posAt u i),
          path (u + 1) i ⊆ segment ℝ (r.posAt u i) d)
    (moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d)
    (looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
      path u i = segment ℝ (r.posAt u i)
        ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2))
    (u0 t : ℕ) (hu : u0 ≤ t) (hF : FrozenAt r u0)
    (hreg : ¬ IsRegular (cfgAt r u0)) (hpre : ¬ IsPreRegular (cfgAt r u0))
    (hcen : ¬ IsCentral (cfgAt r u0)) (hhalf : ¬ IsHalfDisk (cfgAt r u0))
    (hco : IsCoRadial (cfgAt r u0))
    (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j)) :
    (∀ i, (r.state t).phase i = .idle → r.ev t = .look i →
        ∀ j, j ≠ i → Disjoint (path (t + 1) i) (path t j)) ∨
      ∃ u ≤ t,
        (¬ IsRegular (cfgAt r u) ∧ ¬ IsPreRegular (cfgAt r u) ∧ ¬ IsCentral (cfgAt r u) ∧
          ¬ IsHalfDisk (cfgAt r u) ∧ ¬ IsCoRadial (cfgAt r u) ∧
          (∀ i, path u i = {r.posAt u i} ∨
            InInt3 (cfgAt r u) (r.posAt u i) ∧ path u i ⊆ {x | InSED3 (cfgAt r u) x}) ∧
          ∀ i j, i ≠ j → ∀ x ∈ path u i, ∀ y ∈ path u j,
            ¬ SameRay ℝ (x - center (cfgAt r u)) (y - center (cfgAt r u))) ∨
        (FrozenAt r u ∧ (IsRegular (cfgAt r u) ∨ IsPreRegular (cfgAt r u))) := by
  classical
  let S := cfgAt r u0
  let x₀ := r.posAt u0
  let Inv (u : ℕ) := CoRadialPathInvariant S x₀ (r.posAt u) (path u)
  let Entry (u : ℕ) :=
    (¬ IsRegular (cfgAt r u) ∧ ¬ IsPreRegular (cfgAt r u) ∧ ¬ IsCentral (cfgAt r u) ∧
      ¬ IsHalfDisk (cfgAt r u) ∧ ¬ IsCoRadial (cfgAt r u) ∧
      (∀ i, path u i = {r.posAt u i} ∨
        InInt3 (cfgAt r u) (r.posAt u i) ∧ path u i ⊆ {q | InSED3 (cfgAt r u) q}) ∧
      ∀ i j, i ≠ j → ∀ x ∈ path u i, ∀ y ∈ path u j,
        ¬ CoRadialRay (cfgAt r u) x y) ∨
    (FrozenAt r u ∧ (IsRegular (cfgAt r u) ∨ IsPreRegular (cfgAt r u)))
  change _ ∨ ∃ u ≤ t, Entry u
  by_cases hexit : ∃ u ≤ t, Entry u
  · exact Or.inr hexit
  left
  have hmem (u : ℕ) (i : Fin n) : r.posAt u i ∈ cfgAt r u :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hinj (u : ℕ) (hut : u ≤ t) : Function.Injective (r.posAt u) := by
    intro i j heq
    by_contra hij
    apply Set.disjoint_left.mp (hD u hut i j hij) (pos_mem u i)
    rw [heq]
    exact pos_mem u j
  have hcard (u : ℕ) (hut : u ≤ t) : 5 ≤ (cfgAt r u).card := by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ (hinj u hut), Finset.card_fin]
    exact hn
  have h₀away (i : Fin n) : x₀ i ≠ center S := by
    intro hi
    apply hcen
    change center S ∈ S
    rw [← hi]
    exact hmem u0 i
  have hS : S.Nonempty := ⟨x₀ ⟨0, by omega⟩, hmem u0 _⟩
  have hSED := isSED_center hS
  have hR : 0 < radius S := by
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro he
      have he' := congrArg Fin.val he
      change (0 : ℕ) = 1 at he'
      omega
    exact radius_pos (hmem u0 i) (hmem u0 j) (fun h => hij (hinj u0 hu h))
  have hmatch_anchor (i : Fin n) (h : ¬ CoRadialRayAnchor S x₀ i) :
      ∃ j, CoRadialRayAnchor S x₀ j ∧ CoRadialRay S (x₀ i) (x₀ j) ∧ i ≠ j := by
    let E := (Finset.univ : Finset (Fin n)).filter fun j => CoRadialRay S (x₀ i) (x₀ j)
    have he : E.Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameRay.refl _⟩⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image E (fun k => dist (x₀ k) (center S)) he
    have hr : CoRadialRay S (x₀ i) (x₀ j) := (Finset.mem_filter.mp hj).2
    have ha : CoRadialRayAnchor S x₀ j := by
      intro k hk
      exact hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hr.trans hk (fun hz => (h₀away j (sub_eq_zero.mp hz)).elim)⟩)
    exact ⟨j, ha, hr, fun heq => h (heq.symm ▸ ha)⟩
  have hinit : Inv u0 := by
    have hp := (frozen u0).mp hF
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i => Or.inl (hp i)⟩
    · intro i q hq
      simp only [hp i, Set.mem_singleton_iff] at hq
      subst q
      exact h₀away i
    · intro i q hq
      simp only [hp i, Set.mem_singleton_iff] at hq
      subst q
      exact hSED.1 (x₀ i) (hmem u0 i)
    · exact fun i _ => hp i
    · intro i _ q hq
      simp only [hp i, Set.mem_singleton_iff] at hq
      subst q
      exact SameRay.refl _
    · intro i q hq
      simp only [hp i, Set.mem_singleton_iff] at hq
      subst q
      rw [coRadial_theta_self S (h₀away i)]
      exact div_nonneg (coRadial_minGap_nonneg S) (by norm_num)
    · intro i j _ q hq q' hq' _
      simp only [hp i, Set.mem_singleton_iff] at hq
      simp only [hp j, Set.mem_singleton_iff] at hq'
      subst q
      subst q'
      exact ⟨SameRay.refl _, SameRay.refl _⟩
    · intro i j _ hij q hq _ q' hq' _
      simp only [hp i, Set.mem_singleton_iff] at hq
      simp only [hp j, Set.mem_singleton_iff] at hq'
      subst q
      subst q'
      exact hij
    · intro i q hq _
      simp only [hp i, Set.mem_singleton_iff] at hq
      subst q
      exact fun _ hq' _ => by simpa only [hp i, Set.mem_singleton_iff] using hq'
    · intro i q hq hnq
      simp only [hp i, Set.mem_singleton_iff] at hq
      subst q
      exact (hnq (SameRay.refl _)).elim
  have hclass (u : ℕ) (hut : u ≤ t) (I : Inv u) :
      (center (cfgAt r u) = center S ∧ radius (cfgAt r u) = radius S) ∧
      ¬ IsRegular (cfgAt r u) ∧ ¬ IsPreRegular (cfgAt r u) ∧
      ¬ IsCentral (cfgAt r u) ∧ ¬ IsHalfDisk (cfgAt r u) ∧ IsCoRadial (cfgAt r u) := by
    obtain ⟨hc, hr, hh⟩ := coRadial_fixed_disk hn hhalf h₀away (pos_mem u) I
    change center (cfgAt r u) = center S at hc
    change radius (cfgAt r u) = radius S at hr
    change ¬ IsHalfDisk (cfgAt r u) at hh
    by_cases hstart : u = u0
    · subst u
      exact ⟨⟨hc, hr⟩, hreg, hpre, hcen, hhalf, hco⟩
    have hc' : ¬ IsCentral (cfgAt r u) := by
      intro H
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp H
      exact I.away i _ (pos_mem u i) (hi.trans hc)
    have nonAnchor (i : Fin n) (hi : CoRadialRay S (x₀ i) (r.posAt u i))
        (hna : ¬ CoRadialRayAnchor S x₀ i) : IsCoRadial (cfgAt r u) := by
      obtain ⟨j, ha, hray, hij⟩ := hmatch_anchor i hna
      have hj := I.anchors j ha _ (pos_mem u j)
      have hsame := hi.symm.trans (hray.trans hj (fun hz => (h₀away j (sub_eq_zero.mp hz)).elim))
        (fun hz => (h₀away i (sub_eq_zero.mp hz)).elim)
      refine ⟨_, hmem u i, _, hmem u j, fun he => hij (hinj u hut he), ?_⟩
      simpa only [hc] using hsame
    have hco' : IsCoRadial (cfgAt r u) := by
      by_contra hnot
      have hp (i : Fin n) : path u i = {r.posAt u i} ∨
          InInt3 (cfgAt r u) (r.posAt u i) ∧ path u i ⊆ {q | InSED3 (cfgAt r u) q} := by
        rcases I.active i with h | ⟨h | ⟨hs, hna⟩, hsub⟩ | ⟨hna, hs⟩
        · exact Or.inl h
        · right
          simpa only [InInt3, InSED3, hc, hr] using And.intro h hsub
        · exact (hnot (nonAnchor i hs hna)).elim
        · exact (hnot (nonAnchor i (hs _ (pos_mem u i)).1 hna)).elim
      have hang : ∀ i j, i ≠ j → ∀ a ∈ path u i, ∀ b ∈ path u j,
          ¬ CoRadialRay (cfgAt r u) a b := by
        intro i j hij a ha b hb hab
        have hab' : CoRadialRay S a b := by
          simpa only [CoRadialRay, hc] using hab
        obtain ⟨hia, hjb⟩ := I.overlap i j hij a ha b hb hab'
        have root (k : Fin n) (q : P) (hq : q ∈ path u k)
            (hs : CoRadialRay S (x₀ k) q) : CoRadialRay S (x₀ k) (r.posAt u k) := by
          by_contra hnq
          exact hnq ((I.root_endpoint k _ (pos_mem u k) hnq q hq hs) ▸ hs)
        have ha' := (root i a ha hia).symm.trans hia
          (fun hz => (h₀away i (sub_eq_zero.mp hz)).elim)
        have hb' := hjb.symm.trans (root j b hb hjb)
          (fun hz => (h₀away j (sub_eq_zero.mp hz)).elim)
        have hsame := (ha'.trans hab' (fun hz => (I.away i a ha (sub_eq_zero.mp hz)).elim)).trans hb'
          (fun hz => (I.away j b hb (sub_eq_zero.mp hz)).elim)
        apply hnot
        refine ⟨_, hmem u i, _, hmem u j, fun he => hij (hinj u hut he), ?_⟩
        simpa only [hc] using hsame
      apply hexit
      refine ⟨u, hut, ?_⟩
      by_cases hreg' : IsRegular (cfgAt r u)
      · right
        refine ⟨(frozen u).mpr (fun i => (hp i).resolve_right ?_), Or.inl hreg'⟩
        rintro ⟨hi, _⟩
        have he := coRadial_regular_onSEC (hcard u hut) hreg' _ (hmem u i)
        unfold InInt3 at hi
        unfold OnSEC at he
        rw [he, hr] at hi
        linarith
      by_cases hpre' : IsPreRegular (cfgAt r u)
      · right
        refine ⟨(frozen u).mpr (fun i => (hp i).resolve_right ?_), Or.inr hpre'⟩
        rintro ⟨hi, _⟩
        exact preRegular_not_inSED3 (hcard u hut) hpre' _ (hmem u i) (le_of_lt hi)
      exact Or.inl ⟨hreg', hpre', hc', hh, hnot, hp, hang⟩
    have hnr : ¬ IsRegular (cfgAt r u) := by
      intro H
      rcases hco' with ⟨a, ha, b, hb, hne, hray⟩
      have hda := coRadial_regular_onSEC (hcard u hut) H a ha
      have hdb := coRadial_regular_onSEC (hcard u hut) H b hb
      unfold OnSEC at hda hdb
      exact hne (sub_left_inj.mp (hray.eq_of_norm_eq (by
        simpa only [dist_eq_norm] using hda.trans hdb.symm)))
    exact ⟨⟨hc, hr⟩, hnr, fun H => coRadial_preRegular_not_coRadial (hcard u hut) hc' hh H hco',
      hc', hh, hco'⟩
  have hlook (u : ℕ) (hut : u ≤ t) (I : Inv u) (i : Fin n)
      (hi : (r.state u).phase i = .idle) (he : r.ev u = .look i) :
      r.posAt (u + 1) = r.posAt u ∧
        path (u + 1) = Function.update (path u) i (path (u + 1) i) ∧
        CoRadialPathInvariant S x₀ (r.posAt u) (Function.update (path u) i (path (u + 1) i)) := by
    obtain ⟨⟨hc, hr⟩, hnr, hnp, hnc, hnh, hco'⟩ := hclass u hut I
    obtain ⟨hs, hpath⟩ := coRadial986_after_look r path idle moving looked he hi
    refine ⟨hs, hpath, coRadial_fresh_invariant I (hinj u0 hu) h₀away (pos_mem u) hco' hc hr hR i
      (idle u i hi) ?_ ?_⟩
    · rw [← hs]
      exact pos_mem (u + 1) i
    · have hd := (fresh u i hi he).2
      simp only [genDest, genStep, ite_eq_right hnr, ite_eq_right hnp, ite_eq_right hnc,
        ite_eq_right hnh, ite_eq_left hco'] at hd
      exact hd
  have hstep (u : ℕ) (hut : u ≤ t) (I : Inv u) : Inv (u + 1) := by
    by_cases H : ∃ i, r.ev u = .look i ∧ (r.state u).phase i = .idle
    · obtain ⟨i, he, hi⟩ := H
      obtain ⟨hs, hpath, Hnew⟩ := hlook u hut I i hi he
      change CoRadialPathInvariant S x₀ (r.posAt (u + 1)) (path (u + 1))
      rw [hs]
      rwa [← hpath] at Hnew
    · exact coRadial_shrink_invariant I (hinj u0 hu) (pos_mem u) (pos_mem (u + 1))
        (fun i => shrink u i (fun hi => H ⟨i, hi⟩))
        (fun i => coRadial986_residual_path r path idle moving looked (fun hi => H ⟨i, hi⟩))
  have hall (k : ℕ) : u0 + k ≤ t → Inv (u0 + k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using fun _ : u0 ≤ t => hinit
    | succ k ih =>
      intro hk
      exact hstep (u0 + k) (by omega) (ih (by omega))
  have ht : Inv t := by
    have h := hall (t - u0) (by omega)
    rwa [Nat.add_sub_of_le hu] at h
  intro i hi he j hij
  obtain ⟨_, _, I⟩ := hlook t le_rfl ht i hi he
  apply Set.disjoint_left.mpr
  intro q hqi hqj
  have hiq : q ∈ Function.update (path t) i (path (t + 1) i) i := by
    simpa only [Function.update_self] using hqi
  have hjq : q ∈ Function.update (path t) i (path (t + 1) i) j := by
    simpa only [Function.update_of_ne hij] using hqj
  obtain ⟨ha, hb⟩ := I.overlap j i hij q hjq q hiq (SameRay.refl _)
  have hr := ha.trans hb.symm (fun hz => (I.away i q hiq (sub_eq_zero.mp hz)).elim)
  rcases lt_trichotomy (dist (x₀ j) (center S)) (dist (x₀ i) (center S)) with h | h | h
  · exact lt_irrefl _ (I.order j i hr h q hjq ha q hiq hb)
  · exact hij (hinj u0 hu (sub_left_inj.mp (hr.eq_of_norm_eq (by
      simpa only [dist_eq_norm] using h))))
  · exact lt_irrefl _ (I.order i j hr.symm h q hiq hb q hjq ha)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
