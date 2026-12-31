module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCentralHalfCoRadialFresh
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

/-!
| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.5, pp. 60–61 | `centralHalf_coRadial_turn_suffix` | PROVED |

The table records the initial stub status. `centralHalf_coRadial_turn_suffix` is now **PROVED**
(Flocchini et al., arXiv Lemma 5.3.5 pp. 60–61, the Co-radial turns after the Half-disk exit):
from `CentralHalfTurnReady` the concrete event run has safe Looks up to time `t`, or an entry
(`centralHalfEntry`) occurs by time `t`. No fairness, no `GenSpec`.

Proof notes. Induction on the residual-path invariant `CentralHalfTurnInvariant` relative to the
ready configuration (`x₀ = posAt start`). It holds at the start (`chts_init`): the only nontrivial
path is the pending Half-disk turn `s`, whose root points equal its old position, and a closest
co-radial robot is not its ray anchor. A fresh Look keeps it by the sibling contract
`centralHalf_coRadial_turn_fresh` (the algorithm runs procedure Co-radial: not Regular by the
supplied `regular_onSEC` and the kept `SED/3` witness, not Pre-regular by `preRegular_not_inSED3`,
not Central, not Half-disk); other events shrink the paths to residual segments with the same
destination (`coRadial_event_residual`), which keeps it (`chts_shrink`, adapted from
`AsyncCircleCoRadialShrink`; the exceptional side description is kept by subset). The disk is kept
by the exterior positions (`chts_sed_keep`, from `chg_sed_sub`) and Half-disk is excluded by an
anchor on each original ray (`chts_fixed_disk`, adapted from `coRadial_fixed_disk`). If
co-radiality vanishes, every nontrivial path lies in `SED/3` from an interior position and no two
paths share a ray (`root_endpoint`), which is an entry. Look safety uses `overlap`, `order` and the
injectivity of the ready positions (`hD`). Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Rays through a point away from the centre compose. -/
theorem chts_ray_trans {S : Finset P} {a b d : P} (hb : b ≠ center S)
    (hab : CftRay S a b) (hbd : CftRay S b d) : CftRay S a d :=
  hab.trans hbd (fun h => (hb (sub_eq_zero.mp h)).elim)

/-- The minimum positive gap is nonnegative. -/
theorem chts_minGap_nonneg (S : Finset P) : 0 ≤ minGap S := by
  unfold minGap
  dsimp only
  split
  · rename_i h
    exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2.le
  · exact le_rfl

/-- Two nonzero vectors on one ray lie on the same side of every line through the origin. -/
theorem chts_cross_sameRay {v a b : P} (h : SameRay ℝ a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hle : cross v b ≤ 0) : cross v a ≤ 0 := by
  obtain ⟨r₁, r₂, h₁, h₂, e⟩ := h.exists_pos ha hb
  have he := congrArg (cross v) e
  rw [ch4_cross_smul_right, ch4_cross_smul_right] at he
  by_contra hc
  have h3 := mul_pos h₁ (not_le.1 hc)
  have h4 := mul_nonpos_of_nonneg_of_nonpos h₂.le hle
  linarith

/-- The smallest enclosing disk is kept when its circle points stay and no point leaves it. -/
theorem chts_sed_keep {S T : Finset P} (hS : S.Nonempty) (hT : T.Nonempty)
    (hcov : ∀ y ∈ T, dist y (center S) ≤ radius S)
    (hsec : ∀ y ∈ S, OnSEC S y → y ∈ T) :
    center T = center S ∧ radius T = radius S := by
  classical
  have hSED := isSED_center hS
  have hE : IsSED (S.filter (OnSEC S)) (center S) (radius S) :=
    chg_sed_sub hSED (Finset.filter_subset _ _)
      (fun y hy hd => Finset.mem_filter.mpr ⟨hy, hd⟩)
  have key : IsSED T (center S) (radius S) := by
    refine ⟨hcov, fun c' ρ' hc' => hE.2 c' ρ' (fun y hy => ?_)⟩
    obtain ⟨hyS, hyon⟩ := Finset.mem_filter.mp hy
    exact hc' y (hsec y hyS hyon)
  obtain ⟨h1, h2⟩ := isSED_unique (isSED_center hT) key
  exact ⟨h1, h2⟩

/-- The side description of the pending turn passes to subsets. -/
theorem chts_side_sub {n : ℕ} {S : Finset P} {x₀ : Fin n → P} {s : Fin n} {A B : Set P}
    (h : CentralHalfTurnSide S x₀ s A) (hBA : B ⊆ A) : CentralHalfTurnSide S x₀ s B := by
  obtain ⟨w, hw, hl, hab, hk, hall⟩ := h
  exact ⟨w, hw, hl, hab, hk, fun q hq => hall q (hBA hq)⟩

/-- Residual paths keep the invariant without a new Look (adapted from
`coRadial_shrink_invariant`). -/
theorem chts_shrink {n : ℕ} {S : Finset P} {x₀ x x' : Fin n → P} {s : Fin n}
    {p p' : Fin n → Set P}
    (h : CentralHalfTurnInvariant S x₀ x s p)
    (h₀ : Function.Injective x₀) (h₀away : ∀ i, x₀ i ≠ center S)
    (hm₀ : ∀ i, x i ∈ p i) (hm : ∀ i, x' i ∈ p' i) (hs : ∀ i, p' i ⊆ p i)
    (hr : ∀ i, p' i = {x' i} ∨
      ∃ d, p i = segment ℝ (x i) d ∧ p' i = segment ℝ (x' i) d) :
    CentralHalfTurnInvariant S x₀ x' s p' := by
  have new_mem (i : Fin n) : x' i ∈ p i := hs i (hm i)
  have new_away (i : Fin n) : x' i ≠ center S := h.away i _ (new_mem i)
  refine
    { away := fun i q hq => h.away i q (hs i hq)
      bounds := fun i q hq => h.bounds i q (hs i hq)
      exterior := ?_
      inner := fun i hi => (hs i).trans (h.inner i hi)
      anchors := fun i hi q hq => h.anchors i hi q (hs i hq)
      angle_bound := ?_
      overlap := fun i j hij q hq z hz => h.overlap i j hij q (hs i hq) z (hs j hz)
      order := fun i j hij hlt q hq hqr z hz hzr =>
        h.order i j hij hlt q (hs i hq) hqr z (hs j hz) hzr
      root_endpoint := ?_
      turn_closest := ?_
      active := ?_ }
  · intro i hi
    have hp := h.exterior i hi
    have he : x' i = x₀ i := by
      simpa only [hp, Set.mem_singleton_iff] using new_mem i
    apply Set.Subset.antisymm
    · simpa only [hp] using hs i
    · exact Set.singleton_subset_iff.mpr (he ▸ hm i)
  · intro i
    rcases h.angle_bound i with h1 | ⟨his, hside⟩
    · exact Or.inl fun q hq => h1 q (hs i hq)
    · exact Or.inr ⟨his, chts_side_sub hside (hs i)⟩
  · intro i q hq hqr z hz hzr
    have he := h.root_endpoint i q (hs i hq) hqr z (hs i hz) hzr
    rcases hr i with hp' | ⟨d, hp, hp'⟩
    · simpa only [hp', Set.mem_singleton_iff] using hz
    · have hx' : x' i ∈ segment ℝ (x i) d := hp ▸ new_mem i
      have hx : x i ∈ segment ℝ (x' i) d := by
        simpa only [he, hp'] using hz
      have h₁ := dist_add_dist_of_mem_segment hx'
      have h₂ := dist_add_dist_of_mem_segment hx
      rw [dist_comm (x' i) (x i)] at h₂
      have hz' : dist (x i) (x' i) = 0 := by linarith
      exact he.trans (dist_eq_zero.mp hz')
  · intro i q hq hqr hir j hij hsame
    have hei : x' i = x i := h.root_endpoint i q (hs i hq) hqr _ (new_mem i) hir
    have hjr := (h.overlap i j hij.symm _ (new_mem i) _ (new_mem j) hsame).2
    have hjold : CftRay S (x₀ j) (x j) := by
      by_contra hn
      have he := h.root_endpoint j _ (hm₀ j) hn _ (new_mem j) hjr
      exact hn (he ▸ hjr)
    have hiold : CftRay S (x₀ i) (x i) := hei ▸ hir
    have hsame' : CftRay S (x' i) (x j) :=
      chts_ray_trans (new_away j) hsame (chts_ray_trans (h₀away j) hjr.symm hjold)
    have hold := h.turn_closest i q (hs i hq) hqr hiold j hij (hei ▸ hsame')
    have horig : CftRay S (x₀ i) (x₀ j) :=
      chts_ray_trans (new_away j) (chts_ray_trans (new_away i) hir hsame) hjr.symm
    have hlt : dist (x₀ i) (center S) < dist (x₀ j) (center S) := by
      rcases lt_trichotomy (dist (x₀ i) (center S)) (dist (x₀ j) (center S)) with hlt | he | hgt
      · exact hlt
      · have he' := horig.eq_of_norm_eq (by simpa only [dist_eq_norm] using he)
        exact (hij (h₀ (sub_left_inj.mp he')).symm).elim
      · have hrev := h.order j i horig.symm hgt _ (hm₀ j) hjold _ (hm₀ i) hiold
        exact (lt_asymm hold hrev).elim
    exact h.order i j horig hlt _ (new_mem i) hir _ (new_mem j) hjr
  · intro i
    rcases h.active i with hold | ⟨ha, hdisk⟩ | ⟨hna, hrad⟩
    · have he : x' i = x i := by
        simpa only [hold, Set.mem_singleton_iff] using new_mem i
      left
      rw [he]
      exact Set.Subset.antisymm (hold ▸ hs i) (Set.singleton_subset_iff.mpr (he ▸ hm i))
    · have hdisk' := (hs i).trans hdisk
      by_cases hin : InInt3 S (x' i)
      · exact Or.inr (Or.inl ⟨Or.inl hin, hdisk'⟩)
      by_cases he : x' i = x i
      · exact Or.inr (Or.inl ⟨he.symm ▸ ha, hdisk'⟩)
      rcases hr i with hp' | ⟨d, hp, hp'⟩
      · exact Or.inl hp'
      have hseg : x' i ∈ segment ℝ (x i) d := hp ▸ new_mem i
      by_cases hd : x' i = d
      · exact Or.inl (by simpa only [← hd, segment_same] using hp')
      have hxd : x i ∈ Metric.closedBall (center S) (radius S / 3) := hdisk (hm₀ i)
      have hdd : d ∈ Metric.closedBall (center S) (radius S / 3) :=
        hdisk (hp.symm ▸ right_mem_segment ℝ (x i) d)
      have hends : x i ≠ d := by
        intro heq
        apply he
        simpa only [← heq, segment_same, Set.mem_singleton_iff] using hseg
      have hopen := mem_openSegment_of_ne_left_right (Ne.symm he) (Ne.symm hd) hseg
      exact (hin (openSegment_subset_ball_of_ne hxd hdd hends hopen)).elim
    · exact Or.inr (Or.inr ⟨hna, fun q hq => hrad q (hs i hq)⟩)

/-- The invariant at the ready configuration: every path but the pending turn is trivial. -/
theorem chts_init {n : ℕ} {x₀ : Fin n → P} {p : Fin n → Set P} {s : Fin n}
    (h₀ : Function.Injective x₀)
    (h₀away : ∀ i, x₀ i ≠ center (Finset.univ.image x₀))
    (hcov : ∀ i, dist (x₀ i) (center (Finset.univ.image x₀)) ≤ radius (Finset.univ.image x₀))
    (hpaway : ∀ i q, q ∈ p i → q ≠ center (Finset.univ.image x₀))
    (hover : ∀ i j, i ≠ j → ∀ q ∈ p i, ∀ z ∈ p j,
      SameRay ℝ (q - center (Finset.univ.image x₀)) (z - center (Finset.univ.image x₀)) →
      SameRay ℝ (x₀ i - center (Finset.univ.image x₀)) (q - center (Finset.univ.image x₀)) ∧
      SameRay ℝ (x₀ j - center (Finset.univ.image x₀)) (z - center (Finset.univ.image x₀)))
    (hother : ∀ i, i ≠ s → p i = {x₀ i})
    (hs : p s = {x₀ s} ∨
      (ClosestCoRadial (Finset.univ.image x₀) (x₀ s) ∧
        p s ⊆ {q | InSED3 (Finset.univ.image x₀) q} ∧
        CentralHalfTurnSide (Finset.univ.image x₀) x₀ s (p s) ∧
        ∀ q ∈ p s, SameRay ℝ (x₀ s - center (Finset.univ.image x₀))
          (q - center (Finset.univ.image x₀)) → q = x₀ s)) :
    CentralHalfTurnInvariant (Finset.univ.image x₀) x₀ x₀ s p := by
  classical
  set S := Finset.univ.image x₀ with hSdef
  have memS (j : Fin n) : x₀ j ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hsing : ∀ i, p i = {x₀ i} ∨
      (i = s ∧ ClosestCoRadial S (x₀ s) ∧ p s ⊆ {q | InSED3 S q} ∧
        CentralHalfTurnSide S x₀ s (p s) ∧ ∀ q ∈ p s, CftRay S (x₀ s) q → q = x₀ s) := by
    intro i
    by_cases hi : i = s
    · rcases hs with h1 | h2
      · left; rw [hi]; exact h1
      · exact Or.inr ⟨hi, h2⟩
    · exact Or.inl (hother i hi)
  have closest_lt (hc : ClosestCoRadial S (x₀ s)) (j : Fin n) (hj : j ≠ s)
      (hr : CftRay S (x₀ s) (x₀ j)) : dist (x₀ s) (center S) < dist (x₀ j) (center S) :=
    hc.2 _ (memS j) ⟨fun he => hj (h₀ he).symm, hr⟩
  have closest_na (hc : ClosestCoRadial S (x₀ s)) : ¬ CentralHalfRayAnchor S x₀ s := by
    intro ha
    obtain ⟨y, hy, hne, hr⟩ := hc.1
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hj : j ≠ s := fun he => hne (by rw [he])
    exact (closest_lt hc j hj hr).not_ge (ha j hr)
  have root_pt (i : Fin n) (q : P) (hq : q ∈ p i) (hqr : CftRay S (x₀ i) q) : q = x₀ i := by
    rcases hsing i with h1 | ⟨rfl, -, -, -, hroot⟩
    · rw [h1] at hq; exact hq
    · exact hroot q hq hqr
  refine ⟨hpaway, ?_, ?_, ?_, ?_, ?_, hover, ?_, ?_, ?_, ?_⟩
  · intro i q hq
    rcases hsing i with h1 | ⟨rfl, -, hsub, -⟩
    · rw [h1] at hq
      rw [Set.mem_singleton_iff.mp hq]
      exact hcov i
    · have h3 : dist q (center S) ≤ radius S / 3 := hsub hq
      have h4 : 0 ≤ radius S := (dist_nonneg).trans (hcov i)
      linarith
  · intro i he
    rcases hsing i with h1 | ⟨rfl, hc, -⟩
    · exact h1
    · exfalso
      obtain ⟨y, hy, hne, hr⟩ := hc.1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      have hlt := closest_lt hc j (fun e => hne (by rw [e])) hr
      have hb := hcov j
      have he' : dist (x₀ i) (center S) = radius S := he
      linarith
  · intro i hi3
    rcases hsing i with h1 | ⟨rfl, -, hsub, -⟩
    · rw [h1]
      intro q hq
      rw [Set.mem_singleton_iff.mp hq]
      exact hi3
    · exact hsub
  · intro i ha q hq
    rcases hsing i with h1 | ⟨rfl, hc, -⟩
    · rw [h1, Set.mem_singleton_iff] at hq
      rw [hq]
    · exact (closest_na hc ha).elim
  · intro i
    rcases hsing i with h1 | ⟨rfl, -, -, hside, -⟩
    · left
      intro q hq
      rw [h1, Set.mem_singleton_iff] at hq
      rw [hq]
      have h0 : theta S (x₀ i) (x₀ i) = 0 := by
        unfold theta
        exact EuclideanGeometry.angle_self_of_ne (h₀away i)
      rw [h0]
      exact div_nonneg (chts_minGap_nonneg S) (by norm_num)
    · exact Or.inr ⟨rfl, hside⟩
  · intro i j _ hlt q hq hqr z hz hzr
    rw [root_pt i q hq hqr, root_pt j z hz hzr]
    exact hlt
  · intro i q _ _ z hz hzr
    exact root_pt i z hz hzr
  · intro i q hq hn _ j hj hr
    rcases hsing i with h1 | ⟨rfl, hc, -⟩
    · rw [h1, Set.mem_singleton_iff] at hq
      subst hq
      exact (hn SameRay.rfl).elim
    · exact closest_lt hc j hj hr
  · intro i
    rcases hsing i with h1 | ⟨rfl, hc, hsub, -⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨Or.inr ⟨SameRay.rfl, closest_na hc⟩, hsub⟩)

/-- Retaining the old circle points keeps the disk; an anchor on each original ray keeps the set
outside the Half-disk class (adapted from `coRadial_fixed_disk`). -/
theorem chts_fixed_disk {n : ℕ} (hn : 5 ≤ n) {x₀ x : Fin n → P} {s : Fin n} {p : Fin n → Set P}
    (h₀ : ¬ IsHalfDisk (Finset.univ.image x₀))
    (h₀away : ∀ i, x₀ i ≠ center (Finset.univ.image x₀))
    (hm : ∀ i, x i ∈ p i) (h : CentralHalfTurnInvariant (Finset.univ.image x₀) x₀ x s p) :
    center (Finset.univ.image x) = center (Finset.univ.image x₀) ∧
    radius (Finset.univ.image x) = radius (Finset.univ.image x₀) ∧
    ¬ IsHalfDisk (Finset.univ.image x) := by
  classical
  set S₀ := Finset.univ.image x₀ with hS₀
  have hS₀ne : S₀.Nonempty :=
    ⟨x₀ ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hSne : (Finset.univ.image x).Nonempty :=
    ⟨x ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨hc, hr⟩ := chts_sed_keep hS₀ne hSne
    (by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact h.bounds i (x i) (hm i))
    (by
      intro y hy hon
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      have hx := hm i
      rw [h.exterior i hon] at hx
      have hx' : x i = x₀ i := hx
      rw [← hx']
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨hc, hr, ?_⟩
  rintro ⟨v, hv0, hv⟩
  apply h₀
  refine ⟨v, hv0, ?_⟩
  intro y hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
  have hne : ∀ j, x₀ j - center S₀ ≠ 0 := fun j => sub_ne_zero.2 (h₀away j)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j => CftRay S₀ (x₀ i) (x₀ j))
    (fun j => dist (x₀ j) (center S₀))
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, SameRay.refl (x₀ i - center S₀)⟩⟩
  have hia : CftRay S₀ (x₀ i) (x₀ a) := (Finset.mem_filter.1 ha).2
  have hanchor : CentralHalfRayAnchor S₀ x₀ a := by
    intro j hj
    exact hmax j (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hia.trans hj (fun h0 => absurd h0 (hne a))⟩)
  have hxa : CftRay S₀ (x₀ a) (x a) := h.anchors a hanchor (x a) (hm a)
  have hxa0 : x a - center S₀ ≠ 0 := sub_ne_zero.2 (h.away a (x a) (hm a))
  have h1 : cross v (x a - center S₀) ≤ 0 := by
    have := hv (x a) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rwa [hc] at this
  have h2 := chts_cross_sameRay hxa (hne a) hxa0 h1
  exact chts_cross_sameRay hia (hne i) (hne a) h2

/-- From the end of the radial prefix, the concrete event run has safe Looks up to entry. -/
theorem centralHalf_coRadial_turn_suffix {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path)
    (start t : ℕ) (hst : start ≤ t)
    (hD : ∀ u ≤ t, ∀ i j, i ≠ j → Disjoint (path u i) (path u j))
    (hstart : CentralHalfTurnReady r path start)
    (regular_onSEC : ∀ {S : Finset P} {a b : P},
      a ∈ S → b ∈ S → Antipodal S a b → ¬ IsHalfDisk S → IsRegular S →
        ∀ q ∈ S, OnSEC S q) :
    centralHalfSafe r path t ∨ ∃ u ≤ t, centralHalfEntry r path u := by
  classical
  by_cases hexit : ∃ u ≤ t, centralHalfEntry r path u
  · exact Or.inr hexit
  left
  let x₀ := r.posAt start
  let S := Finset.univ.image x₀
  have hmem (u : ℕ) (i : Fin n) : r.posAt u i ∈ cfgAt r u :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hinj (u : ℕ) (hut : u ≤ t) : Function.Injective (r.posAt u) := by
    intro i j heq
    by_contra hij
    apply Set.disjoint_left.mp (hD u hut i j hij) (laws.pos_mem u i)
    rw [heq]
    exact laws.pos_mem u j
  have hcard (u : ℕ) (hut : u ≤ t) : 5 ≤ (cfgAt r u).card := by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ (hinj u hut), Finset.card_fin]
    exact hn
  obtain ⟨-, hhalf0, hR0, ⟨k₀, hk0⟩, ⟨a₀, b₀, hab0⟩, hpaway, hover, hcase⟩ := hstart
  have hhalf₀ : ¬ IsHalfDisk S := hhalf0
  have hR : 0 < radius S := hR0
  have hk₀ : InSED3 S (x₀ k₀) := hk0
  have hab₀ : Antipodal S (x₀ a₀) (x₀ b₀) := hab0
  have h₀ : Function.Injective x₀ := hinj start hst
  have h₀away (i : Fin n) : x₀ i ≠ center S := hpaway i _ (laws.pos_mem start i)
  have hSne : S.Nonempty := ⟨x₀ ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hcov (i : Fin n) : dist (x₀ i) (center S) ≤ radius S :=
    (isSED_center hSne).1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨s, hother, hs⟩ : ∃ s : Fin n, (∀ i, i ≠ s → path start i = {x₀ i}) ∧
      (path start s = {x₀ s} ∨
        (ClosestCoRadial S (x₀ s) ∧ path start s ⊆ {q | InSED3 S q} ∧
          CentralHalfTurnSide S x₀ s (path start s) ∧
          ∀ q ∈ path start s, SameRay ℝ (x₀ s - center S) (q - center S) → q = x₀ s)) := by
    rcases hcase with hall | ⟨s, hot, hcl, hsub, hside, hroot⟩
    · exact ⟨⟨0, by omega⟩, fun i _ => hall i, Or.inl (hall _)⟩
    · exact ⟨s, hot, Or.inr ⟨hcl, hsub, hside, hroot⟩⟩
  let Inv (u : ℕ) := CentralHalfTurnInvariant S x₀ (r.posAt u) s (path u)
  have hinit : Inv start :=
    chts_init (x₀ := x₀) (p := path start) (s := s) h₀ h₀away hcov hpaway hover hother hs
  have hmatch_anchor (i : Fin n) (h : ¬ CentralHalfRayAnchor S x₀ i) :
      ∃ j, CentralHalfRayAnchor S x₀ j ∧ CftRay S (x₀ i) (x₀ j) ∧ i ≠ j := by
    let E := (Finset.univ : Finset (Fin n)).filter fun j => CftRay S (x₀ i) (x₀ j)
    have he : E.Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameRay.refl _⟩⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image E (fun k => dist (x₀ k) (center S)) he
    have hr : CftRay S (x₀ i) (x₀ j) := (Finset.mem_filter.mp hj).2
    have ha : CentralHalfRayAnchor S x₀ j := by
      intro k hk
      exact hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hr.trans hk (fun hz => (h₀away j (sub_eq_zero.mp hz)).elim)⟩)
    exact ⟨j, ha, hr, fun heq => h (heq.symm ▸ ha)⟩
  have hclass (u : ℕ) (hut : u ≤ t) (I : Inv u) :
      (center (cfgAt r u) = center S ∧ radius (cfgAt r u) = radius S) ∧
      ¬ IsRegular (cfgAt r u) ∧ ¬ IsPreRegular (cfgAt r u) ∧
      ¬ IsCentral (cfgAt r u) ∧ ¬ IsHalfDisk (cfgAt r u) ∧ IsCoRadial (cfgAt r u) := by
    obtain ⟨hc, hr, hh⟩ := chts_fixed_disk (x₀ := x₀) hn hhalf₀ h₀away (laws.pos_mem u) I
    change center (cfgAt r u) = center S at hc
    change radius (cfgAt r u) = radius S at hr
    change ¬ IsHalfDisk (cfgAt r u) at hh
    have hk : dist (r.posAt u k₀) (center S) ≤ radius S / 3 :=
      I.inner k₀ hk₀ (laws.pos_mem u k₀)
    have hxa : r.posAt u a₀ = x₀ a₀ := by
      simpa only [I.exterior a₀ hab₀.1, Set.mem_singleton_iff] using laws.pos_mem u a₀
    have hxb : r.posAt u b₀ = x₀ b₀ := by
      simpa only [I.exterior b₀ hab₀.2.1, Set.mem_singleton_iff] using laws.pos_mem u b₀
    have hAnt : Antipodal (cfgAt r u) (r.posAt u a₀) (r.posAt u b₀) := by
      obtain ⟨h1, h2, h3⟩ := hab₀
      refine ⟨?_, ?_, ?_⟩
      · show dist (r.posAt u a₀) (center (cfgAt r u)) = radius (cfgAt r u)
        rw [hc, hr, hxa]; exact h1
      · show dist (r.posAt u b₀) (center (cfgAt r u)) = radius (cfgAt r u)
        rw [hc, hr, hxb]; exact h2
      · rw [hc, hxa, hxb]; exact h3
    have hnr : ¬ IsRegular (cfgAt r u) := by
      intro H
      have hon := regular_onSEC (hmem u a₀) (hmem u b₀) hAnt hh H _ (hmem u k₀)
      have hon' : dist (r.posAt u k₀) (center (cfgAt r u)) = radius (cfgAt r u) := hon
      rw [hc, hr] at hon'
      linarith
    have hnp : ¬ IsPreRegular (cfgAt r u) := by
      intro H
      apply preRegular_not_inSED3 (hcard u hut) H _ (hmem u k₀)
      show dist (r.posAt u k₀) (center (cfgAt r u)) ≤ radius (cfgAt r u) / 3
      rw [hc, hr]
      exact hk
    have hc' : ¬ IsCentral (cfgAt r u) := by
      intro H
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp H
      exact I.away i _ (laws.pos_mem u i) (hi.trans hc)
    have nonAnchor (i : Fin n) (hi : CftRay S (x₀ i) (r.posAt u i))
        (hna : ¬ CentralHalfRayAnchor S x₀ i) : IsCoRadial (cfgAt r u) := by
      obtain ⟨j, ha, hray, hij⟩ := hmatch_anchor i hna
      have hj := I.anchors j ha _ (laws.pos_mem u j)
      have hsame := hi.symm.trans (hray.trans hj (fun hz => (h₀away j (sub_eq_zero.mp hz)).elim))
        (fun hz => (h₀away i (sub_eq_zero.mp hz)).elim)
      refine ⟨_, hmem u i, _, hmem u j, fun he => hij (hinj u hut he), ?_⟩
      simpa only [hc] using hsame
    have hco' : IsCoRadial (cfgAt r u) := by
      by_contra hnot
      have hp (i : Fin n) : path u i = {r.posAt u i} ∨
          InInt3 (cfgAt r u) (r.posAt u i) ∧ path u i ⊆ {q | InSED3 (cfgAt r u) q} := by
        rcases I.active i with h | ⟨h | ⟨hs', hna⟩, hsub⟩ | ⟨hna, hs'⟩
        · exact Or.inl h
        · right
          simpa only [InInt3, InSED3, hc, hr] using And.intro h hsub
        · exact (hnot (nonAnchor i hs' hna)).elim
        · exact (hnot (nonAnchor i (hs' _ (laws.pos_mem u i)).1 hna)).elim
      have hang : ∀ i j, i ≠ j → ∀ a ∈ path u i, ∀ b ∈ path u j,
          ¬ SameRay ℝ (a - center (cfgAt r u)) (b - center (cfgAt r u)) := by
        intro i j hij a ha b hb hab
        have hab' : CftRay S a b := by
          simpa only [hc] using hab
        obtain ⟨hia, hjb⟩ := I.overlap i j hij a ha b hb hab'
        have root (k : Fin n) (q : P) (hq : q ∈ path u k)
            (hs' : CftRay S (x₀ k) q) : CftRay S (x₀ k) (r.posAt u k) := by
          by_contra hnq
          exact hnq ((I.root_endpoint k _ (laws.pos_mem u k) hnq q hq hs') ▸ hs')
        have ha' := (root i a ha hia).symm.trans hia
          (fun hz => (h₀away i (sub_eq_zero.mp hz)).elim)
        have hb' := hjb.symm.trans (root j b hb hjb)
          (fun hz => (h₀away j (sub_eq_zero.mp hz)).elim)
        have hsame := (ha'.trans hab'
          (fun hz => (I.away i a ha (sub_eq_zero.mp hz)).elim)).trans hb'
          (fun hz => (I.away j b hb (sub_eq_zero.mp hz)).elim)
        apply hnot
        refine ⟨_, hmem u i, _, hmem u j, fun he => hij (hinj u hut he), ?_⟩
        simpa only [hc] using hsame
      exact hexit ⟨u, hut, Or.inl ⟨hnr, hnp, hc', hh, hnot, hp, hang⟩⟩
    exact ⟨⟨hc, hr⟩, hnr, hnp, hc', hh, hco'⟩
  have hlook (u : ℕ) (hut : u ≤ t) (I : Inv u) (i : Fin n)
      (hi : (r.state u).phase i = .idle) (he : r.ev u = .look i) :
      r.posAt (u + 1) = r.posAt u ∧
        path (u + 1) = Function.update (path u) i (path (u + 1) i) ∧
        CentralHalfTurnInvariant S x₀ (r.posAt u) s
          (Function.update (path u) i (path (u + 1) i)) := by
    obtain ⟨⟨hc, hr⟩, hnr, hnp, hnc, hnh, hco'⟩ := hclass u hut I
    obtain ⟨hs', hpath⟩ := coRadial_look_update r path laws.idle laws.moving laws.looked he hi
    refine ⟨hs', hpath, centralHalf_coRadial_turn_fresh (x₀ := x₀) I h₀ h₀away
      (laws.pos_mem u) hco' hc hr hR i (laws.idle u i hi) ?_ ?_⟩
    · rw [← hs']
      exact laws.pos_mem (u + 1) i
    · have hd := (laws.fresh u i hi he).2
      simp only [genDest, genStep, ite_eq_right hnr, ite_eq_right hnp, ite_eq_right hnc,
        ite_eq_right hnh, ite_eq_left hco'] at hd
      exact hd
  have hstep (u : ℕ) (hut : u ≤ t) (I : Inv u) : Inv (u + 1) := by
    by_cases H : ∃ i, r.ev u = .look i ∧ (r.state u).phase i = .idle
    · obtain ⟨i, he, hi⟩ := H
      obtain ⟨hs', hpath, Hnew⟩ := hlook u hut I i hi he
      change CentralHalfTurnInvariant S x₀ (r.posAt (u + 1)) s (path (u + 1))
      rw [hs']
      rwa [← hpath] at Hnew
    · exact chts_shrink I h₀ h₀away (laws.pos_mem u) (laws.pos_mem (u + 1))
        (fun i => laws.shrink u i (fun hi => H ⟨i, hi⟩))
        (fun i => coRadial_event_residual r path laws.idle laws.moving laws.looked
          (fun hi => H ⟨i, hi⟩))
  have hall (k : ℕ) : start + k ≤ t → Inv (start + k) := by
    induction k with
    | zero => intro _; exact hinit
    | succ k ih =>
      intro hk
      exact hstep (start + k) (by omega) (ih (by omega))
  have ht : Inv t := by
    have h := hall (t - start) (by omega)
    rwa [Nat.add_sub_of_le hst] at h
  unfold centralHalfSafe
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
  · exact hij (h₀ (sub_left_inj.mp (hr.eq_of_norm_eq (by
      simpa only [dist_eq_norm] using h))))
  · exact lt_irrefl _ (I.order i j hr.symm h q hiq hb q hjq ha)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
