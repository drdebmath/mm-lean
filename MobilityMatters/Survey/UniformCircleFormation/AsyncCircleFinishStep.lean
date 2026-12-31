module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFinishTransport
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CjExtNonempty
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFinishChord
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFlsEvent

@[expose] public section

/-!
# UCF ASYNC (#1002 C): one event preserves the finish-line invariant

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 | `finish_line_window_step` | PROVED (with `fls_chord_disjoint`, #1040, AsyncCircleFinishChord.lean) |

Proof notes. Two cases on the event at `s`.

* A fresh *Look* of robot `i` (`fls_look_case`): no robot moves (`fls_look_pos`) and every other
  path shrinks. The configuration is Valid, Ready, not Central, not Pre-regular (`#992`
  `preRegular_not_inSED3` with a point of `SED/3` from `hactive`), so the destination is given by
  `readyDest` (`fls_dest`): stay, a radial move to the anti-footprint, or the reachable chord to
  the finish target. A radial path stays on the old ray of `i`; a reachable chord misses the
  current rays of the other robots (`ReachesFinish`) and, by the stub `fls_chord_disjoint`, the
  actual chords of the robots moving to their finish lines.
* Otherwise every path shrinks (`fls_move_case`). Each robot stays inside its own old path, which
  is an actual segment from its position; the angles swept by the robots are disjoint closed
  intervals (`finish_sector_segment`), so the anchored clockwise order is kept (`fls_iv`) and
  `finish_order_transport` gives Valid, Ready, the same disk and the same finish points. A robot
  that moves had phase `moving y` and keeps it or becomes idle (`fls_event`), so its new path is
  `[q, y] ⊆ [q, X]` for the same endpoint `X` (`Wbtw.trans_left_right`; for a radial move the
  anti-footprint is unchanged, `fls_antiFoot_ray`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The finish-line window invariant at time `s` for a run `r`, finish rule `Fs` and path family `path`. The configuration `cfgAt r s` is valid and ready and not central; points on the paths of distinct robots lie on no common ray from the centre; and each robot's path is either the singleton of its position or, for an interior point, is contained in the segment from its position to its finish target or to its anti-footprint. -/
structure FinishLineWindowState {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (Fs : FinishRule)
    (path : ℕ → Fin n → Set P) (s : ℕ) : Prop where
  valid : IsValid (cfgAt r s)
  ready : IsReady (cfgAt r s)
  noncentral : ¬ IsCentral (cfgAt r s)
  rays : ∀ i j, i ≠ j → ∀ x ∈ path s i, ∀ y ∈ path s j,
    ¬ SameRay ℝ (x - center (cfgAt r s)) (y - center (cfgAt r s))
  bounded : ∀ i, path s i = {r.posAt s i} ∨
    r.posAt s i ∈ intPts (cfgAt r s) ∧
      (path s i ⊆ segment ℝ (r.posAt s i) (finishTarget Fs (cfgAt r s) (r.posAt s i)) ∨
        path s i ⊆ segment ℝ (r.posAt s i) (antiFoot (cfgAt r s) (r.posAt s i)))

/-! ## Elementary facts -/

/-- If two points `w` and `z` have the same clockwise angle `cw c e` from centre `c` relative to reference `e`, then their displacement vectors from `c` lie on the same ray. -/
theorem fls_cw_sameRay {c e w z : P} (h : cw c e w = cw c e z) : SameRay ℝ (w - c) (z - c) :=
  fcd_cw_sameRay h

/-- A nonempty configuration `S` has a nonempty set of extreme points `extPts S`. -/
theorem fls_ext_nonempty {S : Finset P} (h : S.Nonempty) : (extPts S).Nonempty :=
  fcd_ext_nonempty h

/-- A point `x` belongs to the configuration `cfgAt r t` at time `t` exactly when it is the position `r.posAt t j` of some robot `j`. -/
theorem fls_mem_cfg {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {t : ℕ} {x : P} : x ∈ cfgAt r t ↔ ∃ j, r.posAt t j = x := by
  simp only [cfgAt, Finset.mem_image, Finset.mem_univ, true_and]

/-- If the positions `r.posAt t` are injective at time `t`, then the configuration `cfgAt r t` has exactly `n` points, one for each robot. -/
theorem fls_card {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {t : ℕ} (hI : Function.Injective (r.posAt t)) : (cfgAt r t).card = n := by
  unfold cfgAt
  rw [Finset.card_image_of_injective _ hI, Finset.card_univ, Fintype.card_fin]

/-- Let `a` lie on the ray from `c` through `p` at positive scalar multiple `m` of `p - c`. Any point `u` on the segment from `p` to `a` also lies on that ray: `u - c` is a positive scalar multiple `t` of `p - c`. -/
theorem fls_ray_pt {c p a u : P} {m : ℝ} (hm : 0 < m) (ha : a = c + m • (p - c))
    (hu : u ∈ segment ℝ p a) : ∃ t : ℝ, 0 < t ∧ u - c = t • (p - c) := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hu
  refine ⟨α + β * m, ?_, ?_⟩
  · rcases eq_or_lt_of_le hβ with h | h
    · rw [← h] at hab ⊢
      linarith
    · have := mul_pos h hm
      linarith
  · subst ha
    obtain rfl : α = 1 - β := by linarith
    module

/-- The anti-footprint of `p` in configuration `S` is the point on the ray from `center S` through `p` at distance `radius S / 3` from the centre, written as `center S + (radius S / 3 / dist p (center S)) • (p - center S)`. -/
theorem fls_antiFoot_eq (S : Finset P) (p : P) :
    antiFoot S p = center S + (radius S / 3 / dist p (center S)) • (p - center S) := rfl

/-- For a configuration `S` of positive radius and a point `p` different from the centre, the anti-footprint `antiFoot S p` is at distance exactly `radius S / 3` from `center S`. -/
theorem fls_antiFoot_dist {S : Finset P} (hr : 0 < radius S) {p : P} (hp : p ≠ center S) :
    dist (antiFoot S p) (center S) = radius S / 3 := by
  have hd : 0 < dist p (center S) := dist_pos.2 hp
  have hd' : dist p (center S) ≠ 0 := hd.ne'
  have hv : antiFoot S p - center S = (radius S / 3 / dist p (center S)) • (p - center S) := by
    rw [fls_antiFoot_eq, add_sub_cancel_left]
  rw [dist_eq_norm, hv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (div_pos hr (by norm_num)) hd), ← dist_eq_norm]
  field_simp

/-- For a configuration `S` of positive radius and a point `p` different from the centre, the anti-footprint `antiFoot S p` has the same clockwise angle from `center S` relative to `e` as `p`, and is itself different from `center S`. -/
theorem fls_antiFoot_cw {S : Finset P} (hr : 0 < radius S) {e p : P} (hp : p ≠ center S) :
    cw (center S) e (antiFoot S p) = cw (center S) e p ∧ antiFoot S p ≠ center S :=
  fcd_antiFoot_cw hr hp

/-- The anti-footprint depends only on the ray from the centre: if `q` lies on the same ray from `center S` as `x`, at positive scalar multiple `t`, then `antiFoot S q = antiFoot S x`. -/
theorem fls_antiFoot_ray (S : Finset P) {x : P} (hx : x ≠ center S) {t : ℝ} (ht : 0 < t)
    {q : P} (hq : q - center S = t • (x - center S)) : antiFoot S q = antiFoot S x := by
  have hd : 0 < dist x (center S) := dist_pos.2 hx
  have hd' : dist x (center S) ≠ 0 := hd.ne'
  have ht' : t ≠ 0 := ht.ne'
  have hdq : dist q (center S) = t * dist x (center S) := by
    rw [dist_eq_norm, hq, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm]
  rw [fls_antiFoot_eq S q, fls_antiFoot_eq S x, hdq, hq, smul_smul]
  congr 2
  field_simp

/-- In a non-co-radial configuration `S`, every point `x` of `S` that is not extreme lies in the same sector as itself, with respect to the centre and the extreme points. -/
theorem fls_sameSector_self {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S)
    (hxE : x ∉ extPts S) : SameSector (center S) (extPts S) x x := by
  left
  intro e he
  rw [fc_cw_self]
  rcases lt_or_eq_of_le (fc_cw_mem (center S) x e).1 with h | h
  · exact h
  · exact absurd (fc_inj hC hx (fc_ext_mem he).1 h.symm) (fun h' => hxE (by rw [h']; exact he))

/-- For a reference extreme point `e ∈ E`, sector membership is determined by the clockwise angle from `c`: if `y` and `y'` have the same angle `cw c e`, then `x` is in the same sector as `y` exactly when it is in the same sector as `y'`. -/
theorem fls_sameSector_congr {c e : P} {E : Finset P} (he : e ∈ E) {x y y' : P}
    (h : cw c e y = cw c e y') : SameSector c E x y ↔ SameSector c E x y' :=
  fcd_sameSector_congr he h

/-- Two closed intervals that are disjoint are ordered the same way at both pairs of ends. -/
theorem fls_iv {a a' b b' : ℝ}
    (h : ∀ t, t ∈ Set.Icc (min a a') (max a a') → t ∈ Set.Icc (min b b') (max b b') → False) :
    a < b ↔ a' < b' := by
  have h1 := le_max_left a a'
  have h2 := le_max_right a a'
  have h3 := min_le_left a a'
  have h4 := min_le_right a a'
  have h5 := le_max_left b b'
  have h6 := le_max_right b b'
  have h7 := min_le_left b b'
  have h8 := min_le_right b b'
  rcases lt_or_ge (max a a') (min b b') with k | k
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  rcases lt_or_ge (max b b') (min a a') with k' | k'
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  exact (h (max (min a a') (min b b')) ⟨le_max_left _ _, max_le min_le_max k⟩
    ⟨le_max_right _ _, max_le k' min_le_max⟩).elim

/-! ## The event engine -/

/-- A *Look* moves no robot. -/
theorem fls_look_pos {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (w : ℕ) (i j : Fin n) (h : r.ev w = .look i) : r.posAt (w + 1) j = r.posAt w j := by
  have hs : r.state (w + 1) = (r.state w).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv w) (r.ev w) := rfl
  unfold PlaneEventRun.posAt MobilityMatters.Assemble.PlaneEvents.ERun.pos
  rw [hs, h]
  simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
  split <;> rfl

/-- A robot that changes its position was moving to some `y`; it advances on `[pos, y]` and then
keeps moving to `y` or becomes idle. -/
theorem fls_event {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (w : ℕ) (i : Fin n) :
    r.posAt (w + 1) i = r.posAt w i ∨ ∃ y : P, (r.state w).phase i = .moving y ∧
      ((r.state (w + 1)).phase i = .idle ∨ (r.state (w + 1)).phase i = .moving y) ∧
      r.posAt (w + 1) i ∈ segment ℝ (r.posAt w i) y := dup_fls_event r w i

/-! ## The destination of a fresh Look -/

theorem fls_dest {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule} {S : Finset P}
    (hvalid : IsValid S) (hready : IsReady S) (hnc : ¬ IsCentral S)
    (hactive : (∃ x ∈ S, InInt3 S x) ∨ (∃ x ∈ intPts S, ¬ OnFinishLine Fs S x))
    {x d : P} (hd : d ∈ genDest W Fs Cr S x) :
    d = x ∨ (InInt3 S x ∧ d = antiFoot S x) ∨
      (x ∈ intPts S ∧ ReachesFinish Fs S x ∧ d = finishTarget Fs S x) := by
  have hpre : ¬ IsPreRegular S := by
    intro hP
    have hn5 := hvalid.1
    rcases hactive with ⟨y, hy, hy3⟩ | ⟨y, hy, -⟩
    · exact preRegular_not_inSED3 hn5 hP y hy (le_of_lt hy3)
    · have hyS := (fc_int_mem hy).1
      rcases hready.1 y hyS with h | h
      · exact (fc_int_mem hy).2 h
      · exact preRegular_not_inSED3 hn5 hP y hyS h
  unfold genDest orStay at hd
  split_ifs at hd with hne
  · unfold genStep at hd
    by_cases hReg : IsRegular S
    · rw [ite_eq_left hReg] at hd
      exact Or.inl (Set.mem_singleton_iff.1 hd)
    rw [ite_eq_right hReg, ite_eq_right hpre, ite_eq_right hnc, ite_eq_right hvalid.2.2.1,
      ite_eq_right hvalid.2.1, ite_eq_left ⟨hvalid, hready⟩] at hd
    unfold readyDest at hd
    by_cases h1 : ∃ y ∈ S, InInt3 S y
    · rw [ite_eq_left h1] at hd
      by_cases h2 : InInt3 S x
      · rw [ite_eq_left h2] at hd
        exact Or.inr (Or.inl ⟨h2, Set.mem_singleton_iff.1 hd⟩)
      · rw [ite_eq_right h2] at hd
        exact Or.inl (Set.mem_singleton_iff.1 hd)
    · rw [ite_eq_right h1] at hd
      have h2 : ∃ y ∈ intPts S, ¬ OnFinishLine Fs S y := hactive.resolve_left h1
      rw [ite_eq_left h2] at hd
      by_cases h3 : x ∈ intPts S ∧ ReachesFinish Fs S x
      · rw [ite_eq_left h3] at hd
        exact Or.inr (Or.inr ⟨h3.1, h3.2, Set.mem_singleton_iff.1 hd⟩)
      · rw [ite_eq_right h3] at hd
        exact Or.inl (Set.mem_singleton_iff.1 hd)
  · exact Or.inl (Set.mem_singleton_iff.1 hd)

/-! ## A fresh Look -/

theorem fls_look_case {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (pos_mem : ∀ t i, r.posAt t i ∈ path t i)
    (seg : ∀ t j, ∃ d, path t j = segment ℝ (r.posAt t j) d)
    {s : ℕ} (hI : Function.Injective (r.posAt s))
    (hstate : FinishLineWindowState r Fs path s)
    (hactive : (∃ x ∈ cfgAt r s, InInt3 (cfgAt r s) x) ∨
      (∃ x ∈ intPts (cfgAt r s), ¬ OnFinishLine Fs (cfgAt r s) x))
    (hpos : ∀ j, r.posAt (s + 1) j = r.posAt s j) (i : Fin n)
    (hsh : ∀ j, j ≠ i → path (s + 1) j ⊆ path s j)
    (hi : ∃ d ∈ genDest W Fs Cr (cfgAt r s) (r.posAt s i),
      path (s + 1) i ⊆ segment ℝ (r.posAt s i) d) :
    FinishLineWindowState r Fs path (s + 1) := by
  have hP : r.posAt (s + 1) = r.posAt s := funext hpos
  have hS : cfgAt r (s + 1) = cfgAt r s := by unfold cfgAt; rw [hP]
  have hvalid := hstate.valid
  have hready := hstate.ready
  have hcard : (cfgAt r s).card = n := fls_card hI
  have hr : 0 < radius (cfgAt r s) := ft_radius_pos hvalid
  have hmemS : ∀ j, r.posAt s j ∈ cfgAt r s := fun j => fls_mem_cfg.2 ⟨j, rfl⟩
  have hne : ∀ j, r.posAt s j ≠ center (cfgAt r s) := fun j => ft_ne_center hvalid (hmemS j)
  have hm : ∀ j, 0 < radius (cfgAt r s) / 3 / dist (r.posAt s j) (center (cfgAt r s)) :=
    fun j => div_pos (div_pos hr (by norm_num)) (dist_pos.2 (hne j))
  have hmem1 : ∀ j, r.posAt s j ∈ path (s + 1) j := fun j => by
    rw [← hpos j]; exact pos_mem (s + 1) j
  obtain ⟨d, hd, hpi⟩ := hi
  have hdc := fls_dest hvalid hready hstate.noncentral hactive hd
  -- the new path of `i` shares no ray with the old paths of the others
  have hnew : ∀ w ∈ path (s + 1) i, ∀ k, k ≠ i → ∀ y ∈ path s k,
      ¬ SameRay ℝ (w - center (cfgAt r s)) (y - center (cfgAt r s)) := by
    intro w hw k hki y hy hwy
    have hw' := hpi hw
    rcases hdc with hdx | ⟨_, hdx⟩ | ⟨hxint, hreach, hdx⟩
    · rw [hdx, segment_same] at hw'
      rw [Set.mem_singleton_iff.1 hw'] at hwy
      exact hstate.rays i k (Ne.symm hki) _ (pos_mem s i) y hy hwy
    · rw [hdx] at hw'
      obtain ⟨t, ht, hwt⟩ := fls_ray_pt (hm i) (fls_antiFoot_eq _ _) hw'
      have hw0 : w - center (cfgAt r s) ≠ 0 := by
        rw [hwt]; exact smul_ne_zero ht.ne' (sub_ne_zero.2 (hne i))
      have h1 : SameRay ℝ (r.posAt s i - center (cfgAt r s)) (w - center (cfgAt r s)) := by
        rw [hwt]; exact SameRay.sameRay_nonneg_smul_right _ ht.le
      exact hstate.rays i k (Ne.symm hki) _ (pos_mem s i) y hy
        (h1.trans hwy (fun h => absurd h hw0))
    · rw [hdx] at hw'
      have hpk : r.posAt s k ≠ r.posAt s i := fun h => hki (hI h)
      rcases hstate.bounded k with hk1 | ⟨hkint, hk2⟩
      · rw [hk1] at hy
        rw [Set.mem_singleton_iff.1 hy] at hwy
        exact hreach w hw' _ (hmemS k) hpk hwy
      · obtain ⟨dk, hdk⟩ := seg s k
        rcases hk2 with hk2 | hk2
        · have hdkm : dk ∈ segment ℝ (r.posAt s k)
              (finishTarget Fs (cfgAt r s) (r.posAt s k)) :=
            hk2 (by rw [hdk]; exact right_mem_segment ℝ _ _)
          refine fls_chord_disjoint hR hcard hvalid hready hxint hreach hkint hpk hdkm ?_ w hw' y
            (by rw [← hdk]; exact hy) hwy
          intro u hu
          exact hstate.rays i k (Ne.symm hki) _ (pos_mem s i) u (by rw [hdk]; exact hu)
        · obtain ⟨t, ht, hyt⟩ := fls_ray_pt (hm k) (fls_antiFoot_eq _ _) (hk2 hy)
          have hy0 : y - center (cfgAt r s) ≠ 0 := by
            rw [hyt]; exact smul_ne_zero ht.ne' (sub_ne_zero.2 (hne k))
          have h1 : SameRay ℝ (y - center (cfgAt r s)) (r.posAt s k - center (cfgAt r s)) := by
            rw [hyt]; exact SameRay.sameRay_nonneg_smul_left _ ht.le
          exact hreach w hw' _ (hmemS k) hpk (hwy.trans h1 (fun h => absurd h hy0))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hS]; exact hvalid
  · rw [hS]; exact hready
  · rw [hS]; exact hstate.noncentral
  · intro j k hjk x hx y hy
    rw [hS]
    by_cases hj : j = i
    · subst hj
      exact hnew x hx k (Ne.symm hjk) y (hsh k (Ne.symm hjk) hy)
    · by_cases hk : k = i
      · subst hk
        exact fun h => hnew y hy j hj x (hsh j hj hx) h.symm
      · exact hstate.rays j k hjk x (hsh j hj hx) y (hsh k hk hy)
  · intro j
    rw [hS, hP]
    by_cases hj : j = i
    · subst hj
      rcases hdc with hdx | ⟨hin, hdx⟩ | ⟨hxint, _, hdx⟩
      · left
        rw [hdx, segment_same] at hpi
        exact Set.Subset.antisymm hpi (Set.singleton_subset_iff.2 (hmem1 _))
      · right
        refine ⟨?_, Or.inr (by rw [← hdx]; exact hpi)⟩
        simp only [intPts, Finset.mem_filter]
        refine ⟨hmemS _, fun h => ?_⟩
        unfold OnSEC at h
        unfold InInt3 at hin
        linarith
      · exact Or.inr ⟨hxint, Or.inl (by rw [← hdx]; exact hpi)⟩
    · rcases hstate.bounded j with h1 | ⟨h1, h2⟩
      · left
        have h3 := hsh j hj
        rw [h1] at h3
        exact Set.Subset.antisymm h3 (Set.singleton_subset_iff.2 (hmem1 j))
      · right
        exact ⟨h1, h2.imp (fun h => (hsh j hj).trans h) (fun h => (hsh j hj).trans h)⟩

/-! ## No fresh Look: every path shrinks -/

theorem fls_move_case {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    (hR : RulesOk W Fs n) {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (pos_mem : ∀ t i, r.posAt t i ∈ path t i)
    (idle : ∀ t i, (r.state t).phase i = .idle → path t i = {r.posAt t i})
    (moving : ∀ t i d, (r.state t).phase i = .moving d →
      path t i = segment ℝ (r.posAt t i) d)
    (seg : ∀ t j, ∃ d, path t j = segment ℝ (r.posAt t j) d)
    {s : ℕ} (hI : Function.Injective (r.posAt s))
    (hI' : Function.Injective (r.posAt (s + 1)))
    (hstate : FinishLineWindowState r Fs path s)
    (hsh : ∀ j, path (s + 1) j ⊆ path s j) :
    FinishLineWindowState r Fs path (s + 1) := by
  have hvalid := hstate.valid
  have hready := hstate.ready
  have hcard : (cfgAt r s).card = n := fls_card hI
  have h5 : 5 ≤ n := by have := hvalid.1; rw [hcard] at this; exact this
  have hSn : (cfgAt r s).Nonempty := Finset.card_pos.1 (by omega)
  have hr : 0 < radius (cfgAt r s) := ft_radius_pos hvalid
  have hC : ¬ IsCoRadial (cfgAt r s) := hvalid.2.1
  obtain ⟨e, he⟩ := fls_ext_nonempty hSn
  have hmemS : ∀ j, r.posAt s j ∈ cfgAt r s := fun j => fls_mem_cfg.2 ⟨j, rfl⟩
  have hmemT : ∀ j, r.posAt (s + 1) j ∈ cfgAt r (s + 1) := fun j => fls_mem_cfg.2 ⟨j, rfl⟩
  have hne : ∀ j, r.posAt s j ≠ center (cfgAt r s) := fun j => ft_ne_center hvalid (hmemS j)
  have hqin : ∀ j, r.posAt (s + 1) j ∈ path s j := fun j => hsh j (pos_mem (s + 1) j)
  have hcorr := hR.finish_corr (cfgAt r s) hcard hvalid hready
  have hm : ∀ j, 0 < radius (cfgAt r s) / 3 / dist (r.posAt s j) (center (cfgAt r s)) :=
    fun j => div_pos (div_pos hr (by norm_num)) (dist_pos.2 (hne j))
  -- each robot stays, or moves inside its own path, within its sector and `SED/3`
  have hdesc : ∀ j, r.posAt (s + 1) j = r.posAt s j ∨
      (r.posAt s j ∈ intPts (cfgAt r s) ∧ r.posAt (s + 1) j ≠ center (cfgAt r s) ∧
        InSED3 (cfgAt r s) (r.posAt (s + 1) j) ∧
        SameSector (center (cfgAt r s)) (extPts (cfgAt r s)) (r.posAt s j) (r.posAt (s + 1) j) ∧
        segment ℝ (r.posAt s j) (r.posAt (s + 1) j) ⊆ path s j) := by
    intro j
    rcases hstate.bounded j with h1 | ⟨hint, h2⟩
    · left
      have := hqin j
      rw [h1] at this
      exact Set.mem_singleton_iff.1 this
    · right
      obtain ⟨d, hd⟩ := seg s j
      have hseg : segment ℝ (r.posAt s j) (r.posAt (s + 1) j) ⊆ path s j := by
        have hq := hqin j
        rw [hd] at hq ⊢
        exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hq
      have hxS := (fc_int_mem hint).1
      have hxE : r.posAt s j ∉ extPts (cfgAt r s) := fun h => (fc_int_mem hint).2 (fc_ext_mem h).2
      have hxin : InSED3 (cfgAt r s) (r.posAt s j) := by
        rcases hready.1 _ hxS with h | h
        · exact absurd h (fc_int_mem hint).2
        · exact h
      have hxb : r.posAt s j ∈ Metric.closedBall (center (cfgAt r s)) (radius (cfgAt r s) / 3) :=
        Metric.mem_closedBall.2 hxin
      rcases h2 with h2 | h2
      · have hF := hcorr.2 _ hint
        have hFc := fc_sec_ne hr hF
        obtain ⟨hcwF, hftc⟩ := fls_antiFoot_cw (e := e) hr hFc
        have hsecft : SameSector (center (cfgAt r s)) (extPts (cfgAt r s)) (r.posAt s j)
            (antiFoot (cfgAt r s) (Fs (cfgAt r s) (r.posAt s j))) :=
          (fls_sameSector_congr he hcwF).2 (hcorr.1.2 _ hint)
        obtain ⟨hseg1, -⟩ := finish_sector_segment hSn hr he (hne j) hftc hsecft
        have hq : r.posAt (s + 1) j ∈
            segment ℝ (r.posAt s j) (antiFoot (cfgAt r s) (Fs (cfgAt r s) (r.posAt s j))) :=
          h2 (hqin j)
        obtain ⟨hqc, hqsec⟩ := hseg1 _ hq
        have hfb : antiFoot (cfgAt r s) (Fs (cfgAt r s) (r.posAt s j)) ∈
            Metric.closedBall (center (cfgAt r s)) (radius (cfgAt r s) / 3) :=
          Metric.mem_closedBall.2 (le_of_eq (fls_antiFoot_dist hr hFc))
        have hq3 := Metric.mem_closedBall.1
          ((convex_closedBall _ _).segment_subset hxb hfb hq)
        exact ⟨hint, hqc, hq3, hqsec, hseg⟩
      · have hq := h2 (hqin j)
        obtain ⟨t, ht, hqt⟩ := fls_ray_pt (hm j) (fls_antiFoot_eq _ _) hq
        have hqc : r.posAt (s + 1) j ≠ center (cfgAt r s) := by
          intro h
          rw [h, sub_self] at hqt
          exact hne j (sub_eq_zero.1 ((smul_eq_zero.1 hqt.symm).resolve_left ht.ne'))
        have hray : SameRay ℝ (r.posAt (s + 1) j - center (cfgAt r s))
            (r.posAt s j - center (cfgAt r s)) := by
          rw [hqt]; exact SameRay.sameRay_nonneg_smul_left _ ht.le
        have hcwq := fb_cw_eq_of_sameRay (e := e) hray hqc (hne j)
        have hsec := (fls_sameSector_congr he hcwq).2 (fls_sameSector_self hC hxS hxE)
        have hfb : antiFoot (cfgAt r s) (r.posAt s j) ∈
            Metric.closedBall (center (cfgAt r s)) (radius (cfgAt r s) / 3) :=
          Metric.mem_closedBall.2 (le_of_eq (fls_antiFoot_dist hr (hne j)))
        have hq3 := Metric.mem_closedBall.1
          ((convex_closedBall _ _).segment_subset hxb hfb hq)
        exact ⟨hint, hqc, hq3, hsec, hseg⟩
  -- the map from old to new positions
  have hnon : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let g : P → P := fun x => r.posAt (s + 1) (Function.invFun (r.posAt s) x)
  have hg : ∀ j, g (r.posAt s j) = r.posAt (s + 1) j := fun j => by
    show r.posAt (s + 1) (Function.invFun (r.posAt s) (r.posAt s j)) = r.posAt (s + 1) j
    rw [Function.leftInverse_invFun hI j]
  have hbij : Set.BijOn g (cfgAt r s : Set P) (cfgAt r (s + 1) : Set P) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, rfl⟩ := fls_mem_cfg.1 (Finset.mem_coe.1 hx)
      rw [hg]
      exact Finset.mem_coe.2 (hmemT j)
    · intro x hx y hy hxy
      obtain ⟨j, rfl⟩ := fls_mem_cfg.1 (Finset.mem_coe.1 hx)
      obtain ⟨k, rfl⟩ := fls_mem_cfg.1 (Finset.mem_coe.1 hy)
      rw [hg, hg] at hxy
      rw [hI' hxy]
    · intro y hy
      obtain ⟨j, rfl⟩ := fls_mem_cfg.1 (Finset.mem_coe.1 hy)
      exact ⟨r.posAt s j, Finset.mem_coe.2 (hmemS j), hg j⟩
  have hext : ∀ x ∈ extPts (cfgAt r s), g x = x := by
    intro x hx
    obtain ⟨j, rfl⟩ := fls_mem_cfg.1 (fc_ext_mem hx).1
    rw [hg]
    rcases hdesc j with h | h
    · exact h
    · exact absurd (fc_ext_mem hx).2 (fc_int_mem h.1).2
  have hint : ∀ x ∈ intPts (cfgAt r s), g x ≠ center (cfgAt r s) ∧ InSED3 (cfgAt r s) (g x) ∧
      SameSector (center (cfgAt r s)) (extPts (cfgAt r s)) x (g x) := by
    intro x hx
    obtain ⟨j, rfl⟩ := fls_mem_cfg.1 (fc_int_mem hx).1
    rw [hg]
    rcases hdesc j with h | h
    · rw [h]
      refine ⟨hne j, ?_, fls_sameSector_self hC (hmemS j)
        (fun h' => (fc_int_mem hx).2 (fc_ext_mem h').2)⟩
      rcases hready.1 _ (hmemS j) with h' | h'
      · exact absurd h' (fc_int_mem hx).2
      · exact h'
    · exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  -- the angles swept by the robots are disjoint closed intervals
  have hsweep : ∀ j, ∀ t ∈ Set.Icc
      (min (cw (center (cfgAt r s)) e (r.posAt s j)) (cw (center (cfgAt r s)) e (r.posAt (s + 1) j)))
      (max (cw (center (cfgAt r s)) e (r.posAt s j)) (cw (center (cfgAt r s)) e (r.posAt (s + 1) j))),
      ∃ w ∈ path s j, cw (center (cfgAt r s)) e w = t := by
    intro j t ht
    rcases hdesc j with h | ⟨-, hqc, -, hsec, hseg⟩
    · rw [h, min_self, max_self] at ht
      exact ⟨r.posAt s j, pos_mem s j, (le_antisymm ht.2 ht.1).symm⟩
    · obtain ⟨-, himg⟩ := finish_sector_segment hSn hr he (hne j) hqc hsec
      have ht' : t ∈ (cw (center (cfgAt r s)) e) '' segment ℝ (r.posAt s j) (r.posAt (s + 1) j) := by
        rw [himg]; exact ht
      obtain ⟨w, hw, hwt⟩ := ht'
      exact ⟨w, hseg hw, hwt⟩
  have horder : ∀ x ∈ cfgAt r s, ∀ y ∈ cfgAt r s,
      cw (center (cfgAt r s)) e x < cw (center (cfgAt r s)) e y ↔
        cw (center (cfgAt r s)) e (g x) < cw (center (cfgAt r s)) e (g y) := by
    intro x hx y hy
    obtain ⟨j, rfl⟩ := fls_mem_cfg.1 hx
    obtain ⟨k, rfl⟩ := fls_mem_cfg.1 hy
    rw [hg, hg]
    by_cases hjk : j = k
    · subst hjk
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · refine fls_iv fun t htj htk => ?_
      obtain ⟨w, hw, hwt⟩ := hsweep j t htj
      obtain ⟨w', hw', hwt'⟩ := hsweep k t htk
      exact hstate.rays j k hjk w hw w' hw' (fls_cw_sameRay (hwt.trans hwt'.symm))
  obtain ⟨hcT, hrT, -, hvT, hreT, hFs⟩ :=
    finish_order_transport hR hcard hvalid hready he hbij hext hint horder
  have hafT : antiFoot (cfgAt r (s + 1)) = antiFoot (cfgAt r s) := by
    funext z
    rw [fls_antiFoot_eq, fls_antiFoot_eq, hcT, hrT]
  refine ⟨hvT, hreT, ?_, ?_, ?_⟩
  · intro hcen
    unfold IsCentral at hcen
    rw [hcT] at hcen
    obtain ⟨j, hj⟩ := fls_mem_cfg.1 hcen
    rcases hdesc j with h | h
    · exact hne j (h.symm.trans hj)
    · exact h.2.1 hj
  · intro j k hjk x hx y hy
    rw [hcT]
    exact hstate.rays j k hjk x (hsh j hx) y (hsh k hy)
  · intro j
    rcases hstate.bounded j with h1 | ⟨hint0, h2⟩
    · left
      have hqp : r.posAt (s + 1) j = r.posAt s j := by
        have := hqin j
        rw [h1] at this
        exact Set.mem_singleton_iff.1 this
      have h3 := hsh j
      rw [h1, ← hqp] at h3
      exact Set.Subset.antisymm h3 (Set.singleton_subset_iff.2 (pos_mem (s + 1) j))
    · right
      have hgx := hFs _ hint0
      rw [hg] at hgx
      obtain ⟨hqint, hFq⟩ := hgx
      have hftq : finishTarget Fs (cfgAt r (s + 1)) (r.posAt (s + 1) j) =
          finishTarget Fs (cfgAt r s) (r.posAt s j) := by
        unfold finishTarget
        rw [hFq, hafT]
      refine ⟨hqint, ?_⟩
      rw [hftq, hafT]
      rcases fls_event r s j with hstay | ⟨y, hph, hph', hqy⟩
      · rw [hstay]
        exact h2.imp (fun h => (hsh j).trans h) (fun h => (hsh j).trans h)
      · rcases hph' with hid | hmv
        · left
          rw [idle (s + 1) j hid]
          exact Set.singleton_subset_iff.2 (left_mem_segment ℝ _ _)
        · have hP1 := moving (s + 1) j y hmv
          have hP0 := moving s j y hph
          have hyin : y ∈ path s j := by rw [hP0]; exact right_mem_segment ℝ _ _
          rw [hP1]
          rcases h2 with h2 | h2
          · left
            exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
              (mem_segment_iff_wbtw.2 (Wbtw.trans_left_right (mem_segment_iff_wbtw.1 (h2 hyin))
                (mem_segment_iff_wbtw.1 hqy)))
          · right
            obtain ⟨t, ht, hqt⟩ := fls_ray_pt (hm j) (fls_antiFoot_eq _ _) (h2 (hqin j))
            rw [fls_antiFoot_ray _ (hne j) ht hqt]
            exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
              (mem_segment_iff_wbtw.2 (Wbtw.trans_left_right (mem_segment_iff_wbtw.1 (h2 hyin))
                (mem_segment_iff_wbtw.1 hqy)))

theorem finish_line_window_step {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) {tg : View .none → P}
    (hT : GenSpec tg W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P)
    (pos_mem : ∀ t i, r.posAt t i ∈ path t i)
    (idle : ∀ t i, (r.state t).phase i = .idle → path t i = {r.posAt t i})
    (shrink : ∀ t i, ¬ (r.ev t = .look i ∧ (r.state t).phase i = .idle) →
      path (t + 1) i ⊆ path t i)
    (fresh : ∀ t i, (r.state t).phase i = .idle → r.ev t = .look i →
      r.posAt (t + 1) i = r.posAt t i ∧
        ∃ d ∈ genDest W Fs Cr (cfgAt r t) (r.posAt t i),
          path (t + 1) i ⊆ segment ℝ (r.posAt t i) d)
    (moving : ∀ t i d, (r.state t).phase i = .moving d →
      path t i = segment ℝ (r.posAt t i) d)
    (looked : ∀ t i a cf, (r.state t).phase i = .looked a cf →
      path t i = segment ℝ (r.posAt t i)
        ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state t).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2))
    {s : ℕ} (hI : Function.Injective (r.posAt s))
    (hI' : Function.Injective (r.posAt (s + 1)))
    (hstate : FinishLineWindowState r Fs path s)
    (hactive : (∃ x ∈ cfgAt r s, InInt3 (cfgAt r s) x) ∨
      (∃ x ∈ intPts (cfgAt r s), ¬ OnFinishLine Fs (cfgAt r s) x)) :
    FinishLineWindowState r Fs path (s + 1) := by
  have _hT := hT
  have seg : ∀ t j, ∃ d, path t j = segment ℝ (r.posAt t j) d := by
    intro t j
    rcases hph : (r.state t).phase j with _ | ⟨a, cf⟩ | d
    · exact ⟨r.posAt t j, by rw [idle t j hph, segment_same]⟩
    · exact ⟨_, looked t j a cf hph⟩
    · exact ⟨d, moving t j d hph⟩
  by_cases hfr : ∃ i, r.ev s = .look i ∧ (r.state s).phase i = .idle
  · obtain ⟨i, hev, hid⟩ := hfr
    have hsh : ∀ j, j ≠ i → path (s + 1) j ⊆ path s j := by
      intro j hj
      apply shrink
      rintro ⟨hev', -⟩
      rw [hev] at hev'
      cases hev'
      exact hj rfl
    obtain ⟨-, d, hd, hpi⟩ := fresh s i hid hev
    exact fls_look_case hR r path pos_mem seg hI hstate hactive
      (fun j => fls_look_pos r s i j hev) i hsh ⟨d, hd, hpi⟩
  · exact fls_move_case hR r path pos_mem idle moving seg hI hI' hstate
      (fun j => shrink s j (fun h => hfr ⟨j, h⟩))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
