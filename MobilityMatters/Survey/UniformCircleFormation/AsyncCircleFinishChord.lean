module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFinishTransport
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CjExtNonempty

@[expose] public section

/-!
# UCF ASYNC (#1022 A): a reachable finish chord misses the other robots' actual chords

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 | `fls_chord_disjoint` | PROVED |

Proof notes. Angles are read clockwise from an external point `e` (`θ = cw c e`). By
`finish_sector_segment` the angles of `[x, F'(Fs x)]`, `[p, F'(Fs p)]` and `[p, d]` are the closed
intervals between their end angles, and the anti-footprint of a finish point has the angle of
that point (`fcd_antiFoot_cw`). `ReachesFinish` puts `θ p` outside the interval of `x`, the
hypothesis on the rays puts `θ x` outside the interval of `[p, d]`, and the finish
correspondence keeps the anchored order (`fcd_order_iso`: the order isomorphism maps the
clockwise sequence from `e` to the clockwise sequence from `e`, and a point's rank in that
sequence is the number of points of smaller angle, `fc_seq_rank`). The real-line argument
`fcd_real` then separates the two intervals, and equal angles would give a common ray.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Equal clockwise angles from `e` about `c` give the same ray from `c`: `w - c` and `z - c` point the same way. -/
theorem fcd_cw_sameRay {c e w z : P} (h : cw c e w = cw c e z) : SameRay ℝ (w - c) (z - c) :=
  fc_sameRay_of_arg (fc_cw_eq_zero (by rw [fc_cw_trans c e w z, h, sub_self, fc_tm_zero]))

/-- A nonempty finset has a nonempty set of external points `extPts S` (otherwise the smallest enclosing disc could be shrunk). -/
theorem fcd_ext_nonempty {S : Finset P} (h : S.Nonempty) : (extPts S).Nonempty :=
  ext_nonempty_shared h

/-- For a point `p` other than the centre of `S` (with positive radius), `antiFoot S p` is not the centre and has the same clockwise angle from `e` as `p`, since it lies on the ray from the centre through `p`. -/
theorem fcd_antiFoot_cw {S : Finset P} (hr : 0 < radius S) {e p : P} (hp : p ≠ center S) :
    cw (center S) e (antiFoot S p) = cw (center S) e p ∧ antiFoot S p ≠ center S := by
  have hm : 0 < radius S / 3 / dist p (center S) :=
    div_pos (div_pos hr (by norm_num)) (dist_pos.2 hp)
  have hv : antiFoot S p - center S = (radius S / 3 / dist p (center S)) • (p - center S) := by
    unfold antiFoot
    rw [add_sub_cancel_left]
  have hne : antiFoot S p ≠ center S := by
    intro h
    rw [h, sub_self] at hv
    exact hp (sub_eq_zero.1 ((smul_eq_zero.1 hv.symm).resolve_left hm.ne'))
  refine ⟨fb_cw_eq_of_sameRay ?_ hne hp, hne⟩
  rw [hv]
  exact SameRay.sameRay_nonneg_smul_left _ hm.le

/-- For an external reference point `e ∈ E`, the relation `SameSector c E x y` depends on `y` only through its clockwise angle from `e`: equal angles give equivalent statements. -/
theorem fcd_sameSector_congr {c e : P} {E : Finset P} (he : e ∈ E) {x y y' : P}
    (h : cw c e y = cw c e y') : SameSector c E x y ↔ SameSector c E x y' := by
  rw [finish_sameSector_iff he, finish_sameSector_iff he, h]

/-- Membership in the closed interval between `a` and `A` (`Set.Icc (min a A) (max a A)`) is equivalent to `a ≤ t ≤ A` or `A ≤ t ≤ a`. -/
theorem fcd_icc {t a A : ℝ} :
    t ∈ Set.Icc (min a A) (max a A) ↔ (a ≤ t ∧ t ≤ A) ∨ (A ≤ t ∧ t ≤ a) := by
  rcases le_total a A with h | h
  · rw [min_eq_left h, max_eq_right h, Set.mem_Icc]
    constructor
    · intro h'
      exact Or.inl h'
    · rintro (h' | ⟨h1, h2⟩)
      · exact h'
      · exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right h, max_eq_left h, Set.mem_Icc]
    constructor
    · intro h'
      exact Or.inr h'
    · rintro (⟨h1, h2⟩ | h')
      · exact ⟨by linarith, by linarith⟩
      · exact h'

/-- The real-line core: two intervals from current angles towards finish angles, ordered alike,
neither containing the other's current angle, are disjoint. -/
theorem fcd_real {a A b B Bf t : ℝ} (hord : a < b → A < Bf) (hord' : b < a → Bf < A)
    (hab : a ≠ b) (hB : (b ≤ B ∧ B ≤ Bf) ∨ (Bf ≤ B ∧ B ≤ b))
    (hbI : ¬ ((a ≤ b ∧ b ≤ A) ∨ (A ≤ b ∧ b ≤ a)))
    (haJ : ¬ ((b ≤ a ∧ a ≤ B) ∨ (B ≤ a ∧ a ≤ b)))
    (htI : (a ≤ t ∧ t ≤ A) ∨ (A ≤ t ∧ t ≤ a))
    (htJ : (b ≤ t ∧ t ≤ B) ∨ (B ≤ t ∧ t ≤ b)) : False := by
  rcases lt_or_gt_of_ne hab with h | h
  · have h1 := hord h
    have h2 : A < b := by
      by_contra h'
      exact hbI (Or.inl ⟨h.le, not_lt.1 h'⟩)
    have h3 : a < B := by
      by_contra h'
      exact haJ (Or.inr ⟨not_lt.1 h', h.le⟩)
    rcases htI with ⟨t1, t2⟩ | ⟨t1, t2⟩ <;> rcases htJ with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;>
      rcases hB with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;> linarith
  · have h1 := hord' h
    have h2 : b < A := by
      by_contra h'
      exact hbI (Or.inr ⟨not_lt.1 h', h.le⟩)
    have h3 : B < a := by
      by_contra h'
      exact haJ (Or.inl ⟨h.le, not_lt.1 h'⟩)
    rcases htI with ⟨t1, t2⟩ | ⟨t1, t2⟩ <;> rcases htJ with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;>
      rcases hB with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;> linarith

/-- The rank of a point among the angles from `e`: a strict angle order is a strict rank order. -/
theorem fcd_rank_lt {A : Finset P} {c e z w : P} (hz : z ∈ A) :
    cw c e z < cw c e w ↔
      (A.filter fun u => cw c e u < cw c e z).card < (A.filter fun u => cw c e u < cw c e w).card := by
  constructor
  · intro h
    have hsub : (A.filter fun u => cw c e u < cw c e z) ⊆ (A.filter fun u => cw c e u < cw c e w) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.trans h⟩
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
      ⟨z, by rw [Finset.mem_filter]; exact ⟨hz, h⟩,
        by rw [Finset.mem_filter]; exact fun h' => lt_irrefl _ h'.2⟩)
  · intro h
    by_contra h'
    have hsub : (A.filter fun u => cw c e u < cw c e w) ⊆ (A.filter fun u => cw c e u < cw c e z) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, lt_of_lt_of_le hu.2 (not_lt.1 h')⟩
    exact absurd (Finset.card_le_card hsub) (not_le.2 h)

/-- If `A` has no co-radial pair and `e ∈ A`, every point of `A` occurs in the clockwise sequence `cwSeq A e` from `e` at some index below `A.card`. -/
theorem fcd_seq_surj {A : Finset P} (hC : ¬ IsCoRadial A) {e : P} (he : e ∈ A) :
    ∀ x ∈ A, ∃ i < A.card, cwSeq A e i = x := by
  have hinj : Set.InjOn (cwSeq A e) (Finset.range A.card : Set ℕ) := by
    intro i hi j hj hij
    have hi' := fc_seq_rank hC he i (Finset.mem_range.1 (Finset.mem_coe.1 hi))
    have hj' := fc_seq_rank hC he j (Finset.mem_range.1 (Finset.mem_coe.1 hj))
    rw [hij] at hi'
    omega
  have hsub : (Finset.range A.card).image (cwSeq A e) ⊆ A := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact fc_seq_mem he i
  have heq := Finset.eq_of_subset_of_card_le hsub
    ((Finset.card_image_of_injOn hinj).trans (Finset.card_range _)).symm.le
  intro x hx
  rw [← heq] at hx
  obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 hx
  exact ⟨i, Finset.mem_range.1 hi, hix⟩

/-- The image of the finish correspondence lies on `SEC`: same centre, no co-radial points. -/
theorem fcd_T {S T : Finset P} {h : P → P} (hSn : S.Nonempty) (hiso : IsOrderIso S T h)
    (hfix : ∀ z ∈ extPts S, h z = z) (hon : ∀ z ∈ S, dist (h z) (center S) = radius S) :
    center T = center S ∧ ¬ IsCoRadial T := by
  have hEsubT : extPts S ⊆ T := fun z hz => by
    rw [← hfix z hz]
    exact hiso.1.mapsTo (fc_ext_mem hz).1
  have hdist : ∀ t ∈ T, dist t (center S) ≤ radius S := fun t ht => by
    obtain ⟨z, hz, rfl⟩ := hiso.1.surjOn ht
    exact (hon z hz).le
  have hTn : T.Nonempty := by
    obtain ⟨z, hz⟩ := hSn
    exact ⟨h z, hiso.1.mapsTo hz⟩
  have hc := (isSED_unique (isSED_center hTn) (ft_sed_super hSn hEsubT hdist)).1
  refine ⟨hc, ?_⟩
  rintro ⟨t1, ht1, t2, ht2, hne, hray⟩
  rw [hc] at hray
  apply hne
  obtain ⟨z1, hz1, rfl⟩ := hiso.1.surjOn ht1
  obtain ⟨z2, hz2, rfl⟩ := hiso.1.surjOn ht2
  have := hray.eq_of_norm_eq (by rw [← dist_eq_norm, ← dist_eq_norm, hon z1 hz1, hon z2 hz2])
  exact sub_left_inj.1 this

/-- An order isomorphism fixing `e` keeps the order of the angles anchored at `e`. -/
theorem fcd_order_iso {S T : Finset P} (hC : ¬ IsCoRadial S) (hCT : ¬ IsCoRadial T)
    (hcT : center T = center S) {e : P} (heS : e ∈ S) {h : P → P} (hiso : IsOrderIso S T h)
    (he : h e = e) {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    cw (center S) e x < cw (center S) e y ↔ cw (center S) e (h x) < cw (center S) e (h y) := by
  have hTimg : T = S.image h := by
    apply Finset.coe_injective
    rw [Finset.coe_image, hiso.1.image_eq]
  have hcardT : T.card = S.card := by
    rw [hTimg, Finset.card_image_of_injOn hiso.1.injOn]
  have heT : e ∈ T := by
    have := hiso.1.mapsTo heS
    rw [he] at this
    exact this
  have key : ∀ z ∈ S, (T.filter fun u => cw (center S) e u < cw (center S) e (h z)).card =
      (S.filter fun u => cw (center S) e u < cw (center S) e z).card := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := fcd_seq_surj hC heS z hz
    have h1 := fc_seq_rank hC heS i hi
    have hmap := fb_seq_map heS hiso.2 i
    rw [hmap, he]
    have h2 := fc_seq_rank hCT heT i (by rw [hcardT]; exact hi)
    rw [hcT] at h2
    rw [h1, h2]
  rw [fcd_rank_lt hx, fcd_rank_lt (A := T) (hiso.1.mapsTo hx), key x hx, key y hy]

/-- A reachable finish chord of `x` shares no ray with the actual chord `[p, d]` of another
internal robot whose chord lies on its own finish chord and misses the ray of `x`. -/
theorem fls_chord_disjoint {n : ℕ} {W : WalkerRule} {Fs : FinishRule} (hR : RulesOk W Fs n)
    {S : Finset P} (hcard : S.card = n) (hvalid : IsValid S) (hready : IsReady S)
    {x p d : P} (hx : x ∈ intPts S) (hreach : ReachesFinish Fs S x) (hp : p ∈ intPts S)
    (hpx : p ≠ x) (hd : d ∈ segment ℝ p (finishTarget Fs S p))
    (hxray : ∀ u ∈ segment ℝ p d, ¬ SameRay ℝ (x - center S) (u - center S)) :
    ∀ w ∈ segment ℝ x (finishTarget Fs S x), ∀ u ∈ segment ℝ p d,
      ¬ SameRay ℝ (w - center S) (u - center S) := by
  intro w hw u hu hwu
  have hSn : S.Nonempty := Finset.card_pos.1 (by have := hvalid.1; omega)
  have hr : 0 < radius S := ft_radius_pos hvalid
  have hC : ¬ IsCoRadial S := hvalid.2.1
  obtain ⟨e, he⟩ := fcd_ext_nonempty hSn
  have heS := (fc_ext_mem he).1
  have hcorr := hR.finish_corr S hcard hvalid hready
  have hxS := (fc_int_mem hx).1
  have hpS := (fc_int_mem hp).1
  have hxE : x ∉ extPts S := fun h => (fc_int_mem hx).2 (fc_ext_mem h).2
  have hpE : p ∉ extPts S := fun h => (fc_int_mem hp).2 (fc_ext_mem h).2
  have hxc := ft_ne_center hvalid hxS
  have hpc := ft_ne_center hvalid hpS
  have hFx := fc_sec_ne hr (hcorr.2 x hx)
  have hFp := fc_sec_ne hr (hcorr.2 p hp)
  obtain ⟨hcx, hftx⟩ := fcd_antiFoot_cw (e := e) hr hFx
  obtain ⟨hcp, hftp⟩ := fcd_antiFoot_cw (e := e) hr hFp
  have hsx : SameSector (center S) (extPts S) x (antiFoot S (Fs S x)) :=
    (fcd_sameSector_congr he hcx).2 (hcorr.1.2 x hx)
  have hsp : SameSector (center S) (extPts S) p (antiFoot S (Fs S p)) :=
    (fcd_sameSector_congr he hcp).2 (hcorr.1.2 p hp)
  obtain ⟨hX1, hX2⟩ := finish_sector_segment hSn hr he hxc hftx hsx
  obtain ⟨hP1, hP2⟩ := finish_sector_segment hSn hr he hpc hftp hsp
  have hd' : d ∈ segment ℝ p (antiFoot S (Fs S p)) := hd
  obtain ⟨hdc, hsd⟩ := hP1 d hd'
  obtain ⟨hD1, hD2⟩ := finish_sector_segment hSn hr he hpc hdc hsd
  have hw' : w ∈ segment ℝ x (antiFoot S (Fs S x)) := hw
  have hwc := (hX1 w hw').1
  have huc := (hD1 u hu).1
  have hwu' := fb_cw_eq_of_sameRay (e := e) hwu hwc huc
  -- the finish correspondence keeps the anchored order
  obtain ⟨hiso, -⟩ := hcorr.1
  have hT := fcd_T hSn hiso (fun z hz => by simp [hz]) (fun z hz => by
    by_cases hzE : z ∈ extPts S
    · simp only [hzE, ↓reduceIte]
      exact (fc_ext_mem hzE).2
    · simp only [hzE, ↓reduceIte]
      exact hcorr.2 z (by
        simp only [intPts, Finset.mem_filter]
        exact ⟨hz, fun h' => hzE (by simp only [extPts, Finset.mem_filter]; exact ⟨hz, h'⟩)⟩))
  have ho := fcd_order_iso hC hT.2 hT.1 heS hiso (by simp [he]) hxS hpS
  have ho' := fcd_order_iso hC hT.2 hT.1 heS hiso (by simp [he]) hpS hxS
  simp only [hxE, hpE, ↓reduceIte] at ho ho'
  apply fcd_real (a := cw (center S) e x) (A := cw (center S) e (antiFoot S (Fs S x)))
    (b := cw (center S) e p) (B := cw (center S) e d)
    (Bf := cw (center S) e (antiFoot S (Fs S p))) (t := cw (center S) e u)
  · intro h
    rw [hcx, hcp]
    exact ho.1 h
  · intro h
    rw [hcx, hcp]
    exact ho'.1 h
  · intro h
    exact hpx (fc_theta_inj hC hxS hpS h).symm
  · exact fcd_icc.1 (by rw [← hP2]; exact Set.mem_image_of_mem _ hd')
  · intro h
    have h' := fcd_icc.2 h
    rw [← hX2] at h'
    obtain ⟨w', hw'', hθ⟩ := h'
    exact hreach w' hw'' p hpS hpx (fcd_cw_sameRay hθ)
  · intro h
    have h' := fcd_icc.2 h
    rw [← hD2] at h'
    obtain ⟨u', hu', hθ⟩ := h'
    exact hxray u' hu' (fcd_cw_sameRay hθ).symm
  · rw [← hwu']
    exact fcd_icc.1 (by rw [← hX2]; exact Set.mem_image_of_mem _ hw')
  · exact fcd_icc.1 (by rw [← hD2]; exact Set.mem_image_of_mem _ hu)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
