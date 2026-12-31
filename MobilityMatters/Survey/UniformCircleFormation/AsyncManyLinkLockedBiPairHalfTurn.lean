module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FaComm
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FinishSamesectorIff
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FbInterval
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FbSectorTrans

@[expose] public section

/-!
# Flocchini2017Uniform, finish-set definition (p. 30) and Lemma 5.3.12 (p. 69)

| Source | Lean name | Status |
| --- | --- | --- |
| Bi-aperiodic finish-set uniqueness | `mllb_antipodal_halfturn_not_aperiodic` | PROVED |
| midpoint of an open sector is unique | `mht_unique` | PROVED |
| half-turn as a frame, clockwise angles kept | `mhtH`, `mht_cw` | PROVED |

UCF ASYNC (#1051): half-turn symmetry makes the principal relocation configuration unlocked.

If `E = E(S)` is invariant under the half-turn about the centre of `SED(S)` and some relocation
`R` of `I(S)` is a two-point antipodal pair, then for a principal relocation `Q` the set
`E ∪ Q` is not aperiodic. The internal points `a, b` lie in the two sectors of `R`, which are
different (an open sector of a half-turn invariant nonempty `E` holds no antipodal pair,
`mht_not_sector`). Each point of `Q` is therefore the only point of `Q` in its sector, its
neighbours in `E ∪ Q` are the sector ends, and the midpoint condition makes it the unique
equidistant point of the sector (`mht_mid`, `mht_unique`). The half-turn carries the sector of
`a` to the sector of `b` (`mht_sector_H`, `mht_trans`), so it exchanges the points of `Q`, maps
`E ∪ Q` onto itself, and two points share their clockwise angle sequence (`alphaSeq_frame`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-! ## Sectors (`mht_iff_le` and `mht_sector_iff` apply `Shared/FinishSamesectorIff`)

`mht_cw_ge` and `mht_cw_lt` are the old names of `ucf_cw_ge` and `ucf_cw_lt` (`Shared/Helpers03`),
kept only for the files outside this one that still use them. -/

alias mht_cw_ge := ucf_cw_ge

alias mht_cw_lt := ucf_cw_lt

/-- `SameSector` is symmetric in its last two arguments: `x` and `y` lie in the interior of the same main sector of `E` around `c` exactly when `y` and `x` do. -/
theorem mht_comm {c : P} {E : Finset P} {x y : P} :
    SameSector c E x y ↔ SameSector c E y x :=
  sameSector_comm

/-- With `e ∈ E` and `cw c e x ≤ cw c e y`, `x` and `y` lie in the same main sector of `E` around `c` if and only if no point `z ∈ E` has its clockwise angle from `e` in the closed interval between `cw c e x` and `cw c e y`. -/
theorem mht_iff_le {c e : P} {E : Finset P} (he : e ∈ E) {x y : P}
    (hab : cw c e x ≤ cw c e y) :
    SameSector c E x y ↔ ∀ z ∈ E, cw c e z ∉ Set.Icc (cw c e x) (cw c e y) := by
  exact fsi_iff_le he hab

/-- With `e ∈ E`, `x` and `y` lie in the same main sector of `E` around `c` if and only if no point `z ∈ E` has its clockwise angle from `e` in the closed interval between `cw c e x` and `cw c e y`, with the interval taken in increasing order via `min` and `max`. -/
theorem mht_sector_iff {c e : P} {E : Finset P} (he : e ∈ E) (x y : P) :
    SameSector c E x y ↔ ∀ z ∈ E,
      cw c e z ∉ Set.Icc (min (cw c e x) (cw c e y)) (max (cw c e x) (cw c e y)) := by
  exact fsi_sameSector_iff he x y

/-- A real number `z` in the closed interval between `b` and `d` lies in the closed interval between `a` and `b` or in the closed interval between `a` and `d`. -/
theorem mht_interval {a b d z : ℝ} (h : z ∈ Set.Icc (min b d) (max b d)) :
    z ∈ Set.Icc (min a b) (max a b) ∨ z ∈ Set.Icc (min a d) (max a d) := by
  exact ucf_fb_interval h

/-- Given `e ∈ E`, sameness of sector around `c` is transitive through `x`: if `x` and `y` lie in the same main sector of `E` and `x` and `z` do too, then `y` and `z` lie in the same main sector of `E`. -/
theorem mht_trans {c e : P} {E : Finset P} (he : e ∈ E) {x y z : P}
    (hxy : SameSector c E x y) (hxz : SameSector c E x z) : SameSector c E y z :=
  ucf_fb_sector_trans he hxy hxz

/-- If `x` and `y` lie in the interior of the same main sector of `E` around `c`, then `y ∉ E`: a sector endpoint cannot itself be an interior point of the sector. -/
theorem mht_not_mem {c x y : P} {E : Finset P} (h : SameSector c E x y) : y ∉ E := by
  intro hy
  rcases h with h | h
  · exact lt_irrefl _ (h y hy)
  · have := h y hy
    rw [fc_cw_self] at this
    linarith [(ucf_cw_mem c y x).1]

/-! ## The half-turn -/

/-- The negated identity matrix `(-1 : Matrix (Fin 2) (Fin 2) ℝ)` is orthogonal: its transpose times itself is the identity matrix. -/
theorem mht_orth : (-1 : Matrix (Fin 2) (Fin 2) ℝ).transpose * (-1) = 1 := by simp

/-- The half-turn about `c` as a frame. -/
noncomputable def mhtH (c : P) : Frame := mlgFrame c (-1) mht_orth

/-- The half-turn frame `mhtH c` sends `z` to the point obtained by reflecting `z` through the centre `c`, namely `c - (z - c)`. -/
theorem mhtH_apply (c z : P) : (mhtH c).toLocal z = c - (z - c) := by
  apply mlg_pt_ext
  · rw [mhtH, mlgFrame_apply0]
    simp
    ring
  · rw [mhtH, mlgFrame_apply1]
    simp
    ring

/-- The rotation part of the half-turn frame `mhtH c` has positive determinant, so the half-turn preserves orientation. -/
theorem mhtH_det (c : P) : 0 < (mhtH c).R.det := by
  show 0 < (-1 : Matrix (Fin 2) (Fin 2) ℝ).det
  norm_num [Matrix.det_neg]

/-- For `a ≠ c` and `b ≠ c`, the half-turn about `c` preserves clockwise angles around `c`: the clockwise angle from the antipode of `a` to the antipode of `b` equals the clockwise angle from `a` to `b`. -/
theorem mht_cw {c a b : P} (ha : a ≠ c) (hb : b ≠ c) :
    cw c (c - (a - c)) (c - (b - c)) = cw c a b := by
  have h := frame_cw (mhtH c) c a b ha hb
  rw [ite_eq_left_of_eq_true _ _ (eq_true (mhtH_det c))] at h
  simp only [mhtH_apply, sub_self, sub_zero] at h
  exact h

/-- For `x ≠ c`, the antipode `c - (x - c)` of `x` lies at clockwise angle `Real.pi` from `x` around `c`. -/
theorem mht_cw_pi {c x : P} (hx : x ≠ c) : cw c x (c - (x - c)) = Real.pi := by
  have hx' : c - (x - c) ≠ c := fun h => hx (sub_eq_zero.1 (sub_eq_self.1 h))
  have h1 := mht_cw hx hx'
  rw [show c - (c - (x - c) - c) = x by abel] at h1
  have hd : ‖x - c‖ = ‖c - (x - c) - c‖ := by
    rw [show c - (x - c) - c = -(x - c) by abel, norm_neg]
  have h0 : cw c x (c - (x - c)) ≠ 0 := by
    intro h
    have hxy : x = c - (x - c) := mlg_eq_of_cw (p := x) hd (by rw [fc_cw_self, h])
    have h3 : (2 : ℝ) • (x - c) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [hxy]
      abel
    rcases smul_eq_zero.1 h3 with h4 | h4
    · norm_num at h4
    · exact hx (sub_eq_zero.1 h4)
  obtain ⟨h5, h6⟩ := ucf_cw_mem c x (c - (x - c))
  have hpos : 0 < cw c x (c - (x - c)) := lt_of_le_of_ne h5 (Ne.symm h0)
  have h2 := ucf_cw_trans c x (c - (x - c)) x
  rw [fc_cw_self, h1] at h2
  rw [ucf_tm_neg (by linarith) (by linarith)] at h2
  linarith

/-- An open sector of a nonempty half-turn invariant `E` holds no antipodal pair. -/
theorem mht_not_sector {c x : P} {E : Finset P} (hx : x ≠ c) (hEc : ∀ e ∈ E, e ≠ c)
    (hEH : ∀ e ∈ E, c - (e - c) ∈ E) (hne : E.Nonempty) :
    ¬ SameSector c E x (c - (x - c)) := by
  obtain ⟨e, he⟩ := hne
  have hx' : c - (x - c) ≠ c := fun h => hx (sub_eq_zero.1 (sub_eq_self.1 h))
  have key : ∀ z, z ≠ c → ¬ (cw c z (c - (z - c)) < cw c z e ∧
      cw c z (c - (z - c)) < cw c z (c - (e - c))) := by
    intro z hz ⟨h1, h2⟩
    rw [mht_cw_pi hz] at h1 h2
    have h3 := mht_cw hz (hEc e he)
    rw [ucf_cw_trans c z (c - (z - c)) (c - (e - c)), mht_cw_pi hz] at h3
    obtain ⟨-, h4⟩ := ucf_cw_mem c z (c - (e - c))
    rw [ucf_tm_nonneg (by linarith) (by linarith)] at h3
    linarith
  rintro (h | h)
  · exact key x hx ⟨h e he, h _ (hEH e he)⟩
  · have hy : c - (c - (x - c) - c) = x := by abel
    apply key (c - (x - c)) hx'
    rw [hy]
    exact ⟨h e he, h _ (hEH e he)⟩

/-- If every point of `E` differs from `c`, the half-turn about `c` maps `E` onto itself, and `x ≠ c`, `y ≠ c`, then the half-turn preserves sameness of sector: `x` and `y` lie in the same main sector of `E` around `c` exactly when their antipodes do. -/
theorem mht_sector_H {c : P} {E : Finset P} (hEc : ∀ e ∈ E, e ≠ c)
    (hEi : E.image (fun z => c - (z - c)) = E) {x y : P} (hx : x ≠ c) (hy : y ≠ c)
    (h : SameSector c E x y) : SameSector c E (c - (x - c)) (c - (y - c)) := by
  have h2 := (sameSector_frame (mhtH c) c E x y hx hy hEc).2 h
  have hf : (mhtH c).toLocal = fun z => c - (z - c) := funext (mhtH_apply c)
  rw [hf, hEi] at h2
  simp only [sub_self, sub_zero] at h2
  exact h2

/-! ## Midpoints of a sector -/

/-- `x` is equidistant, clockwise, from the nearest points of `E` on either side. -/
def MidE (c : P) (E : Finset P) (x : P) : Prop :=
  ∃ u ∈ E, ∃ v ∈ E, (∀ e ∈ E, cw c x u ≤ cw c x e) ∧ (∀ e ∈ E, cw c v x ≤ cw c e x) ∧
    cw c x u = cw c v x

theorem mht_unique_one {c x y : P} {E : Finset P} (hx : MidE c E x) (hy : MidE c E y)
    (h : ∀ e ∈ E, cw c x y < cw c x e) (hd : ‖x - c‖ = ‖y - c‖) : x = y := by
  obtain ⟨u1, hu1, v1, hv1, hu1m, hv1m, h1⟩ := hx
  obtain ⟨u2, hu2, v2, hv2, hu2m, hv2m, h2⟩ := hy
  have hA : ∀ e ∈ E, cw c y e = cw c x e - cw c x y := fun e he => ucf_cw_ge (h e he).le
  have hB : ∀ e ∈ E, cw c e y = cw c e x + cw c x y := by
    intro e he
    have he' := h e he
    have h0 := (ucf_cw_mem c x y).1
    rw [ucf_cw_lt he', ucf_cw_lt (show cw c x x < cw c x e by rw [fc_cw_self]; linarith),
      fc_cw_self]
    ring
  have a1 := hu2m u1 hu1
  have a2 := hu1m u2 hu2
  have a3 := hv2m v1 hv1
  have a4 := hv1m v2 hv2
  have b1 := hA u1 hu1
  have b2 := hA u2 hu2
  have b3 := hB v1 hv1
  have b4 := hB v2 hv2
  have h0 := (ucf_cw_mem c x y).1
  have hδ : cw c x y = 0 := by linarith
  exact mlg_eq_of_cw (p := x) hd (by rw [fc_cw_self, hδ])

/-- Two midpoints of one open sector, on one circle, coincide. -/
theorem mht_unique {c x y : P} {E : Finset P} (hx : MidE c E x) (hy : MidE c E y)
    (h : SameSector c E x y) (hd : ‖x - c‖ = ‖y - c‖) : x = y := by
  rcases h with h | h
  · exact mht_unique_one hx hy h hd
  · exact (mht_unique_one hy hx h hd.symm).symm

theorem mht_mid_H {c x : P} {E : Finset P} (hEc : ∀ e ∈ E, e ≠ c)
    (hEH : ∀ e ∈ E, c - (e - c) ∈ E) (hx : x ≠ c) (h : MidE c E x) :
    MidE c E (c - (x - c)) := by
  obtain ⟨u, hu, v, hv, hum, hvm, huv⟩ := h
  have hHH : ∀ z : P, c - (c - (z - c) - c) = z := fun z => by abel
  refine ⟨c - (u - c), hEH u hu, c - (v - c), hEH v hv, fun e he => ?_, fun e he => ?_, ?_⟩
  · rw [mht_cw hx (hEc u hu)]
    have h1 := mht_cw hx (hEc _ (hEH e he))
    rw [hHH] at h1
    rw [h1]
    exact hum _ (hEH e he)
  · rw [mht_cw (hEc v hv) hx]
    have h1 := mht_cw (hEc _ (hEH e he)) hx
    rw [hHH] at h1
    rw [h1]
    exact hvm _ (hEH e he)
  · rw [mht_cw hx (hEc u hu), mht_cw (hEc v hv) hx]
    exact huv

theorem mht_head {k : ℕ} (f : Fin (k + 1) → ℝ) :
    (List.ofFn f).headI = f 0 ∧ (List.ofFn f).reverse.headI = f (Fin.last k) := by
  constructor
  · rw [List.ofFn_succ]; rfl
  · rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]; rfl

theorem mht_head' {N k : ℕ} (hN : N = k + 1) (f : Fin N → ℝ) :
    (List.ofFn f).headI = f ⟨0, by omega⟩ ∧
      (List.ofFn f).reverse.headI = f ⟨k, by omega⟩ := by
  subst hN
  exact mht_head f

/-- If `q` follows `q'` clockwise in `T` and neither lies in `E ⊆ T`, they share a sector. -/
theorem mht_next_sector {T E : Finset P} (hC : ¬ IsCoRadial T) (hET : E ⊆ T) {q q' : P}
    (hqE : q ∉ E) (hq'E : q' ∉ E) (hne : (T.erase q).Nonempty) (hn : cwNext T q = q') :
    SameSector (center T) E q q' := by
  obtain ⟨hm, hmin⟩ := fc_next_spec hne
  rw [hn] at hm hmin
  refine Or.inl fun e he => ?_
  have heT : e ∈ T.erase q := Finset.mem_erase.2 ⟨fun h => hqE (by rw [← h]; exact he), hET he⟩
  rcases (hmin e heT).lt_or_eq with h | h
  · exact h
  · have := fc_theta_inj hC (Finset.mem_of_mem_erase hm) (hET he) h
    subst this
    exact absurd he hq'E

/-- A midpoint of `T` whose two neighbours lie in `E` is a midpoint of its sector of `E`. -/
theorem mht_mid {T E : Finset P} (hT : IsValid T) (hET : E ⊆ T) {q : P} (hq : q ∈ T)
    (hqE : q ∉ E) (hmid : IsMidpointIn T q) (hnx : cwNext T q ∈ E)
    (hpv : ∀ p ∈ T, cwNext T p = q → p ∈ E) : MidE (center T) E q := by
  have hC := hT.2.1
  have hH := hT.2.2.1
  have hne : (T.erase q).Nonempty :=
    ⟨cwNext T q, Finset.mem_erase.2 ⟨fun h => hqE (by rw [← h]; exact hnx), hET hnx⟩⟩
  obtain ⟨hum, humin⟩ := fc_next_spec hne
  obtain ⟨k, hk⟩ : ∃ k, T.card = k + 1 := ⟨T.card - 1, by have := hT.1; omega⟩
  obtain ⟨p, hp⟩ : ∃ p, p = cwSeq T q k := ⟨_, rfl⟩
  have hpT : p ∈ T := by rw [hp]; exact fc_seq_mem hq k
  have hpn : cwNext T p = q := by
    rw [hp, ← fc_seq_succ, ← hk, fc_seq_card hC hq]
  have hpE := hpv p hpT hpn
  have hpq : p ≠ q := fun h => hqE (by rw [← h]; exact hpE)
  have hpe : (T.erase p).Nonempty := ⟨q, Finset.mem_erase.2 ⟨hpq.symm, hq⟩⟩
  have hqc : q ≠ center T := fc_ne_center hC hq hpT hpq.symm
  have hpc : p ≠ center T := fc_ne_center hC hpT hq hpq
  have hnc : cwNext T q ≠ center T :=
    fc_ne_center hC (hET hnx) hq (Finset.ne_of_mem_erase hum)
  have g1 := mlg_gap_lt_pi hC hH hq hne
  have g2 := mlg_gap_lt_pi hC hH hpT hpe
  rw [hpn] at g2
  have h1' : (alphaSeq T q).headI = theta T q (cwNext T q) := by
    unfold alphaSeq
    rw [(mht_head' hk _).1]
    rfl
  have h2' : (betaSeq T q).headI = theta T p q := by
    unfold betaSeq alphaSeq
    rw [(mht_head' hk _).2]
    show theta T (cwSeq T q k) (cwSeq T q (k + 1)) = theta T p q
    rw [fc_seq_succ, ← hp, hpn]
  have heq : theta T q (cwNext T q) = theta T p q := by
    rw [← h1', ← h2']
    exact hmid
  rw [mlg_theta_eq_cw T hqc hnc g1.le, mlg_theta_eq_cw T hpc hqc g2.le] at heq
  refine ⟨cwNext T q, hnx, p, hpE, fun e he => humin e (Finset.mem_erase.2 ⟨?_, hET he⟩),
    fun e he => ?_, heq⟩
  · rintro rfl
    exact hqE he
  · have := fc_pred hC (hET he) hpe (by rw [hpn]; rintro rfl; exact hqE he)
    rwa [hpn] at this

theorem mllb_antipodal_halfturn_not_aperiodic {S Q R : Finset P} (hS : IsValid S)
    (hp : IsPrincipalRelocation S Q) (hrel : IsRelocation S R) (hcard : R.card = 2)
    (hanti : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Antipodal S x y)
    (hE : (extPts S).image (antipode S) = extPts S) :
    ¬ IsAperiodic (extPts S ∪ Q) := by
  classical
  obtain ⟨⟨g, hg, hQ⟩, hmid⟩ := hp
  obtain ⟨f, hf, hR⟩ := hrel
  have hr := ft_radius_pos hS
  have hSn : S.Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
  have hIc : (intPts S).card = 2 := by
    rw [← hcard, hR, Finset.card_image_of_injOn hf.1]
  obtain ⟨a, b, hab, hI⟩ := Finset.card_eq_two.1 hIc
  have ha : a ∈ intPts S := by rw [hI]; simp
  have hb : b ∈ intPts S := by rw [hI]; simp
  have hQ2 : Q = {g a, g b} := by rw [hQ, hI, Finset.image_insert, Finset.image_singleton]
  have hgab : g a ≠ g b := fun h => hab (hg.1 ha hb h)
  have hfab : f a ≠ f b := fun h => hab (hf.1 ha hb h)
  have hfaR : f a ∈ R := by rw [hR]; exact Finset.mem_image_of_mem f ha
  have hfbR : f b ∈ R := by rw [hR]; exact Finset.mem_image_of_mem f hb
  have hfb : f b = center S - (f a - center S) := by
    have h := (hanti (f a) hfaR (f b) hfbR hfab).2.2
    rw [h]
    abel
  have hTv := std_relocation_valid hS ⟨g, hg, hQ⟩
  have hon : ∀ t ∈ extPts S ∪ Q, OnSEC S t := by rw [hQ]; exact fc_union_onSEC hg
  obtain ⟨hcT, -⟩ := ft_center_radius hSn Finset.subset_union_left hon
  have hET : extPts S ⊆ extPts S ∪ Q := Finset.subset_union_left
  have hCT := hTv.1.2.1
  have hTn : (extPts S ∪ Q).Nonempty := Finset.card_pos.1 (by have := hTv.1.1; omega)
  have hQc : Q.card ≤ 2 := by rw [hQ]; exact Finset.card_image_le.trans hIc.le
  have hEne : (extPts S).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := hTv.1.1
    have h2 := Finset.card_union_le (extPts S) Q
    omega
  obtain ⟨e0, he0⟩ := hEne
  have hEc : ∀ e ∈ extPts S, e ≠ center S := fun e he => ft_ne_center hS (fc_ext_mem he).1
  have hEH : ∀ e ∈ extPts S, center S - (e - center S) ∈ extPts S := by
    intro e he
    have := Finset.mem_image_of_mem (antipode S) he
    rw [hE] at this
    exact this
  have hEi : (extPts S).image (fun z => center S - (z - center S)) = extPts S := hE
  have hac : a ≠ center S := ft_ne_center hS (fc_int_mem ha).1
  have hfa := hf.2 a ha
  have hfb' := hf.2 b hb
  have hga := hg.2 a ha
  have hgb := hg.2 b hb
  have hfac : f a ≠ center S := fc_sec_ne hr hfa.1
  have hgac : g a ≠ center S := fc_sec_ne hr hga.1
  -- sectors
  have s1 : SameSector (center S) (extPts S) (f a) (g a) := mht_trans he0 hfa.2 hga.2
  have s2 : SameSector (center S) (extPts S) (f b) (g b) := mht_trans he0 hfb'.2 hgb.2
  have hnot : ¬ SameSector (center S) (extPts S) (g a) (g b) := by
    intro h
    have h1 := mht_trans he0 (mht_comm.1 s1) h
    have h2 := mht_trans he0 (mht_comm.1 h1) (mht_comm.1 s2)
    rw [hfb] at h2
    exact mht_not_sector hfac hEc hEH ⟨e0, he0⟩ h2
  have hHs : SameSector (center S) (extPts S) (center S - (g a - center S)) (g b) := by
    have h1 := mht_sector_H hEc hEi hac hfac hfa.2
    have h2 := mht_sector_H hEc hEi hac hgac hga.2
    have h3 := mht_trans he0 h1 h2
    rw [← hfb] at h3
    exact mht_trans he0 h3 s2
  -- the points of `Q`
  have hQmem : ∀ q ∈ Q, q = g a ∨ q = g b := by
    intro q hq
    rw [hQ2] at hq
    simpa using hq
  have hgaQ : g a ∈ Q := by rw [hQ2]; simp
  have hgbQ : g b ∈ Q := by rw [hQ2]; simp
  have hQE : ∀ q ∈ Q, q ∉ extPts S := by
    intro q hq
    rcases hQmem q hq with rfl | rfl
    · exact mht_not_mem hga.2
    · exact mht_not_mem hgb.2
  have hQT : ∀ q ∈ Q, q ∈ extPts S ∪ Q := fun q hq => Finset.mem_union_right _ hq
  have hnxt : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' →
      ¬ SameSector (center (extPts S ∪ Q)) (extPts S) q q' := by
    intro q hq q' hq' hne
    rw [hcT]
    rcases hQmem q hq with rfl | rfl <;> rcases hQmem q' hq' with rfl | rfl
    · exact absurd rfl hne
    · exact hnot
    · exact fun h => hnot (mht_comm.1 h)
    · exact absurd rfl hne
  have herase : ∀ q ∈ Q, ((extPts S ∪ Q).erase q).Nonempty := fun q hq =>
    ⟨e0, Finset.mem_erase.2 ⟨fun h => hQE q hq (by rw [← h]; exact he0), hET he0⟩⟩
  have hnx : ∀ q ∈ Q, cwNext (extPts S ∪ Q) q ∈ extPts S := by
    intro q hq
    by_contra hn
    have hm := (fc_next_spec (herase q hq)).1
    have hmT := Finset.mem_of_mem_erase hm
    have hmQ : cwNext (extPts S ∪ Q) q ∈ Q := by
      rcases Finset.mem_union.1 hmT with h | h
      · exact absurd h hn
      · exact h
    exact hnxt q hq _ hmQ (Finset.ne_of_mem_erase hm).symm
      (mht_next_sector hCT hET (hQE q hq) hn (herase q hq) rfl)
  have hpv : ∀ q ∈ Q, ∀ p ∈ extPts S ∪ Q, cwNext (extPts S ∪ Q) p = q → p ∈ extPts S := by
    intro q hq p hp hpn
    by_contra hpE
    have hpQ : p ∈ Q := by
      rcases Finset.mem_union.1 hp with h | h
      · exact absurd h hpE
      · exact h
    have hpq : p ≠ q := fun h => hpE (by
      have := hnx p hpQ
      rw [hpn, ← h] at this
      exact this)
    have hpe : ((extPts S ∪ Q).erase p).Nonempty :=
      ⟨q, Finset.mem_erase.2 ⟨hpq.symm, hQT q hq⟩⟩
    exact hnxt p hpQ q hq hpq (mht_next_sector hCT hET hpE (hQE q hq) hpe hpn)
  have hmidE : ∀ q ∈ Q, MidE (center S) (extPts S) q := by
    intro q hq
    have := mht_mid hTv.1 hET (hQT q hq) (hQE q hq) (hmid q hq) (hnx q hq) (hpv q hq)
    rwa [hcT] at this
  -- the half-turn exchanges the points of `Q`
  have hd : ‖center S - (g a - center S) - center S‖ = ‖g b - center S‖ := by
    rw [show center S - (g a - center S) - center S = -(g a - center S) by abel, norm_neg,
      ← dist_eq_norm, ← dist_eq_norm, (hga.1 : dist (g a) (center S) = radius S),
      (hgb.1 : dist (g b) (center S) = radius S)]
  have hHa : center S - (g a - center S) = g b :=
    mht_unique (mht_mid_H hEc hEH hgac (hmidE _ hgaQ)) (hmidE _ hgbQ) hHs hd
  have hHF : (mhtH (center S)).toLocal = fun z => center S - (z - center S) :=
    funext (mhtH_apply _)
  have hsub : (extPts S ∪ Q).image (mhtH (center S)).toLocal ⊆ extPts S ∪ Q := by
    intro z hz
    rw [hHF] at hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    rcases Finset.mem_union.1 ht with h | h
    · exact Finset.mem_union_left _ (hEH t h)
    · apply Finset.mem_union_right
      rcases hQmem t h with rfl | rfl
      · rw [hHa]; exact hgbQ
      · rw [← hHa, show center S - (center S - (g a - center S) - center S) = g a by abel]
        exact hgaQ
  have himg : (extPts S ∪ Q).image (mhtH (center S)).toLocal = extPts S ∪ Q :=
    Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_of_injective _ (frame_injective _)).ge
  have hal := alphaSeq_frame (mhtH (center S)) hTn hCT (hQT (g a) hgaQ)
  rw [ite_eq_left_of_eq_true _ _ (eq_true (mhtH_det _)), himg, mhtH_apply, hHa] at hal
  intro hap
  unfold IsAperiodic period at hap
  have hinj := Finset.card_image_iff.1 hap
  exact hgab (hinj (hQT _ hgbQ) (hQT _ hgaQ) hal).symm

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
