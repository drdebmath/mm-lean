module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance

@[expose] public section

/-!
# Unlocked many-link step: the target image of the middle set is a relocation

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 66–68, targets and pools pp. 25–26, Props. 4.1.16–4.1.22 pp. 26–32 | `mlug_target_reloc` | PROVED |

The pool2 witness comes from moving the original improvable walkers to their
targets. A relocation witness for the selected class then identifies the
middle-set targets by their clockwise ranks from a fixed external point.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The clockwise rank of `x` among the points of `S`, measured from `a` around `center S`: the number of points `z ∈ S` with `cw (center S) a z < cw (center S) a x`. No membership hypothesis on `a` or `x` is imposed. -/
noncomputable def mlugRank (S : Finset P) (a x : P) : ℕ :=
  (S.filter fun z => cw (center S) a z < cw (center S) a x).card

/-- For `x ∈ S`, the clockwise rank strictly increases exactly when the `cw` angle from `a` around `center S` strictly increases. Only membership of `x` is needed; `y` need not lie in `S`. -/
private theorem mlug_rank_lt {S : Finset P} {a x y : P} (hx : x ∈ S) :
    mlugRank S a x < mlugRank S a y ↔ cw (center S) a x < cw (center S) a y := by
  classical
  unfold mlugRank
  constructor
  · intro h
    apply lt_of_not_ge
    intro hle
    have hsub : (S.filter fun z => cw (center S) a z < cw (center S) a y) ⊆
        (S.filter fun z => cw (center S) a z < cw (center S) a x) :=
      fun z hz => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2.trans_le hle⟩
    exact (not_lt_of_ge (Finset.card_le_card hsub)) h
  · intro h
    apply lt_of_not_ge
    intro hle
    have hsub : (S.filter fun z => cw (center S) a z < cw (center S) a x) ⊆
        (S.filter fun z => cw (center S) a z < cw (center S) a y) :=
      fun z hz => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2.trans h⟩
    have he := Finset.eq_of_subset_of_card_le hsub hle
    have hxy : x ∈ S.filter fun z => cw (center S) a z < cw (center S) a y :=
      Finset.mem_filter.2 ⟨hx, h⟩
    rw [← he] at hxy
    exact lt_irrefl _ (Finset.mem_filter.1 hxy).2

/-- An order isomorphism `f` from `S` to `U` preserves cardinality: `U.card = S.card`. -/
private theorem mlug_iso_card {S U : Finset P} {f : P → P} (hf : IsOrderIso S U f) :
    U.card = S.card :=
  (Finset.card_nbij f (fun _ hx => hf.1.mapsTo hx) hf.1.injOn hf.1.surjOn).symm

/-- Under an order isomorphism `f` from `S` to `U`, with neither set co-radial, clockwise ranks are preserved: for `a, x ∈ S`, the rank of `f x` in `U` from `f a` equals the rank of `x` in `S` from `a`. -/
private theorem mlug_iso_rank {S U : Finset P} {f : P → P} (hf : IsOrderIso S U f)
    (hS : ¬ IsCoRadial S) (hU : ¬ IsCoRadial U) {a x : P} (ha : a ∈ S) (hx : x ∈ S) :
    mlugRank U (f a) (f x) = mlugRank S a x := by
  obtain ⟨i, hi, rfl⟩ := mlg_seq_surj hS ha hx
  have hiU : i < U.card := by rw [mlug_iso_card hf]; exact hi
  unfold mlugRank
  rw [mlg_seq_iso hf ha i, fc_seq_rank hU (hf.1.mapsTo ha) i hiU,
    fc_seq_rank hS ha i hi]

/-- Under an order isomorphism `f` from `S` to `U`, with neither set co-radial, the clockwise order of `x` and `y` from `a` around `center S` agrees with the clockwise order of `f x` and `f y` from `f a` around `center U`, for `a, x, y ∈ S`. -/
private theorem mlug_iso_angle_lt {S U : Finset P} {f : P → P} (hf : IsOrderIso S U f)
    (hS : ¬ IsCoRadial S) (hU : ¬ IsCoRadial U) {a x y : P}
    (ha : a ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    cw (center U) (f a) (f x) < cw (center U) (f a) (f y) ↔
      cw (center S) a x < cw (center S) a y := by
  rw [← mlug_rank_lt (a := f a) (y := f y) (hf.1.mapsTo hx),
    ← mlug_rank_lt (a := a) (y := y) hx,
    mlug_iso_rank hf hS hU ha hx, mlug_iso_rank hf hS hU ha hy]

/-- If `U` is the image of `S` under `f`, `f` is injective on `S`, and `f` preserves the clockwise comparison of every `z ∈ S` with `x` from `a` around `center S` versus from `b` around `center U`, then the rank of `f x` in `U` from `b` equals the rank of `x` in `S` from `a`. -/
private theorem mlug_image_rank {S U : Finset P} {f : P → P} (himg : S.image f = U)
    (hinj : Set.InjOn f (S : Set P)) {a b x : P}
    (h : ∀ z ∈ S, cw (center S) a z < cw (center S) a x ↔
      cw (center U) b (f z) < cw (center U) b (f x)) :
    mlugRank U b (f x) = mlugRank S a x := by
  classical
  let p : P → Prop := fun z => cw (center U) b z < cw (center U) b (f x)
  change (U.filter p).card = _
  calc
    (U.filter p).card = ((S.image f).filter p).card :=
      congrArg (fun V : Finset P => (V.filter p).card) himg.symm
    _ = (S.filter fun z => p (f z)).card := by
      rw [Finset.filter_image]
      exact Finset.card_image_of_injOn
        (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))
    _ = mlugRank S a x :=
      congrArg Finset.card (Finset.filter_congr fun z hz => (h z hz).symm)

/-- For `a ∈ E`, `x` and `y` lie in the same sector with respect to `c` and `E` exactly when every `e ∈ E` lies on the same side of both: either `cw c a e` is below both `cw c a x` and `cw c a y`, or both are below `cw c a e`. -/
private theorem mlug_sector_sides {c a x y : P} {E : Finset P} (ha : a ∈ E) :
    SameSector c E x y ↔ ∀ e ∈ E,
      (cw c a e < cw c a x ∧ cw c a e < cw c a y) ∨
      (cw c a x < cw c a e ∧ cw c a y < cw c a e) := by
  have forward : ∀ {p q : P}, (∀ e ∈ E, cw c p q < cw c p e) → ∀ e ∈ E,
      (cw c a e < cw c a p ∧ cw c a e < cw c a q) ∨
      (cw c a p < cw c a e ∧ cw c a q < cw c a e) := by
    intro p q h
    have hpq : cw c a p ≤ cw c a q := by
      apply le_of_not_gt
      intro hqp
      have hh := h a ha
      rcases acc_cw_cases c a p q with ⟨hle, _⟩ | ⟨_, h1⟩
      · exact (not_lt_of_ge hle) hqp
      · rcases acc_cw_cases c a p a with ⟨hle, _⟩ | ⟨_, h2⟩
        · rw [fc_cw_self] at hle
          linarith [(fc_cw_mem c a q).1]
        · rw [h1, h2, fc_cw_self] at hh
          linarith [(fc_cw_mem c a q).1]
    intro e he
    have hqe : cw c p q = cw c a q - cw c a p := by
      rcases acc_cw_cases c a p q with ⟨_, h1⟩ | ⟨hlt, _⟩
      · exact h1
      · exact (not_lt_of_ge hpq hlt).elim
    rcases acc_cw_cases c a p e with ⟨_, h1⟩ | ⟨hlt, _⟩
    · have hh := h e he
      rw [hqe, h1] at hh
      exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨hlt, hlt.trans_le hpq⟩
  have backward : ∀ {p q : P}, cw c a p ≤ cw c a q →
      (∀ e ∈ E, (cw c a e < cw c a p ∧ cw c a e < cw c a q) ∨
        (cw c a p < cw c a e ∧ cw c a q < cw c a e)) →
      ∀ e ∈ E, cw c p q < cw c p e := by
    intro p q hpq h e he
    rcases acc_cw_cases c a p q with ⟨_, h1⟩ | ⟨hlt, _⟩
    · rcases acc_cw_cases c a p e with ⟨hle, h2⟩ | ⟨_, h2⟩
      · rcases h e he with ⟨hh, _⟩ | ⟨_, hh⟩ <;> linarith
      · rw [h1, h2]
        linarith [(fc_cw_mem c a q).2, (fc_cw_mem c a e).1]
    · exact (not_lt_of_ge hpq hlt).elim
  constructor
  · rintro (h | h)
    · exact forward h
    · intro e he
      rcases forward h e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1⟩
  · intro h
    rcases le_total (cw c a x) (cw c a y) with hle | hle
    · exact Or.inl (backward hle h)
    · refine Or.inr (backward hle fun e he => ?_)
      rcases h e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1⟩

/-- Patching `f` onto `W ⊆ S` (using `f x` for `x ∈ W` and `x` otherwise) sends `S` onto the untouched part `S \ W` together with the image `W.image f`. -/
private theorem mlug_patch_image {S W : Finset P} (hW : W ⊆ S) (f : P → P) :
    S.image (fun x => if x ∈ W then f x else x) = (S \ W) ∪ W.image f := by
  classical
  ext y
  rw [Finset.mem_image, Finset.mem_union]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hw : x ∈ W
    · exact Or.inr (by simpa only [ite_eq_left hw] using Finset.mem_image_of_mem f hw)
    · exact Or.inl (by simpa only [ite_eq_right hw] using Finset.mem_sdiff.2 ⟨hx, hw⟩)
  · rintro (hy | hy)
    · obtain ⟨hyS, hyW⟩ := Finset.mem_sdiff.1 hy
      exact ⟨y, hyS, ite_eq_right hyW⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨x, hW hx, ite_eq_left hx⟩

/-- If `f` is injective on `W` and no value `f x` for `x ∈ W` lands in the untouched part `S \ W`, then the patched map (using `f` on `W` and the identity elsewhere) is injective on `S`. -/
private theorem mlug_patch_inj {S W : Finset P} {f : P → P}
    (hf : Set.InjOn f (W : Set P)) (havoid : ∀ x ∈ W, f x ∉ S \ W) :
    Set.InjOn (fun x => if x ∈ W then f x else x) (S : Set P) := by
  classical
  intro x hx y hy he
  by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W
  · exact hf hxW hyW (by simpa only [ite_eq_left hxW, ite_eq_left hyW] using he)
  · have hxy : f x = y := by simpa only [ite_eq_left hxW, ite_eq_right hyW] using he
    exfalso
    apply havoid x hxW
    rw [hxy]
    exact Finset.mem_sdiff.2 ⟨hy, hyW⟩
  · have hyx : f y = x := by simpa only [ite_eq_right hxW, ite_eq_left hyW] using he.symm
    exfalso
    apply havoid y hyW
    rw [hyx]
    exact Finset.mem_sdiff.2 ⟨hx, hxW⟩
  · simpa only [ite_eq_right hxW, ite_eq_right hyW] using he

/-- For a valid set `S` and a relocation `R` of `S`, with `a ∈ extPts S` and `U := extPts S ∪ R`: `U` is valid with the same centre as `S`, and there is an order isomorphism `f` from `S` to `U` fixing every external point and sending each internal point `x` to a point of `R` on the SEC of `S` in the same sector as `x` with respect to `extPts S`. -/
private theorem mlug_relocation_order {S R : Finset P} (hv : IsValid S)
    (hR : IsRelocation S R) {a : P} (ha : a ∈ extPts S) :
    let U := extPts S ∪ R
    IsValid U ∧ center U = center S ∧
      ∃ f, IsOrderIso S U f ∧ (∀ e ∈ extPts S, f e = e) ∧
        ∀ x ∈ intPts S, f x ∈ R ∧ OnSEC S (f x) ∧
          SameSector (center S) (extPts S) x (f x) := by
  classical
  have hvU := (std_relocation_valid hv hR).1
  obtain ⟨f, hf, rfl⟩ := hR
  let E := extPts S
  let I := intPts S
  let U := E ∪ I.image f
  change IsValid U ∧ center U = center S ∧ _
  have hIE : S \ I = E := by
    ext z
    simp only [I, E, intPts, extPts, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hE : E ⊆ S := Finset.filter_subset _ _
  have hI : I ⊆ S := Finset.filter_subset _ _
  have hEU : E ⊆ U := Finset.subset_union_left
  have hOn : ∀ z ∈ U, OnSEC S z := by
    intro z hz
    rcases Finset.mem_union.1 hz with he | hi
    · exact (fc_ext_mem he).2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
      exact (hf.2 x hx).1
  have hc : center U = center S :=
    (ft_center_radius (⟨a, hE ha⟩ : S.Nonempty) hEU hOn).1
  let F : P → P := fun x => if x ∈ I then f x else x
  have himg : S.image F = U := by
    change S.image (fun x => if x ∈ I then f x else x) = E ∪ I.image f
    rw [mlug_patch_image hI f, hIE]
  have hinj : Set.InjOn F (S : Set P) := by
    apply mlug_patch_inj hf.1
    rw [hIE]
    exact fun x hx => fr_sameSector_ne (hf.2 x hx).2
  have hcard : U.card = S.card := by rw [← himg, Finset.card_image_of_injOn hinj]
  have hfixF : ∀ e ∈ E, F e = e := by
    intro e he
    exact ite_eq_right (fun hi => (fc_int_mem hi).2 (fc_ext_mem he).2)
  have hRank : ∀ e ∈ E, mlugRank U a e = mlugRank S a e := by
    intro e he
    have heF := hfixF e he
    have hr := mlug_image_rank himg hinj (a := a) (b := a) (x := e) (by
      intro z hz
      rw [hc, heF]
      by_cases hzI : z ∈ I
      · rw [show F z = f z from ite_eq_left hzI]
        rcases (mlug_sector_sides ha).1 (hf.2 z hzI).2 e he with h | h
        · exact ⟨fun hh => (lt_asymm hh h.1).elim, fun hh => (lt_asymm hh h.2).elim⟩
        · exact ⟨fun _ => h.2, fun _ => h.1⟩
      · rw [show F z = z from ite_eq_right hzI])
    simpa only [heF] using hr
  let g : P → P := fun z => cwSeq U a (mlugRank S a z)
  have hCU : ¬ IsCoRadial U := hvU.2.1
  have hg : IsOrderIso S U g := acc_iso hv.2.1 hCU hcard (hE ha) (hEU ha)
  have hfix : ∀ e ∈ E, g e = e := fun e he =>
    acc_seq_rank_eq hCU (hEU ha) (hEU he) (hRank e he)
  refine ⟨hvU, hc, g, hg, hfix, fun x hx => ?_⟩
  have hxS := hI hx
  have hxU : g x ∈ U := hg.1.mapsTo hxS
  have hsector : SameSector (center S) E x (g x) := by
    apply (mlug_sector_sides ha).2
    intro e he
    have hxe : x ≠ e := by
      intro heq
      exact (fc_int_mem hx).2 (by rw [heq]; exact (fc_ext_mem he).2)
    have hne : cw (center S) a x ≠ cw (center S) a e :=
      fun heq => hxe (fc_theta_inj hv.2.1 hxS (hE he) heq)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hh := (mlug_iso_angle_lt hg hv.2.1 hCU (hE ha) hxS (hE he)).2 hlt
      rw [hc, hfix a ha, hfix e he] at hh
      exact Or.inr ⟨hlt, hh⟩
    · have hh := (mlug_iso_angle_lt hg hv.2.1 hCU (hE ha) (hE he) hxS).2 hlt
      rw [hc, hfix a ha, hfix e he] at hh
      exact Or.inl ⟨hlt, hh⟩
  exact ⟨(Finset.mem_union.1 hxU).resolve_left (fr_sameSector_ne hsector),
    hOn _ hxU, hsector⟩

/-- A concordance class `C` of a non-co-radial set `S` is determined by any of its members: if `a ∈ C`, then `C = concordanceClass S a`. -/
private theorem mlug_class_at {S C : Finset P} (hS : ¬ IsCoRadial S)
    (hC : IsConcordanceClass S C) {a : P} (ha : a ∈ C) :
    C = concordanceClass S a := by
  rcases hC with ⟨b, hb, rfl⟩
  obtain ⟨haS, hba⟩ := Finset.mem_filter.1 ha
  ext z
  by_cases hz : z ∈ S
  · simp only [concordanceClass, Finset.mem_filter, hz, true_and]
    rw [acc_concordant_iff hS a hb hz, acc_concordant_iff hS a haS hz,
      (acc_concordant_iff hS a hb haS).1 hba]
  · simp [concordanceClass, hz]

/-- For a non-co-radial set `S` and `a, x ∈ S`, concordance of `x` with `a` is equivalent to the clockwise angle from `a` around `center S` being exactly `2 * (mlugRank S a x : ℝ) * Real.pi / S.card`. -/
private theorem mlug_rank_concordance {S : Finset P} (hS : ¬ IsCoRadial S)
    {a x : P} (ha : a ∈ S) (hx : x ∈ S) :
    Concordant S a x ↔
      cw (center S) a x = 2 * (mlugRank S a x : ℝ) * Real.pi / S.card := by
  constructor
  · intro h
    obtain ⟨k, hk, hc⟩ := acc_of_res hS a ha hx ((acc_concordant_iff hS a ha hx).1 h)
    rw [acc_le_card hS hx] at hc
    have he : k = mlugRank S a x := by unfold mlugRank; omega
    simpa only [he] using hk
  · intro h
    exact ⟨mlugRank S a x, Or.inl ⟨h, acc_le_card hS hx⟩⟩

private theorem mlug_grid_anchor {M : Finset P} (hv : IsValid M) {a : P} (ha : OnSEC M a) :
    ∃ φ, a ∈ (Finset.range M.card).image (polyVertex (center M) (radius M) φ M.card) := by
  have hr := ft_radius_pos hv
  let φ := argAt (center M) a
  have harg : argAt (center M) (polyVertex (center M) (radius M) φ M.card 0) =
      argAt (center M) a := by
    unfold polyVertex
    rw [acc_arg_polar _ hr]
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    change toIocMod Real.two_pi_pos (-Real.pi) φ = φ
    rw [toIocMod_eq_self]
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have he : polyVertex (center M) (radius M) φ M.card 0 = a := by
    apply mlg_eq_of_cw (c := center M) (p := a)
    · rw [acc_poly_norm _ hr.le, ← dist_eq_norm]
      exact ha.symm
    · unfold cw
      rw [harg]
  refine ⟨φ, Finset.mem_image.2 ⟨0, Finset.mem_range.2 ?_, he⟩⟩
  have := hv.1
  omega

private theorem mlug_grid_match {M S : Finset P} (hv : IsValid M) (hc : center S = center M)
    (hn : S.card = M.card) (hS : ¬ IsCoRadial S) {φ : ℝ} {a x y : P}
    (ha : a ∈ S) (hx : x ∈ S) (hxs : OnSEC M x) (hcon : Concordant S a x)
    (haG : a ∈ (Finset.range M.card).image (polyVertex (center M) (radius M) φ M.card))
    (hyG : y ∈ (Finset.range M.card).image (polyVertex (center M) (radius M) φ M.card))
    (hrk : mlugRank S a x = mlugRank
      ((Finset.range M.card).image (polyVertex (center M) (radius M) φ M.card)) a y) :
    x = y := by
  have hr := ft_radius_pos hv
  have hn2 : 2 ≤ M.card := by have := hv.1; omega
  have hG := acc_poly_noCoRad (center M) hr φ hn2
  have hcG := (acc_poly_center (center M) hr φ hn2).1
  have hnG := acc_poly_card (center M) hr φ (by omega : 0 < M.card)
  have h1 := (mlug_rank_concordance hS ha hx).1 hcon
  have h2 := (mlug_rank_concordance hG haG hyG).1
    (acc_poly_conc (center M) hr φ hn2 haG hyG)
  rw [hc, hn, hrk] at h1
  rw [hcG, hnG] at h2
  apply mlg_eq_of_cw (c := center M) (p := a)
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hyG
    rw [acc_poly_norm _ hr.le, ← dist_eq_norm]
    exact hxs
  · exact h1.trans h2.symm

private theorem mlug_target_spec {S : Finset P} (hex : ∃ f, IsTargetMap S f) :
    IsTargetMap S (target S) := by
  have he : target S = Classical.choose hex := by
    funext x
    unfold target
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [he]
  exact Classical.choose_spec hex

private theorem mlug_pick_property {S : Finset P} {Q : Finset P → Prop}
    (hne : (pickClass S Q).Nonempty) : Q (pickClass S Q) := by
  classical
  by_cases h : (S.filter fun x => Q (analogyClass S x)).Nonempty
  · rw [pickClass, dite_eq_left h]
    obtain ⟨w, hw, he⟩ := Finset.mem_image.1 (Finset.min'_mem _ (h.image (mu S)))
    rw [← he]
    exact (Finset.mem_filter.1 hw).2
  · rw [pickClass, dite_eq_right h] at hne
    simp at hne

private theorem mlug_walkers_improvable {A : Finset P} (hv : IsValid A) (hbig : 5 < A.card)
    (hon : ∀ x ∈ A, OnSEC A x) (hne : (stdWalker A).Nonempty) (hu : ¬ IsLocked A) :
    IsImprovable A (stdWalker A) := by
  classical
  have hr := ft_radius_pos hv
  have hprime := acc_primeSet hr hon
  have hfoot : footSet A = A := by
    simpa only [primeSet, ite_eq_right (acc_not_ready hon)] using hprime
  have hstd : stdWalker A = A.filter (fun z => z ∈ walkersOnSEC A) := by
    ext z
    simp only [stdWalker, Finset.mem_filter, hfoot]
    constructor
    · rintro ⟨hz, hw⟩
      exact ⟨hz, by simpa only [mlg_foot_self hr (hon z hz)] using hw⟩
    · rintro ⟨hz, hw⟩
      exact ⟨hz, by simpa only [mlg_foot_self hr (hon z hz)] using hw⟩
  have hne' : (walkersOnSEC A).Nonempty := by
    obtain ⟨w, hw⟩ := hne
    rw [hstd] at hw
    exact ⟨w, (Finset.mem_filter.1 hw).2⟩
  have hwalk : walkersOnSEC A = pickClass A (IsImprovable A) := by
    unfold walkersOnSEC at hne' ⊢
    split_ifs at hne' ⊢ <;> first | rfl | contradiction
  have hsub : pickClass A (IsImprovable A) ⊆ A := by
    intro x hx
    unfold pickClass at hx
    split_ifs at hx
    · exact (Finset.mem_filter.1 hx).1
    · exact (Finset.notMem_empty _ hx).elim
  have he : stdWalker A = pickClass A (IsImprovable A) := by
    rw [hstd, hwalk]
    ext x
    exact ⟨fun hx => (Finset.mem_filter.1 hx).2, fun hx => Finset.mem_filter.2 ⟨hsub hx, hx⟩⟩
  rw [he] at hne ⊢
  exact mlug_pick_property hne

private theorem mlug_original_pool_witness {A : Finset P} (hv : IsValid A) (hbig : 5 < A.card)
    (hon : ∀ x ∈ A, OnSEC A x) (hne : (stdWalker A).Nonempty)
    (hm : ManyLinkRadialFacts A) (ha : ¬ HasAxis A) (hu : ¬ IsLocked A)
    (hunsat : ∀ x ∈ stdWalker A, ¬ Satisfied A x) :
    ∃ C ∈ heaviestClasses A Finset.card, C ⊆ A \ stdWalker A ∧
      ∃ R, IsRelocation (manyLinkMiddle A) R ∧
        IsConcordanceClass ((A \ stdWalker A) ∪ R) (C ∪ R) := by
  classical
  let W := stdWalker A
  let E := A \ W
  let M := manyLinkMiddle A
  let τ := target A
  have hr := ft_radius_pos hv
  have hW : W ⊆ A := fun _ hx => (Finset.mem_filter.1 hx).1
  have hE : E ⊆ A := Finset.sdiff_subset
  have himprovable := mlug_walkers_improvable hv hbig hon hne hu
  have hreach : ∀ x ∈ W, SameSector (center A) E x (τ x) := by
    intro x hx
    have he : E ⊆ A.erase x := by
      intro e he
      refine Finset.mem_erase.2 ⟨?_, hE he⟩
      intro heq
      exact (Finset.mem_sdiff.1 he).2 (by rw [heq]; exact hx)
    rcases himprovable.2.2 x hx with h | h
    · exact Or.inl fun e hmem => h e (he hmem)
    · exact Or.inr fun e hmem => h e (he hmem)
  have heA : extPts A = A := Finset.filter_true_of_mem hon
  obtain ⟨σ, φ, t, ht⟩ := mlug_target_spec (acc_exists_target hv hon ha)
  dsimp only at ht
  rw [acc_primeSet hr hon] at ht
  obtain ⟨_, hσ, ht, hτ, hcase⟩ := ht
  rw [heA] at hσ
  let G := (Finset.range A.card).image (polyVertex (center A) (radius A) φ A.card)
  have hτt : ∀ x ∈ A, τ x = t x := by
    intro x hx
    simpa only [hσ x hx] using hτ x hx
  have hτiso : IsOrderIso A G τ :=
    mlg_iso_congr ht (fun x hx => (hτt x hx).symm)
  obtain ⟨C, hCh, hCfix⟩ : ∃ C, ChosenClass A (pool1 A) C ∧ ∀ x ∈ C, t x = x := by
    rcases hcase with ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact (acc_not_ready hon h).elim
    · exact (ha h).elim
    · exact (ha h).elim
  have hHeavy := acc_pool1_sub A hCh.1
  obtain ⟨hCclass, _⟩ := acc_class_of_heavy hHeavy
  have hCA : C ⊆ A := by
    obtain ⟨b, _, rfl⟩ := hCclass
    exact Finset.filter_subset _ _
  have hfix : ∀ x ∈ C, τ x = x := fun x hx => (hτt x (hCA hx)).trans (hCfix x hx)
  have hCE : C ⊆ E := by
    intro x hx
    refine Finset.mem_sdiff.2 ⟨hCA hx, fun hxW => hunsat x hxW ?_⟩
    exact (mlg_foot_self hr (hon x (hCA hx))).trans (hfix x hx).symm
  obtain ⟨a, haC, _⟩ := hCh.2
  have haE := hCE haC
  have haA := hCA haC
  have hCa := mlug_class_at hv.2.1 hCclass haC
  have haG : a ∈ G := by
    have he := hτiso.1.mapsTo haA
    rwa [hfix a haC] at he
  let R := W.image τ
  let V := E ∪ R
  have hτon : ∀ x ∈ A, OnSEC A (τ x) := by
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 (show τ x ∈ G from hτiso.1.mapsTo hx)
    unfold OnSEC
    rw [← hj, dist_eq_norm]
    exact acc_poly_norm _ hr.le _ _ _
  let f : P → P := fun z => τ (center A + (3 : ℝ) • (z - center A))
  have hf : ∀ x ∈ W, f (antiFoot A x) = τ x := by
    intro x hx
    change τ (center A + (3 : ℝ) • (antiFoot A x - center A)) = τ x
    rw [mlg_anti_sub hr (hon x (hW hx)), smul_smul,
      show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, one_smul]
    congr 1
    abel
  have hrel : IsRelocation M R := by
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy he
      change x ∈ intPts M at hx
      change y ∈ intPts M at hy
      rw [hm.internal] at hx hy
      obtain ⟨u, huW, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨v, hvW, rfl⟩ := Finset.mem_image.1 hy
      rw [hf u huW, hf v hvW] at he
      exact congrArg (antiFoot A) (hτiso.1.injOn (hW huW) (hW hvW) he)
    · intro z hz
      rw [hm.internal] at hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      rw [hf x hx]
      refine ⟨?_, ?_⟩
      · unfold OnSEC
        rw [hm.center_eq, hm.radius_eq]
        exact hτon x (hW hx)
      · have harg := mlg_arg (by norm_num : (0 : ℝ) < 1 / 3)
          (mlg_anti_sub hr (hon x (hW hx)))
        rw [hm.center_eq, hm.external]
        simpa only [SameSector, cw, harg] using hreach x hx
    · change W.image τ = (intPts M).image f
      rw [hm.internal, Finset.image_image]
      exact Finset.image_congr fun x hx => (hf x (Finset.mem_coe.1 hx)).symm
  have hvV : IsValid V := by
    have h := (std_relocation_valid hm.valid hrel).1
    rw [hm.external] at h
    exact h
  have honV : ∀ x ∈ V, OnSEC M x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · have hxE : x ∈ extPts M := by rw [hm.external]; exact hx
      exact (fc_ext_mem hxE).2
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      unfold OnSEC
      rw [hm.center_eq, hm.radius_eq]
      exact hτon z (hW hz)
  have hneM : M.Nonempty := Finset.card_pos.1 (by have hM : 5 ≤ M.card := hm.valid.1; omega)
  have hcV : center V = center A := (ft_center_radius hneM
    (show extPts M ⊆ V by rw [hm.external]; exact Finset.subset_union_left) honV).1.trans hm.center_eq
  let F : P → P := fun x => if x ∈ W then τ x else x
  have himg : A.image F = V := mlug_patch_image hW τ
  have hinj : Set.InjOn F (A : Set P) :=
    mlug_patch_inj (hτiso.1.injOn.mono (Finset.coe_subset.2 hW))
      (fun x hx => fr_sameSector_ne (hreach x hx))
  have hnV : V.card = A.card := by rw [← himg, Finset.card_image_of_injOn hinj]
  have hn2 : 2 ≤ A.card := by omega
  have hcG := (acc_poly_center (center A) hr φ hn2).1
  have hCG := acc_poly_noCoRad (center A) hr φ hn2
  have hnG := mlug_iso_card hτiso
  have hRank : ∀ x ∈ A, mlugRank V a (F x) = mlugRank A a x := by
    intro x hx
    apply mlug_image_rank himg hinj (a := a) (b := a)
    intro z hz
    rw [hcV]
    by_cases hzW : z ∈ W <;> by_cases hxW : x ∈ W
    · have hh := (mlug_iso_angle_lt hτiso hv.2.1 hCG haA hz hx).symm
      rw [hcG, hfix a haC] at hh
      simpa only [F, ite_eq_left hzW, ite_eq_left hxW] using hh
    · have hxE : x ∈ E := Finset.mem_sdiff.2 ⟨hx, hxW⟩
      simp only [F, ite_eq_left hzW, ite_eq_right hxW]
      rcases (mlug_sector_sides haE).1 (hreach z hzW) x hxE with h | h
      · exact ⟨fun hh => (lt_asymm hh h.1).elim, fun hh => (lt_asymm hh h.2).elim⟩
      · exact ⟨fun _ => h.2, fun _ => h.1⟩
    · have hzE : z ∈ E := Finset.mem_sdiff.2 ⟨hz, hzW⟩
      simp only [F, ite_eq_right hzW, ite_eq_left hxW]
      rcases (mlug_sector_sides haE).1 (hreach x hxW) z hzE with h | h
      · exact ⟨fun _ => h.2, fun _ => h.1⟩
      · exact ⟨fun hh => (lt_asymm hh h.1).elim, fun hh => (lt_asymm hh h.2).elim⟩
    · simp only [F, ite_eq_right hzW, ite_eq_right hxW]
  have haV : a ∈ V := Finset.mem_union_left _ haE
  have hClass : ∀ x ∈ A, Concordant V a (F x) ↔ x ∈ W ∨ x ∈ C := by
    intro x hx
    have hxV : F x ∈ V := by rw [← himg]; exact Finset.mem_image_of_mem F hx
    rw [mlug_rank_concordance hvV.2.1 haV hxV, hRank x hx, hcV, hnV]
    by_cases hxW : x ∈ W
    · rw [show F x = τ x from ite_eq_left hxW]
      have hh := (mlug_rank_concordance hCG haG (hτiso.1.mapsTo hx)).1
        (acc_poly_conc (center A) hr φ hn2 haG (hτiso.1.mapsTo hx))
      have hrg := mlug_iso_rank hτiso hv.2.1 hCG haA hx
      rw [hfix a haC] at hrg
      rw [hcG, hnG, hrg] at hh
      exact ⟨fun _ => Or.inl hxW, fun _ => hh⟩
    · rw [show F x = x from ite_eq_right hxW, ← mlug_rank_concordance hv.2.1 haA hx, hCa]
      exact ⟨fun hh => Or.inr (Finset.mem_filter.2 ⟨hx, hh⟩),
        fun hh => (Finset.mem_filter.1 (hh.resolve_left hxW)).2⟩
  refine ⟨C, hHeavy, hCE, R, hrel, a, haV, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl, hmem⟩ : ∃ x ∈ A, F x = y ∧ (x ∈ W ∨ x ∈ C) := by
      rcases Finset.mem_union.1 hy with hy | hy
      · exact ⟨y, hCA hy, ite_eq_right (Finset.mem_sdiff.1 (hCE hy)).2, Or.inr hy⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨x, hW hx, ite_eq_left hx, Or.inl hx⟩
    have hxV : F x ∈ V := by rw [← himg]; exact Finset.mem_image_of_mem F hx
    exact Finset.mem_filter.2 ⟨hxV, (hClass x hx).2 hmem⟩
  · intro hy
    obtain ⟨hyV, hyc⟩ := Finset.mem_filter.1 hy
    change y ∈ V at hyV
    rw [← himg] at hyV
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hyV
    rcases (hClass x hx).1 hyc with hxW | hxC
    · exact Finset.mem_union_right _ (by
        simpa only [F, ite_eq_left hxW] using Finset.mem_image_of_mem τ hxW)
    · exact Finset.mem_union_left _ (by
        simpa only [F, ite_eq_right (Finset.mem_sdiff.1 (hCE hxC)).2] using hxC)

theorem mlug_target_reloc {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : ¬ HasAxis A) (hb : ¬ HasAxis B)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hu : ¬ IsLocked A) (hT : ¬ HasAxis (primeSet (manyLinkMiddle A))) :
    IsRelocation (manyLinkMiddle A)
      ((intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A))) := by
  classical
  let M := manyLinkMiddle A
  let E := extPts M
  let T := primeSet M
  have hvA := h.2.1
  have honA := h.2.2.1
  have hbig : 5 < A.card := by have hc := h.1; omega
  have hWne : (stdWalker A).Nonempty := by
    obtain ⟨w, hw, _⟩ := hm.some_unsatisfied
    exact ⟨w, hw⟩
  obtain ⟨C₀, hC₀, hCE, R₀, hR₀, hRc₀⟩ :=
    mlug_original_pool_witness hvA hbig honA hWne hm ha hu hg.walkers_unsatisfied
  have hCE' : C₀ ⊆ E := by change C₀ ⊆ extPts M; rw [hm.external]; exact hCE
  obtain ⟨⟨b, hbA, hC₀b⟩, hmax⟩ := acc_class_of_heavy hC₀
  have hbC : b ∈ C₀ := by
    rw [hC₀b]
    exact Finset.mem_filter.2 ⟨hbA, concordant_refl honA hbA⟩
  have hbE := hCE' hbC
  have hprime : T = extPts M ∪ principalReloc M := by
    change primeSet M = _
    rw [primeSet, ite_eq_left hm.ready]
  obtain ⟨hvT, hcT, σ, hσ, hσfix, _⟩ := mlug_relocation_order hm.valid hp.1 hbE
  rw [← hprime] at hvT hcT hσ
  have hEM : E ⊆ M := Finset.filter_subset _ _
  have hEA : E ⊆ A := by change extPts M ⊆ A; rw [hm.external]; exact Finset.sdiff_subset
  have hET : E ⊆ T := by rw [hprime]; exact Finset.subset_union_left
  have hAT := mlg_iso_comp (mlg_rad_facts hvA honA hm) hσ
  have hATfix : ∀ x ∈ E, σ (mlgRad A x) = x := by
    intro x hx
    have hx' : x ∈ A \ stdWalker A := by rw [← hm.external]; exact hx
    rw [mlgRad, ite_eq_right (Finset.mem_sdiff.1 hx').2, hσfix x hx]
  have hcon : ∀ x ∈ E, ∀ y ∈ E, Concordant T x y ↔ Concordant A x y :=
    fun x hx y hy => mlg_concordant hAT (hcT.trans hm.center_eq) hvA.2.1 hvT.2.1
      (mlug_iso_card hAT) (hEA hx) (hEA hy) (hATfix x hx) (hATfix y hy)
  let D₀ := concordanceClass T b
  have hD₀ : E ∩ D₀ = C₀ := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxE, hxD⟩ := Finset.mem_inter.1 hx
      rw [hC₀b]
      exact Finset.mem_filter.2 ⟨hEA hxE, (hcon b hbE x hxE).1 (Finset.mem_filter.1 hxD).2⟩
    · intro hx
      have hxE := hCE' hx
      rw [hC₀b] at hx
      exact Finset.mem_inter.2 ⟨hxE, Finset.mem_filter.2
        ⟨hET hxE, (hcon b hbE x hxE).2 (Finset.mem_filter.1 hx).2⟩⟩
  let H := heaviestClasses T fun D => (D ∩ E).card
  let H' := H.filter fun D => ∃ R, IsRelocation M R ∧
    IsConcordanceClass (E ∪ R) ((E ∩ D) ∪ R)
  have hDcard : (D₀ ∩ E).card = C₀.card := by rw [Finset.inter_comm, hD₀]
  have hDimg : D₀ ∈ T.image (concordanceClass T) :=
    Finset.mem_image_of_mem _ (hET hbE)
  have hDH : D₀ ∈ H := by
    unfold H heaviestClasses
    refine Finset.mem_filter.2 ⟨hDimg, fun D hD => ?_⟩
    change (D ∩ E).card ≤ (D₀ ∩ E).card
    rw [hDcard]
    by_cases hd : (D ∩ E).Nonempty
    · obtain ⟨d, hd⟩ := hd
      obtain ⟨hdD, hdE⟩ := Finset.mem_inter.1 hd
      have hDC : IsConcordanceClass T D := by
        obtain ⟨z, hz, he⟩ := Finset.mem_image.1 hD
        exact ⟨z, hz, he.symm⟩
      rw [mlug_class_at hvT.2.1 hDC hdD]
      refine (Finset.card_le_card (show concordanceClass T d ∩ E ⊆
        concordanceClass A d from fun x hx => ?_)).trans
        (hmax _ (Finset.mem_image_of_mem _ (hEA hdE)))
      obtain ⟨hxD, hxE⟩ := Finset.mem_inter.1 hx
      exact Finset.mem_filter.2 ⟨hEA hxE, (hcon d hdE x hxE).1 (Finset.mem_filter.1 hxD).2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hd, Finset.card_empty]
      exact Nat.zero_le _
  have hDH' : D₀ ∈ H' := by
    refine Finset.mem_filter.2 ⟨hDH, R₀, hR₀, ?_⟩
    rw [hD₀]
    change IsConcordanceClass (extPts (manyLinkMiddle A) ∪ R₀) (C₀ ∪ R₀)
    rwa [hm.external]
  have hpool : pool2 M T = H' := by
    unfold pool2
    change (if H'.Nonempty then H' else H) = H'
    rw [ite_eq_left (show H'.Nonempty from ⟨D₀, hDH'⟩)]
  have hqual : ∀ C ∈ pool2 M T, IsConcordanceClass T C ∧ (C ∩ E).Nonempty ∧
      ∃ R, IsRelocation M R ∧ IsConcordanceClass (E ∪ R) ((E ∩ C) ∪ R) := by
    intro C hC
    rw [hpool] at hC
    obtain ⟨hCH, hR⟩ := Finset.mem_filter.1 hC
    unfold H heaviestClasses at hCH
    obtain ⟨hCimg, hCmax⟩ := Finset.mem_filter.1 hCH
    obtain ⟨z, hz, he⟩ := Finset.mem_image.1 hCimg
    have hle : (D₀ ∩ E).card ≤ (C ∩ E).card := hCmax D₀ hDimg
    rw [hDcard] at hle
    exact ⟨⟨z, hz, he.symm⟩, Finset.card_pos.1 ((Finset.card_pos.2 ⟨b, hbC⟩).trans_le hle), hR⟩
  have hbu : b ∈ (pool2 M T).biUnion id := by
    refine Finset.mem_biUnion.2 ⟨D₀, by rwa [hpool], ?_⟩
    exact Finset.mem_filter.2 ⟨hET hbE, (acc_concordant_iff hvT.2.1 b (hET hbE) (hET hbE)).2 rfl⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image _ (mu T) ⟨b, hbu⟩
  obtain ⟨C, hCp, hzC⟩ := Finset.mem_biUnion.1 hz
  have hCh : ChosenClass T (pool2 M T) C :=
    ⟨hCp, z, hzC, fun D hD y hy => hmin y (Finset.mem_biUnion.2 ⟨D, hD, hy⟩)⟩
  obtain ⟨hCC, ⟨a, haCE⟩, _⟩ := hqual C hCp
  have haE := (Finset.mem_inter.1 haCE).2
  have haT := hET haE
  have hCa := mlug_class_at hvT.2.1 hCC (Finset.mem_inter.1 haCE).1
  obtain ⟨φ, haG⟩ := mlug_grid_anchor hm.valid (fc_ext_mem haE).2
  let G := (Finset.range M.card).image (polyVertex (center M) (radius M) φ M.card)
  have hM : 5 ≤ M.card := hm.valid.1
  have hnr : 2 ≤ M.card := by omega
  have hr := ft_radius_pos hm.valid
  have hCG := acc_poly_noCoRad (center M) hr φ hnr
  have hGT : G.card = T.card := (acc_poly_card (center M) hr φ
    (by omega : 0 < M.card)).trans (mlug_iso_card hσ).symm
  let t : P → P := fun x => cwSeq G a (mlugRank T a x)
  have ht : IsOrderIso T G t := acc_iso hvT.2.1 hCG hGT haT haG
  have hta : t a = a := by
    have hrank : mlugRank T a a = 0 := by
      change mlugRank T a (cwSeq T a 0) = 0
      exact fc_seq_rank hvT.2.1 haT 0 (Finset.card_pos.2 ⟨a, haT⟩)
    change cwSeq G a (mlugRank T a a) = a
    rw [hrank]; rfl
  have htfix : ∀ x ∈ C ∩ E, t x = x := by
    intro x hx
    obtain ⟨hxC, hxE⟩ := Finset.mem_inter.1 hx
    rw [hCa] at hxC
    have hxT := hET hxE
    have hrk := mlug_iso_rank ht hvT.2.1 hCG haT hxT
    rw [hta] at hrk
    exact (mlug_grid_match hm.valid hcT (mlug_iso_card hσ) hvT.2.1 haT hxT
      (fc_ext_mem hxE).2 (Finset.mem_filter.1 hxC).2 haG (ht.1.mapsTo hxT) hrk.symm).symm
  have hex : ∃ f, IsTargetMap M f := by
    refine ⟨fun x => t (σ x), σ, φ, t, ?_⟩
    exact ⟨hσ, hσfix, ht, fun _ _ => rfl, Or.inr (Or.inl ⟨hT, hm.ready, C, hCh, htfix⟩)⟩
  obtain ⟨s, ψ, u, hs, hsfix, huiso, htarget, hcases⟩ := mlug_target_spec hex
  obtain ⟨D, hD, hufix⟩ : ∃ D, ChosenClass T (pool2 M T) D ∧ ∀ x ∈ D ∩ E, u x = x := by
    rcases hcases with ⟨_, hno, _⟩ | ⟨_, _, hD⟩ | ⟨hax, _⟩ | ⟨hax, _⟩
    · exact (hno hm.ready).elim
    · exact hD
    · exact (hT hax).elim
    · exact (hT hax).elim
  obtain ⟨_, ⟨d, hdDE⟩, R, hR, hRc⟩ := hqual D hD.1
  have hdE := (Finset.mem_inter.1 hdDE).2
  let U := E ∪ R
  obtain ⟨hvU, hcU, k, hk, hkfix, hkR⟩ := mlug_relocation_order hm.valid hR hdE
  have hdU : d ∈ U := Finset.mem_union_left _ hdE
  have hclass : (E ∩ D) ∪ R = concordanceClass U d := by
    apply mlug_class_at hvU.2.1 hRc
    exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hdE, (Finset.mem_inter.1 hdDE).1⟩)
  let Q := (Finset.range M.card).image (polyVertex (center M) (radius M) ψ M.card)
  let g : P → P := fun x => u (s x)
  have hgiso : IsOrderIso M Q g := mlg_iso_comp hs huiso
  have hgd : g d = d := by
    change u (s d) = d
    rw [hsfix d hdE, hufix d hdDE]
  have hdM := hEM hdE
  have hdQ : d ∈ Q := by
    have hh := hgiso.1.mapsTo hdM
    rwa [hgd] at hh
  have hCQ := acc_poly_noCoRad (center M) hr ψ hnr
  refine ⟨target M, ⟨?_, ?_⟩, rfl⟩
  · intro x hx y hy he
    have hxM := (fc_int_mem hx).1
    have hyM := (fc_int_mem hy).1
    rw [htarget x hxM, htarget y hyM] at he
    exact hgiso.1.injOn hxM hyM he
  · intro x hx
    have hxM := (fc_int_mem hx).1
    obtain ⟨hxR, hxSEC, hxSector⟩ := hkR x hx
    have hmem : k x ∈ (E ∩ D) ∪ R := Finset.mem_union_right _ hxR
    rw [hclass] at hmem
    have hrkU := mlug_iso_rank hk hm.valid.2.1 hvU.2.1 hdM hxM
    have hrkQ := mlug_iso_rank hgiso hm.valid.2.1 hCQ hdM hxM
    rw [hkfix d hdE] at hrkU
    rw [hgd] at hrkQ
    have he := mlug_grid_match hm.valid hcU (mlug_iso_card hk) hvU.2.1 hdU
      (hk.1.mapsTo hxM) hxSEC (Finset.mem_filter.1 hmem).2 hdQ (hgiso.1.mapsTo hxM)
      (hrkU.trans hrkQ.symm)
    change OnSEC M (target M x) ∧ SameSector (center M) E x (target M x)
    rw [htarget x hxM, ← show k x = u (s x) from he]
    exact ⟨hxSEC, hxSector⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
