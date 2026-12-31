module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondDesign
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodAgreeFinal
public import MobilityMatters.Survey.PatternFormation.Shared.DistSqCoordinates

@[expose] public section

/-!
# The serialised one-axis rule: East-bit invariance and the final configuration

Hub task 6946: obligations 3 (`AgreeObl`) and 4 (`FinalObl`) of the design in `PondDesign.lean` (hub
task 6924).  The rule `pondDest` is **our own (repaired) program in the spirit of Algorithm Pond**
([Flocchini2008Arbitrary] §5.2, pp. 425-434), *not* the printed one.

**`AgreeObl`.**  The robots agree on North only; the East bit exchanges East and West (`flipEast`).
Under `flipEast` every mover is mapped to the mover of the flipped set and every side changes sign
(`ag_kap_fl`, `ag_side_fl`, `ag_anchorSide_fl`).  The only exception is the local East used when the
robots are mirror-symmetric, and a good configuration is not (`ag_kap_ne`).

**`FinalObl`.**  Outside class 0 some robot has a target different from its place (`ag_moves`): with
an anchor, heights that all agree with their targets would be matched (`ag_fix_exists`); a robot
standing on its own target `upPt` would be an anchor (`ag_anchor_of_upPt`).  So a configuration in
which nobody moves is in class 0, and there every robot stands on its place in the frame of the
bottom and the top robot: the robots form the image of `nf F` under a scaling, a translation and
possibly the exchange of East and West (`ag_matched_final`).

| source | Lean name | status |
|---|---|---|
| own: the rule commutes with the exchange of East and West | `destNF_flip` | PROVED (hypotheses: `kap (ax S) S ≠ 0`, at least two robots) |
| own: obligation 3 of hub task 6924 (`Cert.agree`); one-axis agreement, [Flocchini2008Arbitrary] §5 | `agreeObl` | PROVED (no hypothesis beyond those inside `AgreeObl`: `F.Nodup`, `IsNF F (nf F)`, `3 ≤ n`, `Odd n`, `F.card = n`, `pondGood c`) |
| own: obligation 4 of hub task 6924 (`Cert.final`); similarity as in [Flocchini2008Arbitrary] p. 416 | `finalObl` | PROVED (no hypothesis beyond those inside `FinalObl`: the same, and nobody moves) |

`Odd n` is not used by either proof.  The helpers `ag_…` are private.  The shared facts
`ag_eq_or_mir`, `ag_IsKap_unique` and `ag_noAxis` are thin applications of the `pondDesign_…`
lemmas proved in `PondDesign.lean`.  No survey row is booked by this file.
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace PondDesign

open Pod Shared

/-! ## Sides under the exchange of East and West -/

private theorem ag_pt0 (x y : ℝ) : pt x y 0 = x := Pod.pt_apply0 x y

private theorem ag_pt1 (x y : ℝ) : pt x y 1 = y := Pod.pt_apply1 x y

private theorem ag_fl_pt (x y : ℝ) : flipEast (pt x y) = pt (-x) y :=
  P_ext (by rw [af_fl0, ag_pt0, ag_pt0]) (by rw [af_fl1, ag_pt1, ag_pt1])

private theorem ag_eq_or_mir {a : ℝ} {u v : P} (h1 : u 1 = v 1) (h : |u 0 - a| = |v 0 - a|) :
    u = v ∨ mir a v = u :=
  pondDesign_eq_or_mir h1 h

private theorem ag_IsKap_ne {a : ℝ} {X : Finset P} {u : P} (h : IsKap a X u) : u 0 ≠ a := by
  intro e
  apply h.2.1
  have : mir a u = u :=
    P_ext (by simp only [mir, pt_apply0]; linarith) (by simp only [mir, pt_apply1])
  rw [this]; exact h.1

private theorem ag_IsKap_unique {a : ℝ} {X : Finset P} {u v : P} (h1 : IsKap a X u)
    (h2 : IsKap a X v) : u = v := pondDesign_IsKap_unique h1 h2

private theorem ag_IsKap_fl (a : ℝ) (X : Finset P) (u : P) :
    IsKap (-a) (X.image flipEast) (flipEast u) ↔ IsKap a X u := by
  unfold IsKap
  simp only [af_mem, forall_img, af_mir, af_fl0, af_fl1, af_nsub]

/-- The chosen witness is transported by `flipEast`, if it is unique. -/
private theorem ag_choose {Q R : P → Prop} (h : ∀ x, Q (flipEast x) ↔ R x)
    (hu : ∀ u v, Q u → Q v → u = v) (h1 : ∃ y, Q y) (h2 : ∃ x, R x) :
    choose h1 = flipEast (choose h2) :=
  hu _ _ (choose_spec h1) ((h _).mpr (choose_spec h2))

private theorem ag_kap_fl (a : ℝ) (X : Finset P) : kap (-a) (X.image flipEast) = -kap a X := by
  unfold kap
  by_cases h : ∃ u, IsKap a X u
  · have h' := (af_exists _ _ (ag_IsKap_fl a X)).mpr h
    have e := ag_choose (ag_IsKap_fl a X) (fun _ _ => ag_IsKap_unique) h' h
    rw [dite_eq_left h', dite_eq_left h, e, af_fl0]
    rcases lt_or_gt_of_ne (ag_IsKap_ne (choose_spec h)) with g | g
    · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), neg_neg]
    · rw [ite_eq_right (by linarith), ite_eq_left g]
  · rw [dite_eq_right (fun hh => h ((af_exists _ _ (ag_IsKap_fl a X)).mp hh)), dite_eq_right h, neg_zero]

/-- A finite nonempty set has a greatest element for a lexicographic order of two real keys. -/
private theorem ag_lexMax (S : Finset P) (hS : S.Nonempty) (f g : P → ℝ) :
    ∃ u ∈ S, ∀ v ∈ S, f v < f u ∨ (f v = f u ∧ g v ≤ g u) := by
  obtain ⟨u, hu, hm⟩ := S.exists_max_image f hS
  obtain ⟨w, hw, hw'⟩ := (S.filter (fun v => f v = f u)).exists_max_image g
    ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨hwS, hwf⟩ := Finset.mem_filter.mp hw
  refine ⟨w, hwS, fun v hv => ?_⟩
  rw [hwf]
  rcases lt_or_eq_of_le (hm v hv) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hw' v (Finset.mem_filter.mpr ⟨hv, h⟩)⟩

private theorem ag_kap_val {a : ℝ} {X : Finset P} (h : kap a X ≠ 0) : kap a X = 1 ∨ kap a X = -1 := by
  unfold kap at h ⊢
  split_ifs at h ⊢
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl h

private theorem ag_sym_of_kap {a : ℝ} {X : Finset P} (h : kap a X = 0) : ∀ u ∈ X, mir a u ∈ X := by
  by_contra hc
  push Not at hc
  obtain ⟨w, hw, hwm⟩ := hc
  obtain ⟨u, hu, hmax⟩ := ag_lexMax (X.filter (fun v => mir a v ∉ X))
    ⟨w, Finset.mem_filter.mpr ⟨hw, hwm⟩⟩ (fun v => v 1) (fun v => |v 0 - a|)
  obtain ⟨huX, hum⟩ := Finset.mem_filter.mp hu
  have hex : ∃ u, IsKap a X u :=
    ⟨u, huX, hum, fun v hv hvm => hmax v (Finset.mem_filter.mpr ⟨hv, hvm⟩)⟩
  unfold kap at h
  rw [dite_eq_left hex] at h
  split_ifs at h <;> norm_num at h

private theorem ag_ax_of_sym {a : ℝ} {X : Finset P} (hX : X.Nonempty)
    (h : ∀ u ∈ X, mir a u ∈ X) : ax X = a := by
  obtain ⟨p, hp, hpe⟩ := exists_lo hX 0
  obtain ⟨q, hq, hqe⟩ := exists_hi hX 0
  have h1 : mir a p 0 ≤ hi 0 X := le_hi (h p hp) 0
  have h2 : lo 0 X ≤ mir a q 0 := lo_le (h q hq) 0
  simp only [mir, pt_apply0] at h1 h2
  show (lo 0 X + hi 0 X) / 2 = a
  linarith

/-- A set that is not mirror-symmetric in its middle axis has a canonical side for every axis. -/
private theorem ag_kap_ne {S : Finset P} (hS : S.Nonempty) (hk : kap (ax S) S ≠ 0) (a : ℝ) :
    kap a S ≠ 0 := by
  intro h
  apply hk
  rw [ag_ax_of_sym hS (ag_sym_of_kap h)]; exact h

private theorem ag_side_fl {a x : ℝ} {X : Finset P} (h : kap a X ≠ 0) :
    side (-a) (X.image flipEast) (-x) = -side a X x := by
  unfold side
  rw [ag_kap_fl]
  rcases lt_trichotomy a x with g | g | g
  · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_left g]
  · subst g; simp [h]
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_left g, neg_neg]

private theorem ag_side_val (a x : ℝ) (X : Finset P) : side a X x = 1 ∨ side a X x = -1 := by
  unfold side
  split_ifs with h1 h2 h3
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact ag_kap_val h3

private theorem ag_side_ne (a x : ℝ) (X : Finset P) : side a X x ≠ 0 := by
  rcases ag_side_val a x X with h | h <;> rw [h] <;> norm_num

/-! ## The classes under the exchange of East and West -/

private theorem ag_tH_fl (G : Multiset P) (S : Finset P) (i : ℕ) :
    tH G (S.image flipEast) i = tH G S i := by
  unfold tH; rw [af_yB, af_yT]

private theorem ag_Matched_fl (G : Multiset P) (S : Finset P) :
    Matched G (S.image flipEast) ↔ Matched G S := by
  unfold Matched
  simp only [forall_img, af_fl1, af_rk, ag_tH_fl, af_fl_inj.eq_iff]

private theorem ag_IsTopU_fl (S : Finset P) (T : P) :
    IsTopU (S.image flipEast) (flipEast T) ↔ IsTopU S T := by
  unfold IsTopU
  simp only [af_mem, forall_img, af_fl1, ne_eq, af_fl_inj.eq_iff]

private theorem ag_IsBotU_fl (S : Finset P) (T : P) :
    IsBotU (S.image flipEast) (flipEast T) ↔ IsBotU S T := by
  unfold IsBotU
  simp only [af_mem, forall_img, af_fl1, ne_eq, af_fl_inj.eq_iff]

private theorem ag_IsTopU_unique {S : Finset P} {u v : P} (h1 : IsTopU S u) (h2 : IsTopU S v) :
    u = v := by
  by_contra hne
  linarith [h1.2 v h2.1 (Ne.symm hne), h2.2 u h1.1 hne]

private theorem ag_IsBotU_unique {S : Finset P} {u v : P} (h1 : IsBotU S u) (h2 : IsBotU S v) :
    u = v := by
  by_contra hne
  linarith [h1.2 v h2.1 (Ne.symm hne), h2.2 u h1.1 hne]

private theorem ag_xPlace_fl (G : Multiset P) {S : Finset P} (T B : P) (h : kap (B 0) S ≠ 0) (i : ℕ) :
    xPlace G (S.image flipEast) (flipEast T) (flipEast B) i = -xPlace G S T B i := by
  unfold xPlace
  simp only [af_fl0, af_fl1]
  rw [ag_side_fl h]; ring

private theorem ag_matchDest_fl (G : Multiset P) {S : Finset P} (T B p : P)
    (h : kap (B 0) S ≠ 0) :
    matchDest G (S.image flipEast) (flipEast T) (flipEast B) (flipEast p) =
      flipEast (matchDest G S T B p) := by
  unfold matchDest
  simp only [ag_xPlace_fl G T B h, af_fl0, af_fl1, af_rk, af_fl_inj.eq_iff, ne_eq, neg_inj]
  split_ifs <;> simp only [ag_fl_pt]

private theorem ag_IsAnchor_fl (G : Multiset P) (S : Finset P) (T : P) :
    IsAnchor G (S.image flipEast) (flipEast T) ↔ IsAnchor G S T := by
  unfold IsAnchor
  rw [← Finset.image_erase af_fl_inj]
  simp only [ag_IsTopU_fl, af_yT, af_yB, af_xR, af_xL, af_fl0, af_fl1]
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact ⟨h1, h2, Or.inr (by linarith)⟩
    · exact ⟨h1, h2, Or.inl (by linarith)⟩
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact ⟨h1, h2, Or.inr (by linarith)⟩
    · exact ⟨h1, h2, Or.inl (by linarith)⟩

private theorem ag_anchor_ax {G : Multiset P} {S : Finset P} {T : P} (h : IsAnchor G S T)
    (hX : (S.erase T).Nonempty) : T 0 ≠ ax (S.erase T) := by
  obtain ⟨p, hp⟩ := hX
  have a1 : xL (S.erase T) ≤ p 0 := lo_le hp 0
  have a2 : p 0 ≤ xR (S.erase T) := le_hi hp 0
  have a3 : yB (S.erase T) ≤ p 1 := lo_le hp 1
  have a4 := h.1.2 p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
  unfold ax
  intro e
  rcases h.2.2 with g | g <;> linarith

private theorem ag_anchorSide_fl {S : Finset P} {T : P} (h : T 0 ≠ ax (S.erase T)) :
    anchorSide (S.image flipEast) (flipEast T) = -anchorSide S T := by
  unfold anchorSide
  rw [← Finset.image_erase af_fl_inj, af_ax, af_fl0]
  rcases lt_or_gt_of_ne h with g | g
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), neg_neg]
  · rw [ite_eq_right (by linarith), ite_eq_left g]

private theorem ag_anchorSide_ne (S : Finset P) (T : P) : anchorSide S T ≠ 0 := by
  unfold anchorSide; split_ifs <;> norm_num

private theorem ag_lexRk_fl (S : Finset P) (σ : ℝ) (p : P) :
    lexRk (S.image flipEast) (-σ) (flipEast p) = lexRk S σ p := by
  unfold lexRk
  rw [Finset.filter_image, Finset.card_image_of_injective _ af_fl_inj]
  congr 1
  refine Finset.filter_congr (fun x _ => ?_)
  simp only [af_fl0, af_fl1, neg_mul_neg]

private theorem ag_lexLe_fl (σ : ℝ) (p q : P) :
    lexLe (-σ) (flipEast p) (flipEast q) ↔ lexLe σ p q := by
  unfold lexLe
  simp only [af_fl0, af_fl1, neg_mul_neg]

private theorem ag_hT_fl (G : Multiset P) (S : Finset P) (σ : ℝ) (p : P) :
    hT G (S.image flipEast) (-σ) (flipEast p) = hT G S σ p := by
  unfold hT; rw [ag_tH_fl, ag_lexRk_fl]

private theorem ag_IsFix_fl (G : Multiset P) (S : Finset P) (σ : ℝ) (r : P) :
    IsFix G (S.image flipEast) (-σ) (flipEast r) ↔ IsFix G S σ r := by
  unfold IsFix
  simp only [af_mem, forall_img, ag_hT_fl, af_fl1, ag_lexLe_fl]

private theorem ag_lexLe_antisymm {σ : ℝ} (hσ : σ ≠ 0) {p q : P} (h1 : lexLe σ p q)
    (h2 : lexLe σ q p) : p = q := by
  rcases h1 with h | ⟨h, h'⟩ <;> rcases h2 with g | ⟨g, g'⟩
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact P_ext (mul_left_cancel₀ hσ (le_antisymm h' g')) h

private theorem ag_IsFix_unique {G : Multiset P} {S : Finset P} {σ : ℝ} (hσ : σ ≠ 0) {u v : P}
    (h1 : IsFix G S σ u) (h2 : IsFix G S σ v) : u = v := by
  obtain ⟨hu, ⟨a1, a2⟩ | ⟨a1, a2, a3⟩⟩ := h1 <;> obtain ⟨hv, ⟨b1, b2⟩ | ⟨b1, b2, b3⟩⟩ := h2
  · exact ag_lexLe_antisymm hσ (b2 u hu a1) (a2 v hv b1)
  · exfalso; linarith [b1 u hu]
  · exfalso; linarith [a1 v hv]
  · exact ag_lexLe_antisymm hσ (a3 v hv b2) (b3 u hu a2)

private theorem ag_IsUp_fl (S : Finset P) (u : P) :
    IsUp (S.image flipEast) (flipEast u) ↔ IsUp S u := by
  unfold IsUp
  simp only [af_top, af_mem, forall_img, af_ax, af_mir, af_fl0, af_nsub]

private theorem ag_top_mem {S : Finset P} {u : P} (h : u ∈ top S) : u ∈ S ∧ u 1 = yT S :=
  Finset.mem_filter.mp h

private theorem ag_IsUp_unique {S : Finset P} {u v : P} (h1 : IsUp S u) (h2 : IsUp S v) : u = v := by
  have hu := ag_top_mem h1.1
  have hv := ag_top_mem h2.1
  rcases ag_eq_or_mir (hu.2.trans hv.2.symm)
    (le_antisymm (h2.2.2 u h1.1 h1.2.1) (h1.2.2 v h2.1 h2.2.1)) with h | h
  · exact h
  · exact absurd (h ▸ hu.1) h2.2.1

private theorem ag_IsBrk_fl (S : Finset P) (u : P) :
    IsBrk (S.image flipEast) (flipEast u) ↔ IsBrk S u := by
  unfold IsBrk
  simp only [af_mem, forall_img, af_ax, af_fl0, af_fl1, neg_inj]

private theorem ag_IsUp_ne {S : Finset P} {u : P} (h : IsUp S u) : u 0 ≠ ax S := by
  intro e
  apply h.2.1
  have : mir (ax S) u = u :=
    P_ext (by simp only [mir, pt_apply0]; linarith) (by simp only [mir, pt_apply1])
  rw [this]; exact (ag_top_mem h.1).1

private theorem ag_noAxis {S : Finset P} (h : ¬ ∃ m, IsBrk S m) : ∀ v ∈ S, v 0 ≠ ax S :=
  pondDesign_noAxis h

private theorem ag_sg {x c k : ℝ} (hx : x ≠ c) (hk : k ≠ 0) :
    (-c < -x ↔ 0 < -k) ↔ (c < x ↔ 0 < k) := by
  rw [neg_lt_neg_iff, neg_pos]
  have h1 : x < c ↔ ¬ c < x :=
    ⟨fun a b => lt_asymm a b, fun a => lt_of_le_of_ne (not_lt.mp a) hx⟩
  have h2 : k < 0 ↔ ¬ 0 < k :=
    ⟨fun a b => lt_asymm a b, fun a => lt_of_le_of_ne (not_lt.mp a) hk⟩
  rw [h1, h2]; tauto

private theorem ag_IsSide_fl {S : Finset P} (hno : ∀ v ∈ S, v 0 ≠ ax S) (u : P) :
    IsSide (S.image flipEast) (flipEast u) ↔ IsSide S u := by
  unfold IsSide
  rw [af_ax, ag_kap_fl, af_top]
  simp only [forall_img, af_mem, af_fl0, af_nsub, ne_eq, neg_eq_zero]
  constructor
  · rintro ⟨hk, hu, hs, hm⟩
    exact ⟨hk, hu, (ag_sg (hno u (ag_top_mem hu).1) hk).mp hs, fun v hv h =>
      hm v hv ((ag_sg (hno v (ag_top_mem hv).1) hk).mpr h)⟩
  · rintro ⟨hk, hu, hs, hm⟩
    exact ⟨hk, hu, (ag_sg (hno u (ag_top_mem hu).1) hk).mpr hs, fun v hv h =>
      hm v hv ((ag_sg (hno v (ag_top_mem hv).1) hk).mp h)⟩

private theorem ag_IsSide_unique {S : Finset P} (hno : ∀ v ∈ S, v 0 ≠ ax S) {u v : P}
    (h1 : IsSide S u) (h2 : IsSide S v) : u = v := by
  obtain ⟨-, hu, hus, hub⟩ := h1
  obtain ⟨-, hv, hvs, hvb⟩ := h2
  have hu' := ag_top_mem hu
  have hv' := ag_top_mem hv
  rcases ag_eq_or_mir (hu'.2.trans hv'.2.symm)
    (le_antisymm (hvb u hu hus) (hub v hv hvs)) with h | h
  · exact h
  · exfalso
    have e : 2 * ax S - v 0 = u 0 := by
      have := congrArg (fun z : P => z 0) h
      simpa only [mir, pt_apply0] using this
    have hiff : ax S < u 0 ↔ ax S < v 0 := hus.trans hvs.symm
    rcases lt_or_gt_of_ne (hno u hu'.1) with g | g
    · linarith [hiff.mpr (by linarith)]
    · linarith [hiff.mp g]

/-! ## The targets under the exchange of East and West -/

private theorem ag_upPt_fl (G : Multiset P) (X : Finset P) {σ : ℝ} (hσ : σ ≠ 0) :
    upPt G (X.image flipEast) (-σ) = flipEast (upPt G X σ) := by
  have hy : yUp G (X.image flipEast) = yUp G X := by
    unfold yUp; rw [af_yB, af_yT, af_wd]
  unfold upPt
  rw [hy, ag_fl_pt, af_yB, af_xR, af_xL]
  congr 1
  rcases lt_or_gt_of_ne hσ with h | h
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; ring
  · rw [ite_eq_right (by linarith), ite_eq_left h]; ring

private theorem ag_qPt_fl (S : Finset P) (u : P) (σ : ℝ) :
    qPt (S.image flipEast) (flipEast u) (-σ) = flipEast (qPt S u σ) := by
  unfold qPt
  rw [ag_fl_pt, ← Finset.image_erase af_fl_inj, af_ax, af_theta, af_ystar]
  congr 1; ring

private theorem ag_axSide_fl {S : Finset P} (hk : kap (ax S) S ≠ 0) (u : P) :
    axSide (S.image flipEast) (flipEast u 0) = -axSide S (u 0) := by
  unfold axSide; rw [af_ax, af_fl0, ag_side_fl hk]

private theorem ag_axSide_ne (S : Finset P) (x : ℝ) : axSide S x ≠ 0 := ag_side_ne _ _ _

private theorem ag_pondMove_fl (G : Multiset P) {S : Finset P} (hS : 2 ≤ S.card)
    (hk : kap (ax S) S ≠ 0) :
    pondMove G (S.image flipEast) =
      (pondMove G S).map (fun ut => (flipEast ut.1, flipEast ut.2)) := by
  unfold pondMove
  by_cases h : ∃ T, IsAnchor G S T
  · have h' := (af_exists _ _ (ag_IsAnchor_fl G S)).mpr h
    have e := ag_choose (ag_IsAnchor_fl G S) (fun _ _ a b => ag_IsTopU_unique a.1 b.1) h' h
    have hT := choose_spec h
    have hX : (S.erase (choose h)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hT.1.1]; omega
    have hs := ag_anchorSide_fl (ag_anchor_ax hT hX)
    rw [dite_eq_left h', dite_eq_left h, e, hs]
    by_cases h2 : ∃ r, IsFix G S (anchorSide S (choose h)) r
    · have h2' := (af_exists _ _ (ag_IsFix_fl G S (anchorSide S (choose h)))).mpr h2
      have e2 := ag_choose (ag_IsFix_fl G S (anchorSide S (choose h)))
        (fun _ _ => ag_IsFix_unique (neg_ne_zero.mpr (ag_anchorSide_ne S _))) h2' h2
      rw [dite_eq_left h2', dite_eq_left h2, e2]
      simp only [omap, ag_hT_fl, af_fl0, ag_fl_pt]
    · rw [dite_eq_right (fun hh => h2 ((af_exists _ _ (ag_IsFix_fl G S _)).mp hh)), dite_eq_right h2]; rfl
  rw [dite_eq_right (fun hh => h ((af_exists _ _ (ag_IsAnchor_fl G S)).mp hh)), dite_eq_right h]
  clear h
  by_cases h : ∃ u, IsQ S u
  · have h' := (af_exists _ _ (af_IsQ S)).mpr h
    have e := ag_choose (af_IsQ S) (fun _ _ => IsQ_unique) h' h
    rw [dite_eq_left h', dite_eq_left h, e, ag_axSide_fl hk, ag_qPt_fl]; rfl
  rw [dite_eq_right (fun hh => h ((af_exists _ _ (af_IsQ S)).mp hh)), dite_eq_right h]
  clear h
  by_cases h : ∃ u, IsUp S u
  · have h' := (af_exists _ _ (ag_IsUp_fl S)).mpr h
    have e := ag_choose (ag_IsUp_fl S) (fun _ _ => ag_IsUp_unique) h' h
    rw [dite_eq_left h', dite_eq_left h, e, ag_axSide_fl hk, ← Finset.image_erase af_fl_inj,
      ag_upPt_fl G _ (ag_axSide_ne _ _)]; rfl
  rw [dite_eq_right (fun hh => h ((af_exists _ _ (ag_IsUp_fl S)).mp hh)), dite_eq_right h]
  clear h
  by_cases h : ∃ u, IsBrk S u
  · have h' := (af_exists _ _ (ag_IsBrk_fl S)).mpr h
    have e := ag_choose (ag_IsBrk_fl S) (fun _ _ => IsBrk_unique) h' h
    rw [dite_eq_left h', dite_eq_left h, e, ag_axSide_fl hk, ← Finset.image_erase af_fl_inj,
      ag_upPt_fl G _ (ag_axSide_ne _ _), ag_qPt_fl, af_ax]
    by_cases hb : Bsym (ax S) (S.erase (choose h))
    · rw [ite_eq_left ((af_Bsym _ _).mpr hb), ite_eq_left hb]; rfl
    · rw [ite_eq_right (fun hh => hb ((af_Bsym _ _).mp hh)), ite_eq_right hb]; rfl
  have hno := ag_noAxis h
  rw [dite_eq_right (fun hh => h ((af_exists _ _ (ag_IsBrk_fl S)).mp hh)), dite_eq_right h]
  clear h
  have hno' : ∀ v ∈ S.image flipEast, v 0 ≠ ax (S.image flipEast) := by
    rw [forall_img, af_ax]
    intro v hv; rw [af_fl0]; exact fun e => hno v hv (neg_inj.mp e)
  by_cases h : ∃ u, IsSide S u
  · have h' := (af_exists _ _ (ag_IsSide_fl hno)).mpr h
    have e := ag_choose (ag_IsSide_fl hno) (fun _ _ => ag_IsSide_unique hno') h' h
    rw [dite_eq_left h', dite_eq_left h, e, af_ax, ag_kap_fl, ← Finset.image_erase af_fl_inj,
      ag_upPt_fl G _ hk]; rfl
  · rw [dite_eq_right (fun hh => h ((af_exists _ _ (ag_IsSide_fl hno)).mp hh)), dite_eq_right h]; rfl

/-- The rule commutes with the exchange of East and West on every set of at least two robots that is
not mirror-symmetric. -/
theorem destNF_flip (G : Multiset P) {S : Finset P} (hS : 2 ≤ S.card) (hk : kap (ax S) S ≠ 0)
    (p : P) : destNF G (S.image flipEast) (flipEast p) = flipEast (destNF G S p) := by
  unfold destNF
  by_cases hM : Matched G S
  · rw [ite_eq_left ((ag_Matched_fl G S).mpr hM), ite_eq_left hM]
    by_cases h : (∃ T, IsTopU S T) ∧ ∃ B, IsBotU S B
    · have h' : (∃ T, IsTopU (S.image flipEast) T) ∧ ∃ B, IsBotU (S.image flipEast) B :=
        ⟨(af_exists _ _ (ag_IsTopU_fl S)).mpr h.1, (af_exists _ _ (ag_IsBotU_fl S)).mpr h.2⟩
      have e1 := ag_choose (ag_IsTopU_fl S) (fun _ _ => ag_IsTopU_unique) h'.1 h.1
      have e2 := ag_choose (ag_IsBotU_fl S) (fun _ _ => ag_IsBotU_unique) h'.2 h.2
      rw [dite_eq_left h', dite_eq_left h, e1, e2]
      exact ag_matchDest_fl G _ _ p
        (ag_kap_ne (Finset.card_pos.mp (by omega)) hk _)
    · rw [dite_eq_right (fun hh => h ⟨(af_exists _ _ (ag_IsTopU_fl S)).mp hh.1,
        (af_exists _ _ (ag_IsBotU_fl S)).mp hh.2⟩), dite_eq_right h]
  · rw [ite_eq_right (fun hh => hM ((ag_Matched_fl G S).mp hh)), ite_eq_right hM, ag_pondMove_fl G hS hk]
    cases pondMove G S with
    | none => rfl
    | some ut =>
      simp only [omap, af_fl_inj.eq_iff]
      split_ifs <;> rfl

private theorem ag_card {n : ℕ} {c : Fin n → P} (hc : Function.Injective c) :
    (Finset.univ.image c).card = n := by
  rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]

/-- **Obligation 3** of the design (`Cert.agree`): on good configurations the target of our own
rule does not depend on the East bit. -/
theorem agreeObl : AgreeObl := by
  intro F n _ _ h3 _ _ c hG i
  change flipEast (destNF (nf F) ((Finset.univ.image c).image flipEast) (flipEast (c i))) =
    destNF (nf F) (Finset.univ.image c) (c i)
  rw [destNF_flip (nf F) (by rw [ag_card hG.1]; omega) hG.2, flipEast_flipEast]

/-! ## Ranks and heights of the pattern in normal form -/

private theorem ag_count (l : List ℝ) (h : l.Pairwise (· < ·)) (i : ℕ) (hi : i < l.length) :
    (l.filter (fun x => decide (x < l[i]))).length = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [List.filter_eq_nil_iff.mpr ?_]
      · rfl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · simpa using (h.1 x hx).le
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have := h.1 _ (List.getElem_mem hi')
      simp only [List.getElem_cons_succ]
      rw [List.filter_cons_of_pos (by simpa using this), List.length_cons, ih h.2 i hi']

private theorem ag_rank {G : Multiset P} (hnd : G.Nodup)
    (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) {i : ℕ} (hi : i < G.card) :
    ∃ q ∈ G, q 1 = fy G i ∧ (G.filter (fun v => v 1 < q 1)).card = i := by
  obtain ⟨l, hl⟩ : ∃ l, l = (G.map (fun q => q 1)).sort (· ≤ ·) := ⟨_, rfl⟩
  have hcoe : (l : Multiset ℝ) = G.map (fun q => q 1) := by rw [hl, Multiset.sort_eq]
  have hlen : l.length = G.card := by rw [hl, Multiset.length_sort, Multiset.card_map]
  have hle : l.Pairwise (· ≤ ·) := by rw [hl]; exact Multiset.pairwise_sort _ _
  have hnd' : l.Nodup := by
    rw [← Multiset.coe_nodup, hcoe]
    exact hnd.map_on (fun x hx y hy h => hd x hx y hy h)
  have hlt : l.Pairwise (· < ·) := (List.Pairwise.and hle hnd').imp
    (fun h => lt_of_le_of_ne h.1 h.2)
  have hi' : i < l.length := by omega
  have hmem : l[i] ∈ G.map (fun q => q 1) := by
    rw [← hcoe]; exact Multiset.mem_coe.mpr (List.getElem_mem hi')
  obtain ⟨q, hq, hqe⟩ := Multiset.mem_map.mp hmem
  refine ⟨q, hq, ?_, ?_⟩
  · show q 1 = ((G.map (fun q => q 1)).sort (· ≤ ·)).getD i 0
    rw [← hl, List.getD_eq_getElem _ _ hi']; exact hqe
  · have h1 : (G.filter (fun v => v 1 < q 1)).card =
        ((G.map (fun q => q 1)).filter (fun x => x < q 1)).card := by
      rw [Multiset.filter_map, Multiset.card_map]; rfl
    have hqe' : q 1 = l[i] := hqe
    rw [h1, ← hcoe, hqe', Multiset.filter_coe, Multiset.coe_card]
    convert ag_count l hlt i hi'

private theorem ag_card_mono (G : Multiset P) {a b : ℝ} (h : a ≤ b) :
    (G.filter (fun v => v 1 < a)).card ≤ (G.filter (fun v => v 1 < b)).card :=
  Multiset.card_le_card (Multiset.monotone_filter_right G (fun _ hv => lt_of_lt_of_le hv h))

private theorem ag_card_lt {G : Multiset P} {q : P} (hq : q ∈ G) {b : ℝ} (h : q 1 < b) :
    (G.filter (fun v => v 1 < q 1)).card < (G.filter (fun v => v 1 < b)).card := by
  apply Multiset.card_lt_card
  refine lt_of_le_of_ne (Multiset.monotone_filter_right G (fun _ hv => lt_trans hv h)) (fun e => ?_)
  have : q ∈ G.filter (fun v => v 1 < q 1) := by
    rw [e]; exact Multiset.mem_filter.mpr ⟨hq, h⟩
  exact lt_irrefl _ (Multiset.mem_filter.mp this).2

private theorem ag_abF {G : Multiset P} (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) {i : ℕ} {q : P}
    (hq : q ∈ G) (hi : (G.filter (fun v => v 1 < q 1)).card = i) : abF G i = q 0 := by
  have h : ∃ q, q ∈ G ∧ (G.filter (fun v => v 1 < q 1)).card = i := ⟨q, hq, hi⟩
  unfold abF
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := choose_spec h
  have : choose h = q := by
    apply hd _ h1 _ hq
    rcases lt_trichotomy (choose h 1) (q 1) with g | g | g
    · have := ag_card_lt h1 g; omega
    · exact g
    · have := ag_card_lt hq g; omega
  rw [this]

private theorem ag_fy_strict {G : Multiset P} (hnd : G.Nodup)
    (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) {i j : ℕ} (hij : i < j) (hj : j < G.card) :
    fy G i < fy G j := by
  obtain ⟨p, -, hp1, hpi⟩ := ag_rank hnd hd (hij.trans hj)
  obtain ⟨q, -, hq1, hqj⟩ := ag_rank hnd hd hj
  rw [← hp1, ← hq1]
  by_contra h
  have := ag_card_mono G (not_lt.mp h)
  omega

private theorem ag_ratY_lt {G : Multiset P} (hnd : G.Nodup)
    (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) {i j : ℕ} (hij : i < j) (hj : j < G.card) :
    ratY G i < ratY G j := by
  have hD : 0 < fy G (G.card - 1) - fy G 0 :=
    sub_pos.mpr (ag_fy_strict hnd hd (by omega) (by omega))
  unfold ratY
  exact div_lt_div_of_pos_right (sub_lt_sub_right (ag_fy_strict hnd hd hij hj) _) hD

private theorem ag_ratY_mem {G : Multiset P} (hnd : G.Nodup)
    (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) (h3 : 3 ≤ G.card) :
    0 < ratY G (G.card - 2) ∧ ratY G (G.card - 2) < 1 := by
  have h0 : ratY G 0 = 0 := by unfold ratY; rw [sub_self, zero_div]
  have h1 : ratY G (G.card - 1) = 1 := by
    unfold ratY
    exact div_self (sub_pos.mpr (ag_fy_strict hnd hd (by omega) (by omega))).ne'
  exact ⟨h0 ▸ ag_ratY_lt hnd hd (by omega) (by omega),
    h1 ▸ ag_ratY_lt hnd hd (by omega) (by omega)⟩

/-! ## Outside class 0 some robot moves -/

/-- A robot standing on its own target `upPt` is an anchor. -/
private theorem ag_anchor_of_upPt {G : Multiset P} (hnd : G.Nodup)
    (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) (h3 : 3 ≤ G.card) {S : Finset P}
    (hS : S.card = G.card) {u : P} (hu : u ∈ S) {σ : ℝ} (h : upPt G (S.erase u) σ = u) :
    IsAnchor G S u := by
  obtain ⟨hr0, hr1⟩ := ag_ratY_mem hnd hd h3
  have hXc : 1 < (S.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hXc
  have p1 : yB (S.erase u) ≤ p 1 := lo_le hp 1
  have p2 : p 1 ≤ yT (S.erase u) := le_hi hp 1
  have q1 : yB (S.erase u) ≤ q 1 := lo_le hq 1
  have q2 : q 1 ≤ yT (S.erase u) := le_hi hq 1
  have e1 : yUp G (S.erase u) = u 1 := by
    have := congrArg (fun z : P => z 1) h
    simpa only [upPt, ag_pt1] using this
  have e0 : (if 0 < σ then xR (S.erase u) + (yUp G (S.erase u) - yB (S.erase u))
      else xL (S.erase u) - (yUp G (S.erase u) - yB (S.erase u))) = u 0 := by
    have := congrArg (fun z : P => z 0) h
    simpa only [upPt, ag_pt0] using this
  have key : yT (S.erase u) < yUp G (S.erase u) ∧ yT (S.erase u) - yB (S.erase u) ≤
      ratY G (G.card - 2) * (yUp G (S.erase u) - yB (S.erase u)) := by
    unfold yUp
    by_cases hy : yB (S.erase u) < yT (S.erase u)
    · rw [ite_eq_left hy]
      have h1 : yT (S.erase u) - yB (S.erase u) <
          (yT (S.erase u) - yB (S.erase u)) / ratY G (G.card - 2) := by
        rw [lt_div_iff₀ hr0]; nlinarith
      refine ⟨by linarith, le_of_eq ?_⟩
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hr0.ne']
    · rw [ite_eq_right hy]
      have hw : 0 < wd (S.erase u) := by
        have p3 : xL (S.erase u) ≤ p 0 := lo_le hp 0
        have p4 : p 0 ≤ xR (S.erase u) := le_hi hp 0
        have q3 : xL (S.erase u) ≤ q 0 := lo_le hq 0
        have q4 : q 0 ≤ xR (S.erase u) := le_hi hq 0
        have hne : p 0 ≠ q 0 := fun e => hpq (P_ext e (by linarith))
        unfold wd
        rcases lt_or_gt_of_ne hne with g | g <;> linarith
      refine ⟨by linarith, ?_⟩
      have := mul_nonneg hr0.le (by linarith :
        0 ≤ yT (S.erase u) + wd (S.erase u) - yB (S.erase u))
      linarith
  rw [e1] at key e0
  refine ⟨⟨hu, fun v hv hne =>
    lt_of_le_of_lt (le_hi (Finset.mem_erase.mpr ⟨hne, hv⟩) 1) key.1⟩, key.2, ?_⟩
  split_ifs at e0
  · exact Or.inl e0.le
  · exact Or.inr e0.ge

private theorem ag_lexRk_lt {S : Finset P} {σ : ℝ} {p q : P} (hp : p ∈ S)
    (h : p 1 < q 1 ∨ (p 1 = q 1 ∧ σ * p 0 < σ * q 0)) : lexRk S σ p < lexRk S σ q := by
  unfold lexRk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩, fun hh => by
      rcases (Finset.mem_filter.mp hh).2 with g | ⟨-, g⟩ <;> exact lt_irrefl _ g⟩
  · intro v hv
    obtain ⟨hvS, hv'⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hvS, ?_⟩
    rcases hv' with g | ⟨g, g'⟩ <;> rcases h with k | ⟨k, k'⟩
    · exact Or.inl (g.trans k)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨g.trans k, g'.trans k'⟩

private theorem ag_lexRk_inj {S : Finset P} {σ : ℝ} (hσ : σ ≠ 0) {p q : P} (hp : p ∈ S) (hq : q ∈ S)
    (h : lexRk S σ p = lexRk S σ q) : p = q := by
  by_contra hne
  rcases lt_trichotomy (p 1) (q 1) with g | g | g
  · have := ag_lexRk_lt (σ := σ) hp (Or.inl g); omega
  · have h0 : σ * p 0 ≠ σ * q 0 := fun e => hne (P_ext (mul_left_cancel₀ hσ e) g)
    rcases lt_or_gt_of_ne h0 with k | k
    · have := ag_lexRk_lt hp (Or.inr ⟨g, k⟩); omega
    · have := ag_lexRk_lt hq (Or.inr ⟨g.symm, k⟩); omega
  · have := ag_lexRk_lt (σ := σ) hq (Or.inl g); omega

private theorem ag_lexRk_card {S : Finset P} {σ : ℝ} {p : P} (hp : p ∈ S) :
    lexRk S σ p < S.card := by
  unfold lexRk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨p, hp, by simp⟩

/-- Heights that are not matched leave a robot off its target height. -/
private theorem ag_fix_exists {G : Multiset P} (hnd : G.Nodup)
    (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) {S : Finset P} (hS : S.card = G.card)
    (hy : yB S < yT S) {σ : ℝ} (hσ : σ ≠ 0) (hM : ¬ Matched G S) : ∃ r, IsFix G S σ r := by
  by_contra hno
  have hall : ∀ v ∈ S, v 1 = hT G S σ v := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hwS, hwne⟩ := hcon
    by_cases hlow : ∃ v ∈ S, v 1 < hT G S σ v
    · obtain ⟨v0, hv0, hv0'⟩ := hlow
      obtain ⟨r, hr, hmax⟩ := ag_lexMax (S.filter (fun v => v 1 < hT G S σ v))
        ⟨v0, Finset.mem_filter.mpr ⟨hv0, hv0'⟩⟩ (fun v => v 1) (fun v => σ * v 0)
      obtain ⟨hrS, hrl⟩ := Finset.mem_filter.mp hr
      exact hno ⟨r, hrS, Or.inl ⟨hrl, fun v hv hvl => hmax v (Finset.mem_filter.mpr ⟨hv, hvl⟩)⟩⟩
    · push Not at hlow
      obtain ⟨r, hr, hmin⟩ := ag_lexMax (S.filter (fun v => hT G S σ v < v 1))
        ⟨w, Finset.mem_filter.mpr ⟨hwS, lt_of_le_of_ne (hlow w hwS) (Ne.symm hwne)⟩⟩
        (fun v => -(v 1)) (fun v => -(σ * v 0))
      obtain ⟨hrS, hrl⟩ := Finset.mem_filter.mp hr
      refine hno ⟨r, hrS, Or.inr ⟨hlow, hrl, fun v hv hvl => ?_⟩⟩
      rcases hmin v (Finset.mem_filter.mpr ⟨hv, hvl⟩) with g | ⟨g, g'⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by linarith⟩
  have hdist : ∀ p ∈ S, ∀ q ∈ S, p 1 = q 1 → p = q := by
    intro p hp q hq e
    apply ag_lexRk_inj hσ hp hq
    rw [hall p hp, hall q hq] at e
    unfold hT tH at e
    have e' : ratY G (lexRk S σ p) = ratY G (lexRk S σ q) :=
      mul_right_cancel₀ (sub_pos.mpr hy).ne' (add_left_cancel e)
    have hp' := ag_lexRk_card (σ := σ) hp
    have hq' := ag_lexRk_card (σ := σ) hq
    rw [hS] at hp' hq'
    rcases lt_trichotomy (lexRk S σ p) (lexRk S σ q) with g | g | g
    · exact absurd e' (ag_ratY_lt hnd hd g hq').ne
    · exact g
    · exact absurd e' (ag_ratY_lt hnd hd g hp').ne'
  refine hM ⟨hdist, fun p hp => ?_⟩
  have hrk : lexRk S σ p = rk S p := by
    unfold lexRk rk
    congr 1
    refine Finset.filter_congr (fun q hq => ⟨fun h => ?_, Or.inl⟩)
    rcases h with h | ⟨h, h'⟩
    · exact h
    · rw [hdist q hq p hp h] at h'; exact absurd h' (lt_irrefl _)
  rw [← hrk]; exact hall p hp

private theorem ag_theta_pos {a : ℝ} {X : Finset P} (h : Bsym a X) : 0 < theta a X := by
  obtain ⟨v, hv⟩ : (top X).Nonempty := Finset.card_pos.mp (by have := h.1; omega)
  have hne : (X.filter (fun p => p 0 ≠ a)).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨(ag_top_mem hv).1, (h.2 v hv).1⟩⟩
  unfold theta
  rw [dite_eq_left hne]
  obtain ⟨q, hq, e⟩ := (X.filter (fun p => p 0 ≠ a)).exists_mem_eq_inf' hne (fun p => |p 0 - a|)
  rw [e]
  exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2))

private theorem ag_moves {G : Multiset P} (hnd : G.Nodup)
    (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) (h3 : 3 ≤ G.card) {S : Finset P}
    (hS : S.card = G.card) (hk : kap (ax S) S ≠ 0) (hM : ¬ Matched G S) :
    ∃ ut, pondMove G S = some ut ∧ ut.1 ∈ S ∧ ut.2 ≠ ut.1 := by
  have hSn : S.Nonempty := Finset.card_pos.mp (by omega)
  unfold pondMove
  by_cases hA : ∃ T, IsAnchor G S T
  · rw [dite_eq_left hA]
    have hT := choose_spec hA
    have hy : yB S < yT S := by
      obtain ⟨p, hp⟩ : (S.erase (choose hA)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hT.1.1]; omega
      have a1 : yB S ≤ p 1 := lo_le (Finset.mem_of_mem_erase hp) 1
      have a2 : choose hA 1 ≤ yT S := le_hi hT.1.1 1
      linarith [hT.1.2 p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)]
    have hF := ag_fix_exists hnd hd hS hy (ag_anchorSide_ne S (choose hA)) hM
    rw [dite_eq_left hF]
    have hr := choose_spec hF
    refine ⟨_, rfl, hr.1, fun e => ?_⟩
    have e1 := congrArg (fun z : P => z 1) e
    simp only [ag_pt1] at e1
    rcases hr.2 with ⟨g, -⟩ | ⟨-, g, -⟩ <;> linarith
  have hup : ∀ u ∈ S, ∀ σ, upPt G (S.erase u) σ ≠ u :=
    fun u hu σ e => hA ⟨u, ag_anchor_of_upPt hnd hd h3 hS hu e⟩
  rw [dite_eq_right hA]
  by_cases hQ : ∃ u, IsQ S u
  · rw [dite_eq_left hQ]
    have hu := choose_spec hQ
    refine ⟨_, rfl, hu.1, fun e => ?_⟩
    have e0 := congrArg (fun z : P => z 0) e
    simp only [qPt, ag_pt0] at e0
    have ht := hu.2.2.1
    have hpos := ag_theta_pos hu.2.2.2
    rw [← e0, add_sub_cancel_left, abs_mul, abs_of_pos hpos] at ht
    have : |axSide S (choose hQ 0)| = 1 := by
      unfold axSide
      rcases ag_side_val (ax S) (choose hQ 0) S with g | g <;> rw [g] <;> norm_num
    rw [this] at ht
    linarith
  rw [dite_eq_right hQ]
  by_cases hU : ∃ u, IsUp S u
  · rw [dite_eq_left hU]
    have hu := (ag_top_mem (choose_spec hU).1).1
    exact ⟨_, rfl, hu, hup _ hu _⟩
  rw [dite_eq_right hU]
  by_cases hB : ∃ m, IsBrk S m
  · rw [dite_eq_left hB]
    have hm := choose_spec hB
    refine ⟨_, rfl, hm.1, ?_⟩
    show (if Bsym (ax S) (S.erase (choose hB)) then _ else _) ≠ choose hB
    by_cases hb : Bsym (ax S) (S.erase (choose hB))
    · rw [ite_eq_left hb]
      intro e
      have e0 := congrArg (fun z : P => z 0) e
      simp only [qPt, ag_pt0] at e0
      rw [hm.2.1] at e0
      have := mul_ne_zero (ag_side_ne (ax S) (ax S) S) (ag_theta_pos hb).ne'
      apply this
      unfold axSide at e0
      linarith
    · rw [ite_eq_right hb]; exact hup _ hm.1 _
  have hno := ag_noAxis hB
  rw [dite_eq_right hB]
  have hSd : ∃ u, IsSide S u := by
    obtain ⟨w, hw, hw1⟩ := exists_hi hSn 1
    have hwt : w ∈ top S := Finset.mem_filter.mpr ⟨hw, hw1⟩
    have hwm : mir (ax S) w ∈ S := by
      by_contra hc
      obtain ⟨u, hu, hmax⟩ := ((top S).filter (fun v => mir (ax S) v ∉ S)).exists_max_image
        (fun v => |v 0 - ax S|) ⟨w, Finset.mem_filter.mpr ⟨hwt, hc⟩⟩
      obtain ⟨hut, hum⟩ := Finset.mem_filter.mp hu
      exact hU ⟨u, hut, hum, fun v hv hvm => hmax v (Finset.mem_filter.mpr ⟨hv, hvm⟩)⟩
    have hex : ∃ v ∈ top S, (ax S < v 0 ↔ 0 < kap (ax S) S) := by
      by_cases g : (ax S < w 0 ↔ 0 < kap (ax S) S)
      · exact ⟨w, hwt, g⟩
      · refine ⟨mir (ax S) w, Finset.mem_filter.mpr
          ⟨hwm, by simp only [mir, pt_apply1]; exact hw1⟩, ?_⟩
        simp only [mir, pt_apply0]
        have hx := hno w hw
        have : ax S < 2 * ax S - w 0 ↔ ¬ ax S < w 0 := by
          constructor
          · intro a b; linarith
          · intro a
            have := lt_of_le_of_ne (not_lt.mp a) hx
            linarith
        rw [this]; tauto
    obtain ⟨v, hv, hvs⟩ := hex
    obtain ⟨u, hu, hmax⟩ := ((top S).filter
      (fun v => (ax S < v 0 ↔ 0 < kap (ax S) S))).exists_max_image
      (fun v => |v 0 - ax S|) ⟨v, Finset.mem_filter.mpr ⟨hv, hvs⟩⟩
    obtain ⟨hut, hus⟩ := Finset.mem_filter.mp hu
    exact ⟨u, hk, hut, hus, fun v hv h => hmax v (Finset.mem_filter.mpr ⟨hv, h⟩)⟩
  rw [dite_eq_left hSd]
  have hu := (ag_top_mem (choose_spec hSd).2.1).1
  exact ⟨_, rfl, hu, hup _ hu _⟩

/-! ## A fixed configuration of class 0 is the pattern -/

/-- The map `(x, y) ↦ (b + s k (x - x₀), d + k (y - y₀))` with `s = ± 1` is a similarity. -/
private theorem ag_frame_sim {s k : ℝ} (hs : s * s = 1) (hk : 0 < k) (b d x₀ y₀ : ℝ) :
    Specs.IsSimilarity (fun x : P => pt (b + s * ((x 0 - x₀) * k)) (d + (x 1 - y₀) * k)) := by
  refine ⟨k, hk, fun x y => ?_⟩
  refine (sq_eq_sq₀ dist_nonneg (mul_nonneg hk.le dist_nonneg)).mp ?_
  rw [mul_pow, dist_sq_coordinates, dist_sq_coordinates]
  simp only [ag_pt0, ag_pt1]
  linear_combination ((x 0 - y 0) * k) ^ 2 * hs

private theorem ag_matched_final {G : Multiset P} (hnd : G.Nodup)
    (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) (h3 : 3 ≤ G.card) {n : ℕ} (hn : G.card = n)
    {c : Fin n → P} (hc : Function.Injective c) (hM : Matched G (Finset.univ.image c))
    (hfix : ∀ p ∈ Finset.univ.image c, destNF G (Finset.univ.image c) p = p) :
    ∃ μ, Specs.IsSimilarity μ ∧ Finset.univ.val.map c = G.map μ := by
  have hmemS : ∀ i, c i ∈ Finset.univ.image c :=
    fun i => Finset.mem_image_of_mem c (Finset.mem_univ i)
  have hrk : ∀ p ∈ Finset.univ.image c, rk (Finset.univ.image c) p < G.card := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    rw [hn]; exact rk_lt_n hc i
  have hSc := ag_card hc
  generalize hSdef : Finset.univ.image c = S at *
  have hSn : S.Nonempty := Finset.card_pos.mp (by omega)
  have hTB : (∃ T, IsTopU S T) ∧ ∃ B, IsBotU S B := by
    obtain ⟨T, hT, hT1⟩ := exists_hi hSn 1
    obtain ⟨B, hB, hB1⟩ := exists_lo hSn 1
    exact ⟨⟨T, hT, fun v hv hne => lt_of_le_of_ne (hT1 ▸ le_hi hv 1)
        (fun e => hne (hM.1 v hv T hT e))⟩,
      ⟨B, hB, fun v hv hne => lt_of_le_of_ne (hB1 ▸ lo_le hv 1)
        (fun e => hne (hM.1 v hv B hB e.symm))⟩⟩
  have hfix' : ∀ p ∈ S, matchDest G S (choose hTB.1) (choose hTB.2) p = p := by
    intro p hp
    have := hfix p hp
    unfold destNF at this
    rwa [ite_eq_left hM, dite_eq_left hTB] at this
  have hT := choose_spec hTB.1
  have hB := choose_spec hTB.2
  generalize choose hTB.1 = T at *
  generalize choose hTB.2 = B at *
  have hT1 : T 1 = yT S := by
    obtain ⟨v, hv, hv1⟩ := exists_hi hSn 1
    refine le_antisymm (le_hi hT.1 1) ?_
    show hi 1 S ≤ T 1
    rw [← hv1]
    by_cases e : v = T
    · rw [e]
    · exact (hT.2 v hv e).le
  have hB1 : B 1 = yB S := by
    obtain ⟨v, hv, hv1⟩ := exists_lo hSn 1
    refine le_antisymm ?_ (lo_le hB.1 1)
    show B 1 ≤ lo 1 S
    rw [← hv1]
    by_cases e : v = B
    · rw [e]
    · exact (hB.2 v hv e).le
  have hH : 0 < yT S - yB S := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hy : p 1 ≠ q 1 := fun e => hpq (hM.1 p hp q hq e)
    have a1 : yB S ≤ p 1 := lo_le hp 1
    have a2 : p 1 ≤ yT S := le_hi hp 1
    have a3 : yB S ≤ q 1 := lo_le hq 1
    have a4 : q 1 ≤ yT S := le_hi hq 1
    rcases lt_or_gt_of_ne hy with g | g <;> linarith
  have hTx : T 0 = xPlace G S T B (G.card - 1) := by
    by_contra hne
    have h := hfix' T hT.1
    unfold matchDest at h
    rw [ite_eq_left hne, ite_eq_left rfl] at h
    apply hne
    have := congrArg (fun z : P => z 0) h
    simp only [ag_pt0] at this
    exact this.symm
  have hx : ∀ p ∈ S, p 0 = xPlace G S T B (rk S p) := by
    intro p hp
    have h := hfix' p hp
    unfold matchDest at h
    rw [ite_eq_right (not_not.mpr hTx)] at h
    have := congrArg (fun z : P => z 0) h
    simp only [ag_pt0] at this
    exact this.symm
  have hD : 0 < fy G (G.card - 1) - fy G 0 :=
    sub_pos.mpr (ag_fy_strict hnd hd (by omega) (by omega))
  have hs : side (B 0) S (T 0) * side (B 0) S (T 0) = 1 := by
    rcases ag_side_val (B 0) (T 0) S with g | g <;> rw [g] <;> norm_num
  refine ⟨_, ag_frame_sim hs (div_pos hH hD) (B 0) (yB S) (abF G 0) (fy G 0), ?_⟩
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset (Multiset.Nodup.map hc Finset.univ.nodup)]
    intro x hx'
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx'
    rw [Multiset.mem_map]
    obtain ⟨q, hq, hq1, hqr⟩ := ag_rank hnd hd (hrk _ (hmemS i))
    refine ⟨q, hq, P_ext ?_ ?_⟩
    · rw [ag_pt0, hx _ (hmemS i), ← ag_abF hd hq hqr]
      unfold xPlace ratX
      rw [hT1, hB1]; ring
    · rw [ag_pt1, hM.2 _ (hmemS i), hq1]
      unfold tH ratY
      ring
  · simp [hn]

/-- **Obligation 4** of the design (`Cert.final`): a good configuration in which our own rule moves
nobody is similar to the pattern. -/
theorem finalObl : FinalObl := by
  intro F n hnd hNF h3 _ hn c hG hfix
  obtain ⟨⟨ρ, ⟨r, hr, hρ⟩, hGF⟩, hd, -⟩ := hNF
  have hinj : Function.Injective ρ := by
    intro x y e
    have h := hρ x y
    rw [e, dist_self] at h
    exact dist_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hr.ne')
  have hGnd : (nf F).Nodup := by rw [hGF]; exact hnd.map hinj
  have hGn : (nf F).card = n := by rw [hGF, Multiset.card_map, hn]
  have hSc := ag_card hG.1
  have hfix' : ∀ p ∈ Finset.univ.image c, destNF (nf F) (Finset.univ.image c) p = p := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact hfix i
  have hM : Matched (nf F) (Finset.univ.image c) := by
    by_contra hM
    obtain ⟨ut, hm, hmem, hne⟩ :=
      ag_moves hGnd hd (by omega) (hSc.trans hGn.symm) hG.2 hM
    have h := hfix' _ hmem
    unfold destNF at h
    rw [ite_eq_right hM, hm] at h
    simp only [ite_true] at h
    exact hne h
  obtain ⟨μ, ⟨k, hk, hμ⟩, hcμ⟩ := ag_matched_final hGnd hd (by omega) hGn hG.1 hM hfix'
  refine ⟨μ ∘ ρ, ⟨k * r, mul_pos hk hr, fun x y => ?_⟩, ?_⟩
  · show dist (μ (ρ x)) (μ (ρ y)) = _
    rw [hμ, hρ, mul_assoc]
  · show Finset.univ.val.map c = F.map (μ ∘ ρ)
    rw [hcμ, ← Multiset.map_map, ← hGF]

end PondDesign

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
