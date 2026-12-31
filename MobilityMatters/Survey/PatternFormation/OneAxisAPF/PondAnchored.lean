module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondEquivariant
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodAgreeFinal
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
# Class 1 of the serialised one-axis rule: the vertical moves keep their batch and progress

Hub task 6948, obligation 6 of the design in `PondDesign.lean` (hub task 6924).  The rule
`pondDest` is **our own (repaired) program in the spirit of Algorithm Pond**
([Flocchini2008Arbitrary] §5.2, pp. 425-434), *not* the printed one.

In class 1 the robot `T` is the only top robot and stands far beside all the others (`IsAnchor`).
One robot at a time moves vertically to the height that the pattern gives to its rank
(`LastFix`, [Flocchini2008Arbitrary] §5.3, App. B, here with lexicographic ranks: by height, ties
ordered towards the side of `T`).  The proof follows `Pod.lf_move`.

1. `Anc G S T σ` is `IsAnchor G S T` read robot by robot, with the side `σ = ±1` of `T` as a
   parameter (`anc_of_isAnchor`, `Anc.isAnchor`, `Anc.anchorSide_eq`).  It is carried by `flipEast`
   to the side `-σ`, so both East bits have the same target (`anc_ptgt`).
2. `anc_move`: on its way the mover passes no other robot in the lexicographic order, so ranks,
   bottom, top, target heights, the anchor and (before the end) the mover are kept.
3. An intermediate configuration is not `Matched`: with distinct heights both ranks agree, so all
   robots would be on their target heights (`Matched.eq_hT`).
4. At the end one robot fewer is off its height; the configuration is not mirror-symmetric because
   its only top robot is off the middle axis (`Anc.kap_ne_zero`).

| Source | Lean name | Status |
| --- | --- | --- |
| own: ordinates of a normal form are strictly increasing | `fy_lt_of_isNF` | PROVED (helper; hypotheses `F.Nodup`, `IsNF F G`) |
| own, after [Flocchini2008Arbitrary] §5.3, App. B, `LastFix`: the vertical move | `anc_move` | PROVED (helper; hypotheses: `2 ≤ n`, `G.card = n`, strictly increasing ordinates of `G`, distinct positions, `σ = ±1`, anchor `c t`, mover `c k`) |
| own: the target of class 1 for both East bits | `anc_ptgt` | PROVED (helper; hypotheses: distinct positions, not `Matched`, `σ = ±1`, an anchor, at least two robots, a mover) |
| own: obligation 6 of hub task 6924 (`Cert.keep` and `Cert.next` in class 1) | `phaseObl_one` | PROVED (no hypothesis; `PhaseObl 1` itself assumes `F.Nodup`, `IsNF F (nf F)`, `3 ≤ n`, `Odd n`, `F.card = n`, `pondGood c` and class 1) |

`Odd n` and the asymmetry in `pondGood c` are not used.  No survey row is booked by this file.
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace PondDesign

open Pod

/-- The abscissa of `pt x y` (the `pt` of `Goal.lean`, used by `PondDesign`; it unfolds to `Pod.pt`). -/
private theorem anc_pt0 (x y : ℝ) : pt x y 0 = x := Pod.pt_apply0 x y

/-- The ordinate of `pt x y`. -/
private theorem anc_pt1 (x y : ℝ) : pt x y 1 = y := Pod.pt_apply1 x y

/-- `flipEast` negates the abscissa of `pt x y`. -/
private theorem anc_fl_pt (x y : ℝ) : flipEast (pt x y) = pt (-x) y :=
  P_ext (by rw [af_fl0, anc_pt0, anc_pt0]) (by rw [af_fl1, anc_pt1, anc_pt1])

/-! ## Heights of the pattern -/

/-- The ordinates of a normal form are strictly increasing with the rank. -/
theorem fy_lt_of_isNF {F G : Multiset P} (hnd : F.Nodup) (hG : IsNF F G) {i j : ℕ}
    (hij : i < j) (hj : j < G.card) : fy G i < fy G j := by
  obtain ⟨⟨ρ, ⟨r, hr, hρ⟩, hGF⟩, hd, -⟩ := hG
  have hinj : Function.Injective ρ := fun x y h => by
    have h1 := hρ x y
    rw [h, dist_self] at h1
    exact dist_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hr.ne')
  have hGnd : G.Nodup := by rw [hGF]; exact hnd.map hinj
  show ((G.map (fun q => q 1)).sort (· ≤ ·)).getD i 0 < ((G.map (fun q => q 1)).sort (· ≤ ·)).getD j 0
  have hlen : ((G.map (fun q => q 1)).sort (· ≤ ·)).length = G.card := by
    rw [Multiset.length_sort, Multiset.card_map]
  have hs : ((G.map (fun q => q 1)).sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hnd' : ((G.map (fun q => q 1)).sort (· ≤ ·)).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]
    exact hGnd.map_on hd
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have hle := hs.rel_get_of_lt (a := ⟨i, by omega⟩) (b := ⟨j, by omega⟩) (Fin.mk_lt_mk.mpr hij)
  simp only [List.get_eq_getElem] at hle
  refine lt_of_le_of_ne hle (fun h => ?_)
  have := (List.Nodup.getElem_inj_iff hnd').mp h
  omega

/-- The relative height of the bottom point is `0`. -/
theorem ratY_zero (G : Multiset P) : ratY G 0 = 0 := by unfold ratY; rw [sub_self, zero_div]

/-- The relative heights are strictly increasing. -/
theorem ratY_lt {G : Multiset P} (hfy : ∀ i j, i < j → j < G.card → fy G i < fy G j) {i j : ℕ}
    (hij : i < j) (hj : j < G.card) : ratY G i < ratY G j := by
  have hD : 0 < fy G (G.card - 1) - fy G 0 := sub_pos.mpr (hfy _ _ (by omega) (by omega))
  exact (div_lt_div_iff_of_pos_right hD).mpr (sub_lt_sub_right (hfy i j hij hj) _)

/-- The relative height of the top point is `1`. -/
theorem ratY_last {G : Multiset P} (hfy : ∀ i j, i < j → j < G.card → fy G i < fy G j)
    (h2 : 2 ≤ G.card) : ratY G (G.card - 1) = 1 :=
  div_self (sub_pos.mpr (hfy _ _ (by omega) (by omega))).ne'

/-! ## The strict lexicographic order -/

/-- The strict order by height, ties ordered towards the side `σ` (the order counted by `lexRk`). -/
def ancLt (σ : ℝ) (p q : P) : Prop := p 1 < q 1 ∨ (p 1 = q 1 ∧ σ * p 0 < σ * q 0)

/-- `ancLt` is irreflexive. -/
theorem ancLt_irrefl (σ : ℝ) (p : P) : ¬ ancLt σ p p := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

/-- `ancLt` is transitive. -/
theorem ancLt_trans {σ : ℝ} {p q r : P} (h1 : ancLt σ p q) (h2 : ancLt σ q r) : ancLt σ p r := by
  rcases h1 with h1 | ⟨h1, k1⟩ <;> rcases h2 with h2 | ⟨h2, k2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨h1.trans h2, k1.trans k2⟩

/-- Distinct points are comparable. -/
theorem ancLt_total {σ : ℝ} (hσ : σ ≠ 0) {p q : P} (h : p ≠ q) : ancLt σ p q ∨ ancLt σ q p := by
  rcases lt_trichotomy (p 1) (q 1) with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy (σ * p 0) (σ * q 0) with h0 | h0 | h0
    · exact Or.inl (Or.inr ⟨h1, h0⟩)
    · exact absurd (P_ext (mul_left_cancel₀ hσ h0) h1) h
    · exact Or.inr (Or.inr ⟨h1.symm, h0⟩)
  · exact Or.inr (Or.inl h1)

/-- `ancLt` excludes the converse weak order. -/
theorem ancLt_not_lexLe {σ : ℝ} {p q : P} (h : ancLt σ p q) : ¬ lexLe σ q p := by
  rcases h with h | ⟨h, k⟩ <;> rintro (h' | ⟨h', k'⟩) <;> linarith

/-- The lexicographic rank of a robot counts the robots before it. -/
theorem lexRk_c {n : ℕ} {c : Fin n → P} (hc : Function.Injective c) (σ : ℝ) (i : Fin n) :
    lexRk (Finset.univ.image c) σ (c i) =
      (Finset.univ.filter (fun j => ancLt σ (c j) (c i))).card := by
  unfold lexRk; rw [Finset.filter_image, Finset.card_image_of_injective _ hc]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)

/-- The rank is strictly increasing. -/
theorem lexRk_lt {n : ℕ} {c : Fin n → P} (hc : Function.Injective c) {σ : ℝ} {i j : Fin n}
    (h : ancLt σ (c i) (c j)) :
    lexRk (Finset.univ.image c) σ (c i) < lexRk (Finset.univ.image c) σ (c j) := by
  rw [lexRk_c hc, lexRk_c hc]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [h], by simp [ancLt_irrefl]⟩
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact ancLt_trans hl h

/-- The rank is less than the number of robots. -/
theorem lexRk_lt_n {n : ℕ} {c : Fin n → P} (hc : Function.Injective c) (σ : ℝ) (i : Fin n) :
    lexRk (Finset.univ.image c) σ (c i) < n := by
  rw [lexRk_c hc]
  calc _ < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
          ⟨i, Finset.mem_univ _, by simp [ancLt_irrefl]⟩)
    _ = n := Finset.card_fin n

/-! ## The anchor, robot by robot -/

/-- `T` is the anchor of `S` on the side `σ`, read robot by robot. -/
def Anc (G : Multiset P) (S : Finset P) (T : P) (σ : ℝ) : Prop :=
  T ∈ S ∧ ∀ v ∈ S, v ≠ T → v 1 < T 1 ∧ v 1 - yB S ≤ ratY G (G.card - 2) * (T 1 - yB S) ∧
    σ * v 0 + (T 1 - yB S) ≤ σ * T 0

/-- Without its only top robot a set has the same bottom ordinate. -/
theorem yB_erase_top {S : Finset P} {T : P} (hX : (S.erase T).Nonempty)
    (h : ∀ v ∈ S, v ≠ T → v 1 < T 1) : yB (S.erase T) = yB S := by
  obtain ⟨p, hp, hpe⟩ := exists_lo hX 1
  have hpe : p 1 = yB (S.erase T) := hpe
  have hp' := Finset.mem_erase.mp hp
  rw [← hpe]
  refine (yB_eq hp'.2 fun q hq => ?_).symm
  by_cases hqT : q = T
  · rw [hqT]; exact (h p hp'.2 hp'.1).le
  · rw [hpe]; exact lo_le (Finset.mem_erase.mpr ⟨hqT, hq⟩) 1

/-- An anchor is an anchor on one of the two sides. -/
theorem anc_of_isAnchor {G : Multiset P} {S : Finset P} {T : P} (hX : (S.erase T).Nonempty)
    (h : IsAnchor G S T) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Anc G S T σ := by
  obtain ⟨⟨hT, htop⟩, hcap, hside⟩ := h
  rw [yB_erase_top hX htop] at hcap hside
  have hv : ∀ v ∈ S, v ≠ T → v 1 ≤ yT (S.erase T) ∧ v 0 ≤ xR (S.erase T) ∧
      xL (S.erase T) ≤ v 0 := fun v hv hne =>
    have hm := Finset.mem_erase.mpr ⟨hne, hv⟩
    ⟨le_hi hm 1, le_hi hm 0, lo_le hm 0⟩
  rcases hside with hside | hside
  · refine ⟨1, Or.inl rfl, hT, fun v hvS hne => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hv v hvS hne
    exact ⟨htop v hvS hne, by linarith, by linarith⟩
  · refine ⟨-1, Or.inr rfl, hT, fun v hvS hne => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hv v hvS hne
    exact ⟨htop v hvS hne, by linarith, by linarith⟩

/-- The converse of `anc_of_isAnchor`. -/
theorem Anc.isAnchor {G : Multiset P} {S : Finset P} {T : P} {σ : ℝ} (h : Anc G S T σ)
    (hσ : σ = 1 ∨ σ = -1) (hX : (S.erase T).Nonempty) : IsAnchor G S T := by
  obtain ⟨hT, h⟩ := h
  have htop : ∀ v ∈ S, v ≠ T → v 1 < T 1 := fun v hv hne => (h v hv hne).1
  refine ⟨⟨hT, htop⟩, ?_, ?_⟩
  · rw [yB_erase_top hX htop]
    obtain ⟨p, hp, hpe⟩ := exists_hi hX 1
    have hpe : p 1 = yT (S.erase T) := hpe
    have hp' := Finset.mem_erase.mp hp
    rw [← hpe]; exact (h p hp'.2 hp'.1).2.1
  · rw [yB_erase_top hX htop]
    rcases hσ with rfl | rfl
    · left
      obtain ⟨p, hp, hpe⟩ := exists_hi hX 0
      have hpe : p 0 = xR (S.erase T) := hpe
      have hp' := Finset.mem_erase.mp hp
      rw [← hpe]; linarith [(h p hp'.2 hp'.1).2.2]
    · right
      obtain ⟨p, hp, hpe⟩ := exists_lo hX 0
      have hpe : p 0 = xL (S.erase T) := hpe
      have hp' := Finset.mem_erase.mp hp
      rw [← hpe]; linarith [(h p hp'.2 hp'.1).2.2]

/-- The other robots are strictly on the inner side of the anchor. -/
theorem Anc.side_lt {G : Multiset P} {S : Finset P} {T : P} {σ : ℝ} (h : Anc G S T σ) {v : P}
    (hv : v ∈ S) (hne : v ≠ T) : σ * v 0 < σ * T 0 := by
  obtain ⟨h1, -, h3⟩ := h.2 v hv hne
  have : yB S ≤ v 1 := lo_le hv 1
  linarith

/-- The side read by the rule is `σ`. -/
theorem Anc.anchorSide_eq {G : Multiset P} {S : Finset P} {T : P} {σ : ℝ} (h : Anc G S T σ)
    (hσ : σ = 1 ∨ σ = -1) (hX : (S.erase T).Nonempty) : anchorSide S T = σ := by
  obtain ⟨p, hp, hpe⟩ := exists_lo hX 0
  obtain ⟨q, hq, hqe⟩ := exists_hi hX 0
  have hpe : p 0 = xL (S.erase T) := hpe
  have hqe : q 0 = xR (S.erase T) := hqe
  have hp' := Finset.mem_erase.mp hp
  have hq' := Finset.mem_erase.mp hq
  have h1 := h.side_lt hp'.2 hp'.1
  have h2 := h.side_lt hq'.2 hq'.1
  unfold anchorSide ax
  rw [← hpe, ← hqe]
  rcases hσ with rfl | rfl
  · exact ite_eq_left (by linarith)
  · exact ite_eq_right (by linarith)

/-- A point without mirror image gives a canonical side. -/
theorem kap_ne_zero_of_mem {a : ℝ} {X : Finset P} {u : P} (hu : u ∈ X) (hm : mir a u ∉ X) :
    kap a X ≠ 0 := by
  have h : ∃ u, IsKap a X u := by
    obtain ⟨w, hw, hmax⟩ := (X.filter (fun v => mir a v ∉ X)).exists_max_image
      (fun v => toLex (v 1, |v 0 - a|)) ⟨u, Finset.mem_filter.mpr ⟨hu, hm⟩⟩
    obtain ⟨hw, hwm⟩ := Finset.mem_filter.mp hw
    exact ⟨w, hw, hwm, fun v hv hvm =>
      Prod.Lex.toLex_le_toLex.mp (hmax v (Finset.mem_filter.mpr ⟨hv, hvm⟩))⟩
  unfold kap
  rw [dite_eq_left h]
  split_ifs <;> norm_num

/-- An anchored configuration is not mirror-symmetric. -/
theorem Anc.kap_ne_zero {G : Multiset P} {S : Finset P} {T : P} {σ : ℝ} (h : Anc G S T σ)
    (hσ : σ = 1 ∨ σ = -1) (hX : (S.erase T).Nonempty) : kap (ax S) S ≠ 0 := by
  refine kap_ne_zero_of_mem h.1 fun hm => ?_
  have hmT : mir (ax S) T = T := by
    by_contra hne
    have := (h.2 _ hm hne).1
    rw [mir, pt_apply1] at this
    exact lt_irrefl _ this
  have h0 : 2 * ax S - T 0 = T 0 := by
    have : mir (ax S) T 0 = T 0 := by rw [hmT]
    rwa [mir, pt_apply0] at this
  have hS : S.Nonempty := ⟨T, h.1⟩
  obtain ⟨v, hv⟩ := hX
  obtain ⟨hvT, hv⟩ := Finset.mem_erase.mp hv
  have hvl := h.side_lt hv hvT
  have hle : ∀ q ∈ S, σ * q 0 ≤ σ * T 0 := fun q hq => by
    by_cases hqT : q = T
    · rw [hqT]
    · exact (h.side_lt hq hqT).le
  obtain ⟨p, hp, hpe⟩ := exists_lo hS 0
  obtain ⟨q, hq, hqe⟩ := exists_hi hS 0
  have hpe : p 0 = xL S := hpe
  have hqe : q 0 = xR S := hqe
  have h1 : xL S ≤ v 0 := lo_le hv 0
  have h2 : v 0 ≤ xR S := le_hi hv 0
  have h3 := hle p hp
  have h4 := hle q hq
  unfold ax at h0
  rcases hσ with rfl | rfl <;> linarith

/-- If the heights are matched, then every robot is on its target height of class 1: the heights
are distinct, so both ranks agree. -/
theorem Matched.eq_hT {G : Multiset P} {S : Finset P} (h : Matched G S) (σ : ℝ) {p : P}
    (hp : p ∈ S) : p 1 = hT G S σ p := by
  have e : lexRk S σ p = rk S p := by
    unfold lexRk rk
    refine congrArg Finset.card (Finset.filter_congr fun q hq => ⟨?_, Or.inl⟩)
    rintro (h1 | ⟨h1, h0⟩)
    · exact h1
    · rw [h.1 q hq p hp h1] at h0; exact absurd h0 (lt_irrefl _)
  unfold hT; rw [e]; exact h.2 p hp

/-! ## The target heights -/

section Heights

variable {G : Multiset P} {n : ℕ} {c : Fin n → P} {t : Fin n} {σ : ℝ}

/-- The anchor has the top ordinate. -/
theorem Anc.yT_eq_top (hA : Anc G (Finset.univ.image c) (c t) σ) :
    yT (Finset.univ.image c) = c t 1 := by
  refine yT_eq hA.1 fun q hq => ?_
  by_cases hqt : q = c t
  · rw [hqt]
  · exact (hA.2 q hq hqt).1.le

/-- With a second robot the anchor is above the bottom. -/
theorem Anc.yB_lt_top (hc : Function.Injective c) (hA : Anc G (Finset.univ.image c) (c t) σ)
    {j : Fin n} (hj : j ≠ t) : yB (Finset.univ.image c) < c t 1 := by
  have hm := Finset.mem_image_of_mem c (Finset.mem_univ j)
  exact lt_of_le_of_lt (lo_le hm 1) (hA.2 _ hm (hc.ne hj)).1

/-- The target heights are strictly increasing in the lexicographic order. -/
theorem hT_lt (hfy : ∀ i j, i < j → j < G.card → fy G i < fy G j) (hG : G.card = n)
    (hc : Function.Injective c)
    (hH : yB (Finset.univ.image c) < yT (Finset.univ.image c)) {i j : Fin n}
    (h : ancLt σ (c i) (c j)) :
    hT G (Finset.univ.image c) σ (c i) < hT G (Finset.univ.image c) σ (c j) := by
  have h1 := ratY_lt hfy (lexRk_lt hc h) (by rw [hG]; exact lexRk_lt_n hc σ j)
  have h2 := mul_lt_mul_of_pos_right h1 (sub_pos.mpr hH)
  unfold hT tH; linarith

/-- The target heights are not below the bottom. -/
theorem le_hT (hfy : ∀ i j, i < j → j < G.card → fy G i < fy G j) (hG : G.card = n)
    (hc : Function.Injective c)
    (hH : yB (Finset.univ.image c) < yT (Finset.univ.image c)) (i : Fin n) :
    yB (Finset.univ.image c) ≤ hT G (Finset.univ.image c) σ (c i) := by
  have h1 : 0 ≤ ratY G (lexRk (Finset.univ.image c) σ (c i)) := by
    rcases Nat.eq_zero_or_pos (lexRk (Finset.univ.image c) σ (c i)) with h | h
    · rw [h, ratY_zero]
    · rw [← ratY_zero G]
      exact (ratY_lt hfy h (by rw [hG]; exact lexRk_lt_n hc σ i)).le
  have h2 := mul_nonneg h1 (sub_pos.mpr hH).le
  unfold hT tH; linarith

/-- The anchor is on its target height. -/
theorem hT_anchor (hfy : ∀ i j, i < j → j < G.card → fy G i < fy G j) (hG : G.card = n)
    (h2 : 2 ≤ n) (hc : Function.Injective c) (hA : Anc G (Finset.univ.image c) (c t) σ) :
    hT G (Finset.univ.image c) σ (c t) = c t 1 := by
  have h0 : lexRk (Finset.univ.image c) σ (c t) = G.card - 1 := by
    rw [lexRk_c hc, hG]
    have e : Finset.univ.filter (fun j => ancLt σ (c j) (c t)) = Finset.univ.erase t := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro hj rfl; exact ancLt_irrefl _ _ hj
      · exact fun hj => Or.inl
          (hA.2 _ (Finset.mem_image_of_mem c (Finset.mem_univ j)) (hc.ne hj)).1
    rw [e, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  unfold hT tH
  rw [h0, ratY_last hfy (by omega), hA.yT_eq_top]; ring

end Heights

/-! ## The vertical move -/

/-- **The vertical move of class 1** (after `Pod.lf_move`; [Flocchini2008Arbitrary] §5.3, App. B,
`LastFix`, with lexicographic ranks): the mover `c k` passes no robot on its way to its target
height, so at any point `y` of its path the positions are distinct, `c t` is still the anchor on the
side `σ`, the target heights are the same, and (before the end) the mover is the same. -/
theorem anc_move {G : Multiset P} {n : ℕ} (h2 : 2 ≤ n) (hG : G.card = n)
    (hfy : ∀ i j, i < j → j < G.card → fy G i < fy G j) {c : Fin n → P}
    (hc : Function.Injective c) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {t k : Fin n}
    (hA : Anc G (Finset.univ.image c) (c t) σ) (hk : IsFix G (Finset.univ.image c) σ (c k))
    {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hy : y = a * c k 1 + b * hT G (Finset.univ.image c) σ (c k))
    {c' : Fin n → P} (hc'k : c' k = pt (c k 0) y) (hc'j : ∀ j, j ≠ k → c' j = c j) :
    c k 1 ≠ hT G (Finset.univ.image c) σ (c k) ∧ Function.Injective c' ∧
      Anc G (Finset.univ.image c') (c' t) σ ∧
      (∀ j, hT G (Finset.univ.image c') σ (c' j) = hT G (Finset.univ.image c) σ (c j)) ∧
      (y ≠ hT G (Finset.univ.image c) σ (c k) → IsFix G (Finset.univ.image c') σ (c' k)) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have mem : ∀ j, c j ∈ Finset.univ.image c := fun j => Finset.mem_image_of_mem c (Finset.mem_univ j)
  have mem' : ∀ j, c' j ∈ Finset.univ.image c' :=
    fun j => Finset.mem_image_of_mem c' (Finset.mem_univ j)
  obtain ⟨j1, hj1⟩ : ∃ j, j ≠ t := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2
    exact exists_ne t
  have hBT : yB (Finset.univ.image c) < c t 1 := hA.yB_lt_top hc hj1
  have hyT := hA.yT_eq_top
  have hH : yB (Finset.univ.image c) < yT (Finset.univ.image c) := by rw [hyT]; exact hBT
  have hτ : ∀ i j, ancLt σ (c i) (c j) →
      hT G (Finset.univ.image c) σ (c i) < hT G (Finset.univ.image c) σ (c j) :=
    fun i j h => hT_lt hfy hG hc hH h
  have hge : ∀ i, yB (Finset.univ.image c) ≤ hT G (Finset.univ.image c) σ (c i) :=
    fun i => le_hT hfy hG hc hH i
  have htop := hT_anchor hfy hG h2 hc hA
  have hy1 : y - c k 1 = b * (hT G (Finset.univ.image c) σ (c k) - c k 1) := by
    rw [hy, show a = 1 - b by linarith]; ring
  have hy2 : hT G (Finset.univ.image c) σ (c k) - y =
      a * (hT G (Finset.univ.image c) σ (c k) - c k 1) := by
    rw [hy, show b = 1 - a by linarith]; ring
  -- the two cases, with the position of `y`
  have hcase : (c k 1 < hT G (Finset.univ.image c) σ (c k) ∧ c k 1 ≤ y ∧
        y ≤ hT G (Finset.univ.image c) σ (c k) ∧
        ∀ j, c j 1 < hT G (Finset.univ.image c) σ (c j) → lexLe σ (c j) (c k)) ∨
      (hT G (Finset.univ.image c) σ (c k) < c k 1 ∧ y ≤ c k 1 ∧
        hT G (Finset.univ.image c) σ (c k) ≤ y ∧
        (∀ j, hT G (Finset.univ.image c) σ (c j) ≤ c j 1) ∧
        ∀ j, hT G (Finset.univ.image c) σ (c j) < c j 1 → lexLe σ (c k) (c j)) := by
    rcases hk.2 with ⟨h1, hmax⟩ | ⟨hall, h1, hmin⟩
    · have e1 := mul_nonneg hb (sub_nonneg.mpr h1.le)
      have e2 := mul_nonneg ha (sub_nonneg.mpr h1.le)
      exact Or.inl ⟨h1, by linarith, by linarith, fun j => hmax _ (mem j)⟩
    · have e1 := mul_nonneg hb (sub_nonneg.mpr h1.le)
      have e2 := mul_nonneg ha (sub_nonneg.mpr h1.le)
      exact Or.inr ⟨h1, by linarith, by linarith, fun j => hall _ (mem j),
        fun j => hmin _ (mem j)⟩
  have hne : c k 1 ≠ hT G (Finset.univ.image c) σ (c k) := by
    rcases hcase with h | h
    · exact h.1.ne
    · exact h.1.ne'
  have hkt : k ≠ t := by rintro rfl; exact hne htop.symm
  have hc't : c' t = c t := hc'j t hkt.symm
  have hx : ∀ j, c' j 0 = c j 0 := by
    intro j
    by_cases h : j = k
    · rw [h, hc'k, anc_pt0]
    · rw [hc'j j h]
  have hk1 : c' k 1 = y := by rw [hc'k, anc_pt1]
  -- the lexicographic order is kept
  have hord1 : ∀ i j, ancLt σ (c i) (c j) → ancLt σ (c' i) (c' j) := by
    intro i j h
    by_cases hi : i = k
    · by_cases hj : j = k
      · rw [hi, hj] at h; exact absurd h (ancLt_irrefl _ _)
      · subst hi
        unfold ancLt
        rw [hk1, hx, hx, hc'j j hj]
        rcases hcase with ⟨-, -, h3, hmax⟩ | ⟨-, h3, -, -, -⟩
        · have h4 : ¬ c j 1 < hT G (Finset.univ.image c) σ (c j) :=
            fun h' => ancLt_not_lexLe h (hmax j h')
          exact Or.inl (by linarith [hτ _ _ h])
        · rcases h with h | ⟨h, h0⟩
          · exact Or.inl (by linarith)
          · rcases lt_or_eq_of_le h3 with h3 | h3
            · exact Or.inl (by linarith)
            · exact Or.inr ⟨by linarith, h0⟩
    · by_cases hj : j = k
      · subst hj
        unfold ancLt
        rw [hk1, hx, hx, hc'j i hi]
        rcases hcase with ⟨-, h3, -, -⟩ | ⟨-, -, h3, -, hmin⟩
        · rcases h with h | ⟨h, h0⟩
          · exact Or.inl (by linarith)
          · rcases lt_or_eq_of_le h3 with h3 | h3
            · exact Or.inl (by linarith)
            · exact Or.inr ⟨by linarith, h0⟩
        · have h4 : ¬ hT G (Finset.univ.image c) σ (c i) < c i 1 :=
            fun h' => ancLt_not_lexLe h (hmin i h')
          exact Or.inl (by linarith [hτ _ _ h])
      · rwa [hc'j i hi, hc'j j hj]
  have hord : ∀ i j, ancLt σ (c' i) (c' j) ↔ ancLt σ (c i) (c j) := by
    refine fun i j => ⟨fun h => ?_, hord1 i j⟩
    by_cases hij : i = j
    · rw [hij] at h; exact absurd h (ancLt_irrefl _ _)
    · rcases ancLt_total hσ0 (hc.ne hij) with h' | h'
      · exact h'
      · exact absurd (ancLt_trans h (hord1 j i h')) (ancLt_irrefl _ _)
  have hinj' : Function.Injective c' := by
    intro i j e
    by_contra hij
    rcases ancLt_total hσ0 (hc.ne hij) with h | h
    · have := hord1 _ _ h; rw [e] at this; exact ancLt_irrefl _ _ this
    · have := hord1 _ _ h; rw [e] at this; exact ancLt_irrefl _ _ this
  have hrk : ∀ j, lexRk (Finset.univ.image c') σ (c' j) = lexRk (Finset.univ.image c) σ (c j) := by
    intro j
    rw [lexRk_c hinj', lexRk_c hc]
    exact congrArg Finset.card (Finset.filter_congr (fun l _ => hord l j))
  -- the mover stays between the bottom and the second highest place
  have hyB1 : yB (Finset.univ.image c) ≤ y := by
    have h1 : yB (Finset.univ.image c) ≤ c k 1 := lo_le (mem k) 1
    rcases hcase with h | h
    · linarith [h.2.1]
    · linarith [h.2.2.1, hge k]
  have hAk := hA.2 _ (mem k) (hc.ne hkt)
  have hkcap : hT G (Finset.univ.image c) σ (c k) - yB (Finset.univ.image c) ≤
      ratY G (G.card - 2) * (c t 1 - yB (Finset.univ.image c)) := by
    have h1 : lexRk (Finset.univ.image c) σ (c k) < lexRk (Finset.univ.image c) σ (c t) :=
      lexRk_lt hc (Or.inl hAk.1)
    have h3 := lexRk_lt_n hc σ t
    have h4 : ratY G (lexRk (Finset.univ.image c) σ (c k)) ≤ ratY G (G.card - 2) := by
      rcases Nat.lt_or_ge (lexRk (Finset.univ.image c) σ (c k)) (G.card - 2) with h | h
      · exact (ratY_lt hfy h (by omega)).le
      · rw [show lexRk (Finset.univ.image c) σ (c k) = G.card - 2 by omega]
    have h5 := mul_le_mul_of_nonneg_right h4 (sub_pos.mpr hBT).le
    unfold hT tH; rw [hyT]; linarith
  have hycap : y - yB (Finset.univ.image c) ≤
      ratY G (G.card - 2) * (c t 1 - yB (Finset.univ.image c)) := by
    rcases hcase with h | h
    · linarith [h.2.2.1]
    · linarith [h.2.1, hAk.2.1]
  have hytop : y < c t 1 := by
    have := hτ k t (Or.inl hAk.1)
    rcases hcase with h | h
    · linarith [h.2.2.1]
    · linarith [h.2.1, hAk.1]
  -- the bottom and the top are kept
  have hyB' : yB (Finset.univ.image c') = yB (Finset.univ.image c) := by
    obtain ⟨j0, hj0, e0⟩ : ∃ j, j ≠ k ∧ c j 1 = yB (Finset.univ.image c) := by
      obtain ⟨p, hp, hpe⟩ := exists_lo ⟨c k, mem k⟩ 1
      obtain ⟨j0, -, rfl⟩ := Finset.mem_image.mp hp
      have hpe : c j0 1 = yB (Finset.univ.image c) := hpe
      by_cases hj0 : j0 = k
      · subst hj0
        by_contra hno
        push Not at hno
        have h0 : lexRk (Finset.univ.image c) σ (c j0) = 0 := by
          rw [lexRk_c hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ hj
          have hjk : j ≠ j0 := by rintro rfl; exact ancLt_irrefl _ _ hj
          have h1 : yB (Finset.univ.image c) ≤ c j 1 := lo_le (mem j) 1
          have h3 := lt_of_le_of_ne h1 (hno j hjk).symm
          rcases hj with hj | ⟨hj, -⟩ <;> linarith
        apply hne
        unfold hT tH; rw [h0, ratY_zero, hpe]; ring
      · exact ⟨j0, hj0, hpe⟩
    rw [← e0, ← hc'j j0 hj0]
    refine yB_eq (mem' j0) fun q hq => ?_
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hq
    rw [hc'j j0 hj0, e0]
    by_cases hl : l = k
    · rw [hl, hk1]; exact hyB1
    · rw [hc'j l hl]; exact lo_le (mem l) 1
  have hA' : Anc G (Finset.univ.image c') (c' t) σ := by
    refine ⟨mem' t, fun v hv hvt => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hv
    rw [hyB', hx, hc't]
    by_cases hl : l = k
    · subst hl
      rw [hk1]; exact ⟨hytop, hycap, hAk.2.2⟩
    · rw [hc'j l hl]
      exact hA.2 _ (mem l) (hc.ne fun e => hvt (by rw [e]))
  have hyT' : yT (Finset.univ.image c') = yT (Finset.univ.image c) := by
    rw [hA'.yT_eq_top, hyT, hc't]
  have hhT : ∀ j, hT G (Finset.univ.image c') σ (c' j) = hT G (Finset.univ.image c) σ (c j) := by
    intro j; unfold hT tH; rw [hrk j, hyB', hyT']
  refine ⟨hne, hinj', hA', hhT, fun hyne => ⟨mem' k, ?_⟩⟩
  -- the weak order is kept as well
  have hle : ∀ i j, lexLe σ (c i) (c j) → lexLe σ (c' i) (c' j) := by
    intro i j h
    by_cases hij : i = j
    · rw [hij]; exact Or.inr ⟨rfl, le_rfl⟩
    · rcases ancLt_total hσ0 (hc.ne hij) with h' | h'
      · rcases hord1 _ _ h' with h1 | ⟨h1, h0⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h0.le⟩
      · exact absurd h (ancLt_not_lexLe h')
  rw [hhT k, hk1]
  rcases hcase with ⟨h1, -, h3, hmax⟩ | ⟨h1, -, h3, hall, hmin⟩
  · left
    refine ⟨lt_of_le_of_ne h3 hyne, fun v hv hvlt => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    rw [hhT j] at hvlt
    by_cases hj : j = k
    · rw [hj]; exact Or.inr ⟨rfl, le_rfl⟩
    · rw [hc'j j hj] at hvlt
      exact hle j k (hmax j hvlt)
  · right
    refine ⟨fun v hv => ?_, lt_of_le_of_ne h3 (Ne.symm hyne), fun v hv hvlt => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      rw [hhT j]
      by_cases hj : j = k
      · rw [hj, hk1]; exact h3
      · rw [hc'j j hj]; exact hall j
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      rw [hhT j] at hvlt
      by_cases hj : j = k
      · rw [hj]; exact Or.inr ⟨rfl, le_rfl⟩
      · rw [hc'j j hj] at hvlt
        exact hle k j (hmin j hvlt)

/-! ## The rule in class 1 -/

section Rule

variable {G : Multiset P} {S : Finset P} {T r : P} {σ : ℝ}

/-- The rule with an anchor and a mover. -/
theorem destNF_anc (hM : ¬ Matched G S) (hσ : σ = 1 ∨ σ = -1) (hA : Anc G S T σ)
    (hX : (S.erase T).Nonempty) (hr : IsFix G S σ r) (p : P) :
    destNF G S p = if p = r then pt (r 0) (hT G S σ r) else p := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have h : ∃ T, IsAnchor G S T := ⟨T, hA.isAnchor hσ hX⟩
  have e : choose h = T := isTopU_unique (choose_spec h).1 (hA.isAnchor hσ hX).1
  have eσ : anchorSide S (choose h) = σ := by rw [e]; exact hA.anchorSide_eq hσ hX
  have h2 : ∃ r, IsFix G S (anchorSide S (choose h)) r := ⟨r, by rw [eσ]; exact hr⟩
  have e2 : choose h2 = r :=
    isFix_unique (by rw [eσ]; exact hσ0) (choose_spec h2) (by rw [eσ]; exact hr)
  have hm : pondMove G S = some (r, pt (r 0) (hT G S σ r)) := by
    unfold pondMove
    rw [dite_eq_left h, dite_eq_left h2, e2, eσ]
  unfold destNF
  rw [ite_eq_right hM, hm]

/-- The rule with an anchor and no mover: nobody moves. -/
theorem destNF_anc_none (hM : ¬ Matched G S) (hσ : σ = 1 ∨ σ = -1) (hA : Anc G S T σ)
    (hX : (S.erase T).Nonempty) (hr : ¬ ∃ r, IsFix G S σ r) (p : P) : destNF G S p = p := by
  have h : ∃ T, IsAnchor G S T := ⟨T, hA.isAnchor hσ hX⟩
  have e : choose h = T := isTopU_unique (choose_spec h).1 (hA.isAnchor hσ hX).1
  have eσ : anchorSide S (choose h) = σ := by rw [e]; exact hA.anchorSide_eq hσ hX
  have h2 : ¬ ∃ r, IsFix G S (anchorSide S (choose h)) r := by rw [eσ]; exact hr
  have hm : pondMove G S = none := by
    unfold pondMove
    rw [dite_eq_left h, dite_eq_right h2]
  unfold destNF
  rw [ite_eq_right hM, hm]

/-- The number of misplaced heights, with the anchor known. -/
theorem offHeight_anc (hσ : σ = 1 ∨ σ = -1) (hA : Anc G S T σ) (hX : (S.erase T).Nonempty) :
    offHeight G S = (S.filter (fun p => p 1 ≠ hT G S σ p)).card := by
  have h : ∃ T, IsAnchor G S T := ⟨T, hA.isAnchor hσ hX⟩
  have e : choose h = T := isTopU_unique (choose_spec h).1 (hA.isAnchor hσ hX).1
  have eσ : anchorSide S (choose h) = σ := by rw [e]; exact hA.anchorSide_eq hσ hX
  unfold offHeight
  rw [dite_eq_left h, eσ]

/-! ### The other East bit -/

/-- The lexicographic rank is the same for the flipped set and the other side. -/
theorem anc_flip_lexRk (S : Finset P) (σ : ℝ) (p : P) :
    lexRk (S.image flipEast) (-σ) (flipEast p) = lexRk S σ p := by
  unfold lexRk
  rw [Finset.filter_image, Finset.card_image_of_injective _ af_fl_inj]
  simp only [af_fl0, af_fl1, neg_mul_neg]

/-- The target height is the same for the flipped set and the other side. -/
theorem anc_flip_hT (G : Multiset P) (S : Finset P) (σ : ℝ) (p : P) :
    hT G (S.image flipEast) (-σ) (flipEast p) = hT G S σ p := by
  unfold hT tH; rw [anc_flip_lexRk, af_yB, af_yT]

/-- Matched heights do not depend on the East direction. -/
theorem anc_flip_matched : Matched G (S.image flipEast) ↔ Matched G S := by
  unfold Matched tH
  simp only [forall_img, af_rk, af_yB, af_yT, af_fl1, af_fl_inj.eq_iff]

/-- The mover is carried to its flipped image, for the other side. -/
theorem anc_flip_isFix (h : IsFix G S σ r) : IsFix G (S.image flipEast) (-σ) (flipEast r) := by
  unfold IsFix lexLe at h ⊢
  simpa only [af_mem, forall_img, anc_flip_hT, af_fl0, af_fl1, neg_mul_neg] using h

/-- The anchor is carried to its flipped image, on the other side. -/
theorem anc_flip (h : Anc G S T σ) : Anc G (S.image flipEast) (flipEast T) (-σ) := by
  unfold Anc at h ⊢
  simpa only [af_mem, forall_img, af_yB, af_fl0, af_fl1, neg_mul_neg, ne_eq,
    af_fl_inj.eq_iff] using h

/-- The target of the mover of class 1 for both East bits: a vertical move to its target height. -/
theorem anc_ptgt {F : Multiset P} {n : ℕ} {c : Fin n → P} (hc : Function.Injective c)
    (hM : ¬ Matched (nf F) (Finset.univ.image c)) (hσ : σ = 1 ∨ σ = -1)
    (hA : Anc (nf F) (Finset.univ.image c) T σ) (hX : ((Finset.univ.image c).erase T).Nonempty)
    {k : Fin n} (hk : IsFix (nf F) (Finset.univ.image c) σ (c k)) (i : Fin n) (b : Bool) :
    ptgt F c i b =
      if i = k then pt (c k 0) (hT (nf F) (Finset.univ.image c) σ (c k)) else c i := by
  cases b with
  | true =>
    show destNF (nf F) (Finset.univ.image c) (c i) = _
    rw [destNF_anc hM hσ hA hX hk]
    simp only [hc.eq_iff]
  | false =>
    show flipEast (destNF (nf F) ((Finset.univ.image c).image flipEast) (flipEast (c i))) = _
    have hX' : (((Finset.univ.image c).image flipEast).erase (flipEast T)).Nonempty := by
      rw [← Finset.image_erase af_fl_inj]; exact hX.image _
    rw [destNF_anc (fun h => hM (anc_flip_matched.mp h))
      (by rcases hσ with rfl | rfl <;> norm_num) (anc_flip hA) hX' (anc_flip_isFix hk)]
    simp only [af_fl_inj.eq_iff, hc.eq_iff]
    by_cases h : i = k
    · rw [ite_eq_left h, ite_eq_left h, anc_fl_pt, anc_flip_hT, af_fl0, neg_neg]
    · rw [ite_eq_right h, ite_eq_right h, flipEast_flipEast]

end Rule

/-! ## The obligation -/

/-- **Obligation 6 of the design (hub task 6924)**, class 1, the vertical moves: every unfinished
intermediate configuration of the batch keeps the targets for both East bits, and the finished batch
is a good configuration of smaller measure. -/
theorem phaseObl_one : PhaseObl 1 := by
  intro F n hnd hNF h3 _ hn c hgood hkind
  have hc : Function.Injective c := hgood.1
  have hG : (nf F).card = n := by
    obtain ⟨⟨ρ, -, e⟩, -⟩ := hNF
    rw [e, Multiset.card_map, hn]
  have hfy : ∀ i j, i < j → j < (nf F).card → fy (nf F) i < fy (nf F) j :=
    fun i j => fy_lt_of_isNF hnd hNF
  -- an image of `n` distinct positions has a robot besides any given one
  have hE : ∀ d : Fin n → P, Function.Injective d → ∀ u, ((Finset.univ.image d).erase u).Nonempty := by
    intro d hd u
    rw [← Finset.card_pos]
    have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.image d) (a := u)
    rw [Finset.card_image_of_injective _ hd, Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨hM, T, hT0⟩ : ¬ Matched (nf F) (Finset.univ.image c) ∧
      ∃ T, IsAnchor (nf F) (Finset.univ.image c) T := by
    unfold pondKind at hkind
    split_ifs at hkind with h1 h2
    all_goals first | exact ⟨h1, h2⟩ | omega
  obtain ⟨σ, hσ, hA⟩ := anc_of_isAnchor (hE c hc T) hT0
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hA.1
  by_cases hL : ∃ r, IsFix (nf F) (Finset.univ.image c) σ r
  swap
  · have hst : ∀ i, ptgt F c i true = c i :=
      fun i => destNF_anc_none hM hσ hA (hE c hc _) hL (c i)
    refine ⟨fun c' hI => ?_, fun ⟨i, hi⟩ => absurd (hst i) hi⟩
    obtain ⟨hseg, i0, hi0⟩ := hI
    exfalso
    have e := hseg i0
    rw [hst, segment_same, Set.mem_singleton_iff] at e
    rw [hst] at hi0
    exact hi0 e
  obtain ⟨r, hr⟩ := hL
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr.1
  have htg := anc_ptgt hc hM hσ hA (hE c hc _) hr
  constructor
  · rintro c' ⟨hseg, i0, hi0⟩ i b
    have hc'j : ∀ j, j ≠ k → c' j = c j := by
      intro j hj
      have e := hseg j
      rw [htg j, ite_eq_right hj, segment_same, Set.mem_singleton_iff] at e
      exact e
    have hsk := hseg k
    rw [htg k, ite_eq_left rfl] at hsk
    obtain ⟨u, v, hu, hv, huv, hz⟩ := hsk
    have hc'k : c' k = pt (c k 0)
        (u * c k 1 + v * hT (nf F) (Finset.univ.image c) σ (c k)) := by
      rw [← hz]
      apply P_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, anc_pt0]
        rw [← add_mul, huv, one_mul]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, anc_pt1]
    obtain ⟨-, hinj', hA', hhT, hF'⟩ :=
      anc_move (by omega) hG hfy hc hσ hA hr hu hv huv rfl hc'k hc'j
    have hi0k : i0 = k := by
      by_contra h
      rw [htg i0, ite_eq_right h, hc'j i0 h] at hi0
      exact hi0 rfl
    rw [hi0k, htg k, ite_eq_left rfl] at hi0
    have hyne : u * c k 1 + v * hT (nf F) (Finset.univ.image c) σ (c k) ≠
        hT (nf F) (Finset.univ.image c) σ (c k) := fun e => hi0 (by rw [hc'k, e])
    have hM' : ¬ Matched (nf F) (Finset.univ.image c') := fun h => hyne (by
      have := h.eq_hT σ (Finset.mem_image_of_mem c' (Finset.mem_univ k))
      rwa [hhT k, hc'k, anc_pt1] at this)
    rw [anc_ptgt hinj' hM' hσ hA' (hE c' hinj' _) (hF' hyne) i b, htg i true]
    by_cases hi : i = k
    · rw [ite_eq_left hi, ite_eq_left hi, hhT k, hc'k, anc_pt0]
    · rw [ite_eq_right hi, ite_eq_right hi, hc'j i hi]
  · intro _
    have hc'k : ptgt F c k true = pt (c k 0) (hT (nf F) (Finset.univ.image c) σ (c k)) := by
      rw [htg k, ite_eq_left rfl]
    have hc'j : ∀ j, j ≠ k → ptgt F c j true = c j := fun j hj => by
      rw [htg j, ite_eq_right hj]
    obtain ⟨hne, hinj', hA', hhT, -⟩ := anc_move (c' := fun i => ptgt F c i true)
      (y := hT (nf F) (Finset.univ.image c) σ (c k)) (by omega) hG hfy hc hσ hA hr le_rfl
      zero_le_one (by norm_num) (by ring) hc'k hc'j
    have hX' := hE _ hinj' (ptgt F c t true)
    refine ⟨⟨hinj', hA'.kap_ne_zero hσ hX'⟩, ?_⟩
    have hbefore : pondMeasure F c = 3 + offHeight (nf F) (Finset.univ.image c) := by
      unfold pondMeasure
      rw [ite_eq_right (by rw [hkind]; norm_num), ite_eq_left hkind]
    rw [hbefore]
    by_cases hM' : Matched (nf F) (Finset.univ.image (fun i => ptgt F c i true))
    · have h0 : pondKind (nf F) (Finset.univ.image (fun i => ptgt F c i true)) = 0 := by
        unfold pondKind; rw [ite_eq_left hM']
      unfold pondMeasure
      rw [ite_eq_left h0]
      split_ifs <;> omega
    · have h1 : pondKind (nf F) (Finset.univ.image (fun i => ptgt F c i true)) = 1 := by
        unfold pondKind; rw [ite_eq_right hM', ite_eq_left ⟨_, hA'.isAnchor hσ hX'⟩]
      have hafter : pondMeasure F (fun i => ptgt F c i true) =
          3 + offHeight (nf F) (Finset.univ.image (fun i => ptgt F c i true)) := by
        unfold pondMeasure
        rw [ite_eq_right (by rw [h1]; norm_num), ite_eq_left h1]
      rw [hafter, offHeight_anc hσ hA (hE c hc _), offHeight_anc hσ hA' hX', Finset.filter_image,
        Finset.filter_image, Finset.card_image_of_injective _ hinj',
        Finset.card_image_of_injective _ hc]
      apply Nat.add_lt_add_left
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨k, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hne
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          rw [hhT k, hc'k, anc_pt1]
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [hhT j] at hj
        by_cases h : j = k
        · exfalso; apply hj; rw [h, hc'k, anc_pt1]
        · rwa [hc'j j h] at hj

end PondDesign

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
