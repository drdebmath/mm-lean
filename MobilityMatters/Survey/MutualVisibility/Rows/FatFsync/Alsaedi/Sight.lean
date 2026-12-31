module

public import MobilityMatters.Survey.MutualVisibility.Rows.FatFsync.Alsaedi.Safety

@[expose] public section

/-!
# Fat robots, FSYNC (Alsaedi route): final mutual sight of `alProg` within O(k) rounds after all robots are Red

Stub of hub task #925 (split, Contract A approved 21 Dec 2026).  Restubbed 22 Dec 2026 over the
program `h2` (coordinator's ruling of 22 Dec 06:1x; rules R1, R0, B, X in `Alsaedi/Program.lean`).
The statement of `sight_after` is unchanged.

Paper proof: Lean `ownscratch/lane6/t925/PROOF.md`, Lemma 1(b)(c) (`strict_after`) and Lemma 3
(`sight_step`), with the strictness of Lemma 3 in `ownscratch/lane2/t925/LEMMA3.md`.

| source | Lean name | status |
|---|---|---|
| PROOF.md Lemma 1(b)(c): every hull edge loses its two end robots to strict corners in each round, and strict corners stay strict | `strict_after` | PROVED |
| PROOF.md Lemma 3 with LEMMA3.md: after one round of rule B that ends in strictly convex position all robots see each other | `sight_step` | PROVED |
| #925 contract part 1 (convex position is not enough; final sight by corner expansion), against [Alsaedi2022Fat] p. 7 and Thm 2 proof p. 14 | `sight_after` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.FatFsync.Alsaedi

open MobilityMatters.Plane MobilityMatters.Assemble.Plane

/-- Strictly convex position: every robot is a strict corner of the hull. -/
def Strict {k : ℕ} (x : LConf k) : Prop :=
  ∀ i, ∃ u : P, ∀ l, l ≠ i → inner ℝ ((x l).1 - (x i).1) u < 0

/-! ## Helpers for `strict_after` (Lemma 1(b)(c)) -/

/-- Robot `i` is a strict corner of the hull of `x`. -/
def IsStrict {k : ℕ} (x : LConf k) (i : Fin k) : Prop :=
  ∃ u : P, ∀ l, l ≠ i → inner ℝ ((x l).1 - (x i).1) u < 0

/-- A Red robot on the hull boundary satisfies `Bd` in its view. -/
private lemma red_bd {k : ℕ} {x : LConf k} (hc : FatConfig (pos x)) (hbd : RedHull x)
    (i : Fin k) (hred : (x i).2 = 1) : (gview x i).Bd := by
  obtain ⟨u, _, hle, l₀, hlt⟩ := hbd i hred
  refine bd_of_half (gview x i) (dirs_unit x i) u ?_ ?_
  · intro d hd
    obtain ⟨j, hji, _, rfl⟩ := sees_of_dir x i hd
    have hpos : 0 < ‖rl x i j‖ := norm_pos_iff.mpr (fat_ne x hc hji)
    rw [unitV, inner_smul_left]
    simp only [RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (hle j)
  · have hl₀i : l₀ ≠ i := by
      intro h; subst h; simp at hlt
    by_cases hs : SeesFatBoundary (pos x) i l₀
    · refine ⟨unitV (rl x i l₀), dir_mem x hc hl₀i hs, ?_⟩
      have hpos : 0 < ‖rl x i l₀‖ := norm_pos_iff.mpr (fat_ne x hc hl₀i)
      rw [unitV, inner_smul_left]
      simp only [RCLike.conj_to_real]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hpos) hlt
    · obtain ⟨a, b, hai, hbi, hsa, hsb, s, t, hs0, ht0, hcomb⟩ :=
        Swept.hidden_in_visible_cone (pos x) hc i l₀ hl₀i.symm hs
      have hsum : s * inner ℝ (rl x i a) u + t * inner ℝ (rl x i b) u < 0 := by
        have h1 : inner ℝ (rl x i l₀) u = s * inner ℝ (rl x i a) u + t * inner ℝ (rl x i b) u := by
          have : rl x i l₀ = s • rl x i a + t • rl x i b := hcomb
          rw [this, inner_add_left, inner_smul_left, inner_smul_left]
          simp only [RCLike.conj_to_real]
        linarith
      have hha := hle a
      have hhb := hle b
      by_cases ha : inner ℝ (rl x i a) u < 0
      · refine ⟨unitV (rl x i a), dir_mem x hc hai hsa, ?_⟩
        have hpos : 0 < ‖rl x i a‖ := norm_pos_iff.mpr (fat_ne x hc hai)
        rw [unitV, inner_smul_left]
        simp only [RCLike.conj_to_real]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hpos) ha
      · have hb : inner ℝ (rl x i b) u < 0 := by nlinarith
        refine ⟨unitV (rl x i b), dir_mem x hc hbi hsb, ?_⟩
        have hpos : 0 < ‖rl x i b‖ := norm_pos_iff.mpr (fat_ne x hc hbi)
        rw [unitV, inner_smul_left]
        simp only [RCLike.conj_to_real]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hpos) hb

/-- Every Red robot on the hull boundary moves by rule B. -/
private lemma red_isOut {k : ℕ} {x : LConf k} (hc : FatConfig (pos x)) (hbd : RedHull x)
    (i : Fin k) (hred : (x i).2 = 1) {m : P × Fin 2} (hm : m ∈ (gview x i).Moves) :
    ∃ u c, (gview x i).IsOut u c ∧ m = ((x i).1 + disp c • u, 1) := by
  have hlight : (gview x i).light = 1 := hred
  rcases moves_cases x i hm with ⟨h1, _⟩ | ⟨_, u, c, ho, heq⟩ | ⟨hex, _⟩ | ⟨_, hnb, _⟩
  · exfalso
    rcases h1 with ⟨hl, _⟩ | ⟨hl, _⟩ <;> rw [hlight] at hl <;> exact absurd hl (by decide)
  · exact ⟨u, c, ho, heq⟩
  · exfalso; have hl := hex.2.2.1; rw [hlight] at hl; exact absurd hl (by decide)
  · exact absurd (red_bd hc hbd i hred) hnb

/-- A strict corner has `c < 1` in `IsOut`. -/
private lemma isOut_c_lt_one {k : ℕ} {x : LConf k} (hc : FatConfig (pos x)) {i : Fin k}
    {u : P} {c : ℝ} (ho : (gview x i).IsOut u c) (hs : IsStrict x i) : c < 1 := by
  obtain ⟨_, hc1, _, h1⟩ := isOut_facts (dirs_unit x i) ho
  rcases eq_or_lt_of_le hc1 with rfl | hlt
  · exfalso
    obtain ⟨e, he, hne, _⟩ := h1 rfl
    obtain ⟨a, hai, _, hae⟩ := sees_of_dir x i he
    obtain ⟨b, hbi, _, hbe⟩ := sees_of_dir x i hne
    obtain ⟨w, hw⟩ := hs
    have ha : inner ℝ e w < 0 := by
      rw [hae, unitV, inner_smul_left]; simp only [RCLike.conj_to_real]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (fat_ne x hc hai))) (hw a hai)
    have hb : inner ℝ (-e) w < 0 := by
      rw [hbe, unitV, inner_smul_left]; simp only [RCLike.conj_to_real]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (fat_ne x hc hbi))) (hw b hbi)
    rw [inner_neg_left] at hb
    linarith
  · exact hlt

/-- Conversely, `c < 1` in `IsOut` implies the robot is a strict corner. -/
private lemma strict_of_c_lt_one {k : ℕ} {x : LConf k} (hc : FatConfig (pos x)) {i : Fin k}
    {u : P} {c : ℝ} (ho : (gview x i).IsOut u c) (hlt : c < 1) : IsStrict x i := by
  obtain ⟨hc0, _, _, _⟩ := isOut_facts (dirs_unit x i) ho
  obtain ⟨s, hs0, hsc, hall⟩ := out_all x hc i ho
  have hspos : 0 < s := by
    have : 0 < s ^ 2 := by nlinarith
    nlinarith
  refine ⟨u, fun l hli => ?_⟩
  have hnorm : 0 < ‖rl x i l‖ := norm_pos_iff.mpr (fat_ne x hc hli)
  have hle := hall l hli
  nlinarith

/-- In an all-Red round, every strict corner stays a strict corner (Lemma 1(b)). -/
private lemma strict_step_one {k : ℕ} {x y : LConf k} (hc : FatConfig (pos x)) (hbd : RedHull x)
    (hred : ∀ i, (x i).2 = 1) (hy : ∀ i, y i ∈ (gview x i).Moves) {i : Fin k}
    (hs : IsStrict x i) : IsStrict y i := by
  obtain ⟨u, c, ho, hyi⟩ := red_isOut hc hbd i (hred i) (hy i)
  have hclt : c < 1 := isOut_c_lt_one hc ho hs
  obtain ⟨hc0, _, _, _⟩ := isOut_facts (dirs_unit x i) ho
  obtain ⟨s, hs0, hsc, hall⟩ := out_all x hc i ho
  have hspos : 0 < s := by nlinarith
  refine ⟨u, fun l hli => ?_⟩
  obtain ⟨ul, cl, hol, hyl⟩ := red_isOut hc hbd l (hred l) (hy l)
  obtain ⟨_, hcl1, _, _⟩ := isOut_facts (dirs_unit x l) hol
  have hrl : 0 ≤ inner ℝ (rl x l i) u := by
    have h1 := hall l hli
    have h2 : rl x l i = -rl x i l := by simp [rl]
    rw [h2, inner_neg_left]
    have : 0 ≤ s * ‖rl x i l‖ := mul_nonneg hs0 (norm_nonneg _)
    linarith
  have hgain : disp cl * inner ℝ ul u ≤ 2 := by
    have h1 := gain_le x hc l hol ho.unit_u hli.symm hrl
    have h2 : max (2 * cl) 1 ≤ 2 := max_le (by linarith) (by norm_num)
    linarith
  have hdisp : 2 ≤ disp c := disp_ge c
  have huu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, ho.unit_u]; norm_num
  have hdiff : (y l).1 - (y i).1 = rl x i l + disp cl • ul - disp c • u := by
    rw [hyi, hyl]; simp only [rl]; module
  rw [hdiff, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, huu]
  simp only [RCLike.conj_to_real]
  have hnorm : 0 < ‖rl x i l‖ := norm_pos_iff.mpr (fat_ne x hc hli)
  have h1 := hall l hli
  nlinarith

/-- Two unit vectors both orthogonal to a unit vector `e` are equal or opposite. -/
private lemma eq_or_neg_of_perp {e u v : P} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (heu : inner ℝ e u = 0) (hev : inner ℝ e v = 0) : v = u ∨ v = -u := by
  have hnorm : ‖v‖ ^ 2 = inner ℝ v e ^ 2 + inner ℝ v u ^ 2 := bas_norm he hu heu v
  have hve : inner ℝ v e = 0 := by rw [real_inner_comm]; exact hev
  rw [hv, hve] at hnorm
  have hsq : inner ℝ v u ^ 2 = 1 := by linarith
  have hcases : inner ℝ v u = 1 ∨ inner ℝ v u = -1 := by
    have : (inner ℝ v u - 1) * (inner ℝ v u + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  rcases hcases with h | h
  · left
    have h0 : ‖v - u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu, hv, h]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · right
    have h0 : ‖v + u‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hu, hv, h]; ring
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

/-- In an all-Red round with at least one non-strict robot, some non-strict robot becomes strict
(Lemma 1(c)). -/
private lemma flat_becomes_strict {k : ℕ} {x y : LConf k} (hc : FatConfig (pos x)) (hbd : RedHull x)
    (hred : ∀ i, (x i).2 = 1) (hy : ∀ i, y i ∈ (gview x i).Moves)
    (hflat : ∃ i, ¬ IsStrict x i) : ∃ m, ¬ IsStrict x m ∧ IsStrict y m := by
  classical
  obtain ⟨i, hi_flat⟩ := hflat
  obtain ⟨ui, ci, hoi, _⟩ := red_isOut hc hbd i (hred i) (hy i)
  have hci1 : ci = 1 := by
    obtain ⟨_, h1, _, _⟩ := isOut_facts (dirs_unit x i) hoi
    rcases eq_or_lt_of_le h1 with h | h
    · exact h
    · exact absurd (strict_of_c_lt_one hc hoi h) hi_flat
  obtain ⟨_, _, _, h1i⟩ := isOut_facts (dirs_unit x i) hoi
  obtain ⟨e, he_mem, _, he_perp⟩ := h1i hci1
  have he_unit : ‖e‖ = 1 := dirs_unit x i e he_mem
  obtain ⟨si, hsi0, _, halli⟩ := out_all x hc i hoi
  set h0 : ℝ := inner ℝ (x i).1 ui
  have hle_all : ∀ l, inner ℝ (x l).1 ui ≤ h0 := by
    intro l
    by_cases hli : l = i
    · subst hli; exact le_rfl
    · have h1 := halli l hli
      have h2 : inner ℝ (rl x i l) ui = inner ℝ (x l).1 ui - h0 := by
        simp only [rl, h0, inner_sub_left]
      have h3 : 0 ≤ si * ‖rl x i l‖ := mul_nonneg hsi0 (norm_nonneg (rl x i l))
      linarith
  obtain ⟨dneg, hdneg_mem, hdneg_lt⟩ := hoi.neg
  obtain ⟨rneg, hrneg_ne, _, hrneg_dir⟩ := sees_of_dir x i hdneg_mem
  have hrneg_lt : inner ℝ (x rneg).1 ui < h0 := by
    have hpos : 0 < ‖rl x i rneg‖ := norm_pos_iff.mpr (fat_ne x hc hrneg_ne)
    rw [hrneg_dir, unitV, inner_smul_left] at hdneg_lt
    simp only [RCLike.conj_to_real] at hdneg_lt
    have hneg : inner ℝ (rl x i rneg) ui < 0 := by nlinarith [inv_pos.mpr hpos]
    simp only [rl, inner_sub_left] at hneg
    linarith
  set S : Finset (Fin k) := Finset.univ.filter (fun l => inner ℝ (x l).1 ui = h0 ∧ ¬ IsStrict x l)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, hi_flat⟩
  obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image S (fun l => inner ℝ (x l).1 e) ⟨i, hiS⟩
  have hS_move : ∀ l ∈ S, (y l).1 = (x l).1 + (2 : ℝ) • ui := by
    intro l hlS
    obtain ⟨hl_eq, hl_flat⟩ := (Finset.mem_filter.mp hlS).2
    obtain ⟨ul, cl, hol, hyl⟩ := red_isOut hc hbd l (hred l) (hy l)
    have hcl1 : cl = 1 := by
      obtain ⟨_, h1, _, _⟩ := isOut_facts (dirs_unit x l) hol
      rcases eq_or_lt_of_le h1 with h | h
      · exact h
      · exact absurd (strict_of_c_lt_one hc hol h) hl_flat
    obtain ⟨_, _, _, h1l⟩ := isOut_facts (dirs_unit x l) hol
    obtain ⟨el, hel_mem, hnel_mem, hel_perp⟩ := h1l hcl1
    have hel_unit : ‖el‖ = 1 := dirs_unit x l el hel_mem
    obtain ⟨a, hal, _, ha_dir⟩ := sees_of_dir x l hel_mem
    obtain ⟨b, hbl, _, hb_dir⟩ := sees_of_dir x l hnel_mem
    have hel_ui : inner ℝ el ui = 0 := by
      have hposa : 0 < ‖rl x l a‖ := norm_pos_iff.mpr (fat_ne x hc hal)
      have hposb : 0 < ‖rl x l b‖ := norm_pos_iff.mpr (fat_ne x hc hbl)
      have h1 : inner ℝ el ui ≤ 0 := by
        rw [ha_dir, unitV, inner_smul_left]; simp only [RCLike.conj_to_real]
        have : inner ℝ (rl x l a) ui ≤ 0 := by
          simp only [rl, inner_sub_left]; linarith [hle_all a]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hposa.le) this
      have h2 : inner ℝ (-el) ui ≤ 0 := by
        rw [hb_dir, unitV, inner_smul_left]; simp only [RCLike.conj_to_real]
        have : inner ℝ (rl x l b) ui ≤ 0 := by
          simp only [rl, inner_sub_left]; linarith [hle_all b]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hposb.le) this
      rw [inner_neg_left] at h2
      linarith
    have hul_eq : ul = ui := by
      rcases eq_or_neg_of_perp hel_unit hoi.unit_u hol.unit_u hel_ui hel_perp with h | h
      · exact h
      · exfalso
        obtain ⟨sl, hsl0, _, halll⟩ := out_all x hc l hol
        have hrne : rneg ≠ l := by
          intro hrl; subst hrl; linarith
        have h1 := halll rneg hrne
        rw [h, inner_neg_right] at h1
        have h2 : inner ℝ (rl x l rneg) ui < 0 := by
          simp only [rl, inner_sub_left]; linarith
        have h3 : 0 ≤ sl * ‖rl x l rneg‖ := mul_nonneg hsl0 (norm_nonneg _)
        linarith
    have hdisp : disp cl = 2 := by
      rw [hcl1, disp]; norm_num
    rw [hyl, hul_eq, hdisp]
  have huu : inner ℝ ui ui = 1 := by
    rw [real_inner_self_eq_norm_sq, hoi.unit_u]; norm_num
  have hS_height : ∀ l ∈ S, inner ℝ (y l).1 ui = h0 + 2 := by
    intro l hlS
    rw [hS_move l hlS, inner_add_left, inner_smul_left, huu]
    simp only [RCLike.conj_to_real]
    linarith [(Finset.mem_filter.mp hlS).2.1]
  have hS_e : ∀ l ∈ S, inner ℝ (y l).1 e = inner ℝ (x l).1 e := by
    intro l hlS
    rw [hS_move l hlS, inner_add_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have : inner ℝ ui e = 0 := by rw [real_inner_comm]; exact he_perp
    rw [this]; ring
  have hnotS_height : ∀ l, l ∉ S → inner ℝ (y l).1 ui < h0 + 2 := by
    intro l hlnot
    obtain ⟨ul, cl, hol, hyl⟩ := red_isOut hc hbd l (hred l) (hy l)
    obtain ⟨_, hcl1, _, _⟩ := isOut_facts (dirs_unit x l) hol
    have hli : l ≠ i := fun h => hlnot (h ▸ hiS)
    have hrl : 0 ≤ inner ℝ (rl x l i) ui := by
      simp only [rl, inner_sub_left]; linarith [hle_all l]
    have hgain := gain_le x hc l hol hoi.unit_u hli.symm hrl
    have hyl_h : inner ℝ (y l).1 ui = inner ℝ (x l).1 ui + disp cl * inner ℝ ul ui := by
      rw [hyl, inner_add_left, inner_smul_left]; simp only [RCLike.conj_to_real]
    rw [hyl_h]
    rcases eq_or_lt_of_le (hle_all l) with heq | hlt
    · have hl_str : IsStrict x l := by
        by_contra hfl
        exact hlnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, heq, hfl⟩)
      have hcl_lt : cl < 1 := isOut_c_lt_one hc hol hl_str
      have hmax : max (2 * cl) 1 < 2 := max_lt (by linarith) (by norm_num)
      linarith
    · have hmax : max (2 * cl) 1 ≤ 2 := max_le (by linarith) (by norm_num)
      linarith
  -- Choose ε > 0 small enough that ui + ε • e separates m from every l ≠ m
  set M : ℝ := 1 + ∑ l : Fin k, |inner ℝ ((y l).1 - (y m).1) e|
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ l : Fin k, |inner ℝ ((y l).1 - (y m).1) e| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ l, l ∉ S → inner ℝ (y l).1 ui + δ ≤ h0 + 2 := by
    by_cases hne : (Finset.univ.filter (fun l => l ∉ S)).Nonempty
    · obtain ⟨l0, hl0, hl0_min⟩ :=
        Finset.exists_min_image _ (fun l => (h0 + 2) - inner ℝ (y l).1 ui) hne
      have hl0_not : l0 ∉ S := (Finset.mem_filter.mp hl0).2
      refine ⟨(h0 + 2) - inner ℝ (y l0).1 ui, by linarith [hnotS_height l0 hl0_not], fun l hl => ?_⟩
      have := hl0_min l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun l hl => ?_⟩
      exact absurd ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩ hne
  obtain ⟨δ, hδpos, hδ⟩ := hgap
  set ε : ℝ := δ / (2 * M)
  have hεpos : 0 < ε := div_pos hδpos (by linarith)
  refine ⟨m, (Finset.mem_filter.mp hmS).2.2, ui + ε • e, fun l hlm => ?_⟩
  rw [inner_add_right, inner_smul_right]
  by_cases hlS : l ∈ S
  · have h1 : inner ℝ ((y l).1 - (y m).1) ui = 0 := by
      rw [inner_sub_left, hS_height l hlS, hS_height m hmS, sub_self]
    have h2 : inner ℝ ((y l).1 - (y m).1) e < 0 := by
      rw [inner_sub_left, hS_e l hlS, hS_e m hmS]
      have hle := hm_max l hlS
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hnorm := bas_norm he_unit hoi.unit_u he_perp ((x l).1 - (x m).1)
        have hsub_e : inner ℝ ((x l).1 - (x m).1) e = 0 := by
          rw [inner_sub_left]; linarith
        have hsub_u : inner ℝ ((x l).1 - (x m).1) ui = 0 := by
          rw [inner_sub_left, (Finset.mem_filter.mp hlS).2.1, (Finset.mem_filter.mp hmS).2.1, sub_self]
        rw [hsub_e, hsub_u] at hnorm
        have h0 : (x l).1 - (x m).1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg ((x l).1 - (x m).1)])
        exact fat_ne x hc hlm h0
      · linarith
    rw [h1]; nlinarith
  · have h1 : inner ℝ ((y l).1 - (y m).1) ui ≤ -δ := by
      rw [inner_sub_left, hS_height m hmS]
      linarith [hδ l hlS]
    have hle_M : |inner ℝ ((y l).1 - (y m).1) e| ≤ M := by
      have hmem : |inner ℝ ((y l).1 - (y m).1) e| ≤ ∑ r : Fin k, |inner ℝ ((y r).1 - (y m).1) e| :=
        Finset.single_le_sum (f := fun r => |inner ℝ ((y r).1 - (y m).1) e|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
      linarith
    have h2 : ε * inner ℝ ((y l).1 - (y m).1) e ≤ δ / 2 := by
      have hle_abs : inner ℝ ((y l).1 - (y m).1) e ≤ M := le_trans (le_abs_self _) hle_M
      have hmul : ε * inner ℝ ((y l).1 - (y m).1) e ≤ ε * M := mul_le_mul_of_nonneg_left hle_abs hεpos.le
      have heq : ε * M = δ / 2 := by
        simp only [ε]; field_simp [hMpos.ne']
      linarith
    linarith

/-- **All robots are strict corners** from `O(k)` rounds after all are Red (PROOF.md, Lemma 1). -/
theorem strict_after : ∃ C : ℕ, ∀ (k : ℕ) (c : Config k), 2 ≤ k → FatConfig c →
    ∀ xs : ℕ → LConf k, IsRun c xs → ∀ T₀ : ℕ, (∀ i, (xs T₀ i).2 = 1) →
      ∀ t, T₀ + C * k + C ≤ t → Strict (xs t) := by
  classical
  refine ⟨1, fun k c _ hc xs hr T₀ hT₀ t ht => ?_⟩
  have hred : ∀ n i, (xs (T₀ + n) i).2 = 1 := by
    intro n
    induction n with
    | zero => exact hT₀
    | succ n ih =>
      intro i
      obtain ⟨hfc, _, hbd⟩ := run_inv hc hr (T₀ + n)
      obtain ⟨_, _, _, heq⟩ := red_isOut hfc hbd i (ih i) (hr.mem_moves (T₀ + n) i)
      rw [show T₀ + (n + 1) = T₀ + n + 1 by omega, heq]
  have hcard : ∀ n, min k ((Finset.univ.filter (fun i => IsStrict (xs T₀) i)).card + n) ≤
      (Finset.univ.filter (fun i => IsStrict (xs (T₀ + n)) i)).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      set S0 := Finset.univ.filter (fun i => IsStrict (xs T₀) i)
      set Sn := Finset.univ.filter (fun i => IsStrict (xs (T₀ + n)) i)
      set Sn1 := Finset.univ.filter (fun i => IsStrict (xs (T₀ + (n + 1))) i)
      obtain ⟨hfc, _, hbd⟩ := run_inv hc hr (T₀ + n)
      have hsub : Sn ⊆ Sn1 := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        rw [show T₀ + (n + 1) = T₀ + n + 1 by omega]
        exact strict_step_one hfc hbd (hred n) (hr.mem_moves (T₀ + n)) (Finset.mem_filter.mp hi).2
      by_cases hfull : Sn.card = k
      · have hle : Sn.card ≤ Sn1.card := Finset.card_le_card hsub
        omega
      · have hlt : Sn.card < (Finset.univ : Finset (Fin k)).card := by
          have hle : Sn.card ≤ k := by simpa using Finset.card_le_univ Sn
          simpa using lt_of_le_of_ne hle hfull
        have hflat : ∃ i, ¬ IsStrict (xs (T₀ + n)) i := by
          by_contra hall
          push Not at hall
          have : Sn = Finset.univ := Finset.filter_eq_self.mpr (fun i _ => hall i)
          rw [this] at hlt
          exact lt_irrefl _ hlt
        obtain ⟨m, hm_not, hm_str⟩ :=
          flat_becomes_strict hfc hbd (hred n) (hr.mem_moves (T₀ + n)) hflat
        have hm1 : m ∈ Sn1 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩
          rw [show T₀ + (n + 1) = T₀ + n + 1 by omega]
          exact hm_str
        have hm0 : m ∉ Sn := fun h => hm_not (Finset.mem_filter.mp h).2
        have hss : Sn ⊂ Sn1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hm0 (h ▸ hm1)⟩
        have hinc : Sn.card + 1 ≤ Sn1.card := Finset.card_lt_card hss
        omega
  have hdt : t = T₀ + (t - T₀) := by omega
  have hge : k ≤ (Finset.univ.filter (fun i => IsStrict (xs t) i)).card := by
    have h1 := hcard (t - T₀)
    rw [← hdt] at h1
    omega
  intro i
  have heq : Finset.univ.filter (fun i => IsStrict (xs t) i) = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using hge))
  have hi : i ∈ Finset.univ.filter (fun i => IsStrict (xs t) i) := by rw [heq]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

/-! ## Helpers for `sight_step` (Lemma 3 + LEMMA3.md) -/

/-- Point `o + x • e + y • n` in an orthonormal frame `(e, n)` with origin `o`. -/
noncomputable def frPt (o e n : P) (x y : ℝ) : P := o + x • e + y • n

/-- The `e`-coordinate of `frPt o e n x y` relative to `o` is `x`. This uses `he : ‖e‖ = 1` and `hen : inner ℝ e n = 0`; no hypothesis on `n` being unit is needed. -/
private lemma frPt_inner_e {o e n : P} (he : ‖e‖ = 1) (hen : inner ℝ e n = 0) (x y : ℝ) :
    inner ℝ (frPt o e n x y - o) e = x := by
  have h1 : frPt o e n x y - o = x • e + y • n := by simp only [frPt]; module
  rw [h1, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, he,
    real_inner_comm e n, hen]
  simp

/-- The `n`-coordinate of `frPt o e n x y` relative to `o` is `y`. This uses `hn : ‖n‖ = 1` and `hen : inner ℝ e n = 0`; no hypothesis on `e` being unit is needed. -/
private lemma frPt_inner_n {o e n : P} (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0) (x y : ℝ) :
    inner ℝ (frPt o e n x y - o) n = y := by
  have h1 : frPt o e n x y - o = x • e + y • n := by simp only [frPt]; module
  rw [h1, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hn, hen]
  simp

/-- Every point `z` is reconstructed from its coordinates relative to `o` in the orthonormal frame `(e, n)`: `z = frPt o e n (inner ℝ (z - o) e) (inner ℝ (z - o) n)`. Requires `he : ‖e‖ = 1`, `hn : ‖n‖ = 1` and `hen : inner ℝ e n = 0`. -/
private lemma frPt_eq {o e n : P} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0) (z : P) :
    z = frPt o e n (inner ℝ (z - o) e) (inner ℝ (z - o) n) := by
  set w := z - frPt o e n (inner ℝ (z - o) e) (inner ℝ (z - o) n)
  have hwe : inner ℝ w e = 0 := by
    have : w = (z - o) - (frPt o e n (inner ℝ (z - o) e) (inner ℝ (z - o) n) - o) := by
      simp only [w]; module
    rw [this, inner_sub_left, frPt_inner_e he hen, sub_self]
  have hwn : inner ℝ w n = 0 := by
    have : w = (z - o) - (frPt o e n (inner ℝ (z - o) e) (inner ℝ (z - o) n) - o) := by
      simp only [w]; module
    rw [this, inner_sub_left, frPt_inner_n hn hen, sub_self]
  have h0 : ‖w‖ ^ 2 = 0 := by rw [bas_norm he hn hen w, hwe, hwn]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

/-- The squared distance between `z` and `w` is the sum of the squared differences of their coordinates relative to `o` in the orthonormal frame `(e, n)`. Requires `he : ‖e‖ = 1`, `hn : ‖n‖ = 1` and `hen : inner ℝ e n = 0`. -/
private lemma frPt_dist_sq {o e n : P} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0)
    (z w : P) :
    dist z w ^ 2 =
      (inner ℝ (z - o) e - inner ℝ (w - o) e) ^ 2 +
      (inner ℝ (z - o) n - inner ℝ (w - o) n) ^ 2 := by
  rw [dist_eq_norm, bas_norm he hn hen (z - w)]
  have hsub : z - w = (z - o) - (w - o) := by module
  simp only [hsub, inner_sub_left]

/-- (f1): Every new position `y l` is at distance at least `2` from any segment `[x a, x b]`. -/
private lemma dist_old_seg {k : ℕ} {x y : LConf k} (hc : FatConfig (pos x)) (hbd : RedHull x)
    (hred : ∀ i, (x i).2 = 1) (hy : ∀ i, y i ∈ (gview x i).Moves) (l a b : Fin k)
    {z : P} (hz : z ∈ segment ℝ (x a).1 (x b).1) : 2 ≤ dist (y l).1 z := by
  obtain ⟨ul, cl, hol, hyl⟩ := red_isOut hc hbd l (hred l) (hy l)
  obtain ⟨sl, hsl0, _, hall⟩ := out_all x hc l hol
  have hle : ∀ r : Fin k, inner ℝ ((x r).1 - (x l).1) ul ≤ 0 := by
    intro r
    by_cases hrl : r = l
    · subst hrl; simp
    · have h1 := hall r hrl
      have h2 : 0 ≤ sl * ‖rl x l r‖ := mul_nonneg hsl0 (norm_nonneg _)
      linarith
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hinner_z : inner ℝ (s • (x a).1 + t • (x b).1 - (x l).1) ul ≤ 0 := by
    have hdec : s • (x a).1 + t • (x b).1 - (x l).1 =
        s • ((x a).1 - (x l).1) + t • ((x b).1 - (x l).1) := by
      have : (x l).1 = (s + t) • (x l).1 := by rw [hst, one_smul]
      conv_lhs => rw [this]
      module
    rw [hdec, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    nlinarith [hle a, hle b]
  have huu : inner ℝ ul ul = 1 := by
    rw [real_inner_self_eq_norm_sq, hol.unit_u]; norm_num
  have hinner_y : 2 ≤ inner ℝ ((y l).1 - (s • (x a).1 + t • (x b).1)) ul := by
    have hdec : (y l).1 - (s • (x a).1 + t • (x b).1) =
        disp cl • ul - (s • (x a).1 + t • (x b).1 - (x l).1) := by
      rw [hyl]; module
    rw [hdec, inner_sub_left, inner_smul_left, huu]
    simp only [RCLike.conj_to_real]
    linarith [disp_ge cl]
  have hcs : inner ℝ ((y l).1 - (s • (x a).1 + t • (x b).1)) ul ≤
      ‖(y l).1 - (s • (x a).1 + t • (x b).1)‖ * ‖ul‖ := real_inner_le_norm _ _
  rw [hol.unit_u, mul_one] at hcs
  rw [dist_eq_norm]
  linarith

/-- (f2): Every new position `y l` (`l ≠ a`) is at distance at least `2` from `[x a, y a]`. -/
private lemma dist_move_seg {k : ℕ} {x y : LConf k} (hc : FatConfig (pos x))
    (hred : ∀ i, (x i).2 = 1) (hy : ∀ i, y i ∈ (gview x i).Moves) {l a : Fin k} (hla : l ≠ a)
    {z : P} (hz : z ∈ segment ℝ (x a).1 (y a).1) : 2 ≤ dist (y l).1 z := by
  have hne : ∀ r, ¬ ExitCase (gview x r) := by
    intro r hex
    have h1 : (gview x r).light = 0 := hex.2.2.1
    have h2 : (gview x r).light = 1 := hred r
    rw [h2] at h1; exact absurd h1 (by decide)
  rw [dist_comm]
  exact swept_pair_nonexit x hc y hy a l hla.symm (hne a) (hne l) z hz (y l).1
    (right_mem_segment ℝ (x l).1 (y l).1)

/-- (f3): Distance from `y a` to line `x a, x b` is at most `2`. -/
private lemma dist_line_le_two {k : ℕ} {x y : LConf k} (hc : FatConfig (pos x)) (hbd : RedHull x)
    (hred : ∀ i, (x i).2 = 1) (hy : ∀ i, y i ∈ (gview x i).Moves) {a b : Fin k} (hab : a ≠ b)
    {n : P} (hn : ‖n‖ = 1) (hperp : inner ℝ ((x b).1 - (x a).1) n = 0) :
    |inner ℝ ((y a).1 - (x a).1) n| ≤ 2 := by
  obtain ⟨ua, ca, hoa, hya⟩ := red_isOut hc hbd a (hred a) (hy a)
  obtain ⟨_, hca1, _, _⟩ := isOut_facts (dirs_unit x a) hoa
  have hmax : max (2 * ca) 1 ≤ 2 := max_le (by linarith) (by norm_num)
  have hpos : inner ℝ ((y a).1 - (x a).1) n ≤ 2 := by
    have h1 := gain_le x hc a hoa hn hab.symm (by simp [rl, hperp])
    have h2 : (y a).1 - (x a).1 = disp ca • ua := by rw [hya]; module
    rw [h2, inner_smul_left]; simp only [RCLike.conj_to_real]; linarith
  have hneg : -(inner ℝ ((y a).1 - (x a).1) n) ≤ 2 := by
    have hn' : ‖-n‖ = 1 := by rw [norm_neg, hn]
    have h1 := gain_le x hc a hoa hn' hab.symm (by simp [rl, inner_neg_right, hperp])
    have h2 : (y a).1 - (x a).1 = disp ca • ua := by rw [hya]; module
    rw [h2, inner_smul_left]; simp only [RCLike.conj_to_real]
    rw [inner_neg_right] at h1; linarith
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- Monotonicity of `i' - i - j - j'` along `j' - i'`. -/
private lemma path_mono {k : ℕ} {x y : LConf k} (hc : FatConfig (pos x)) (hbd : RedHull x)
    (hred : ∀ i, (x i).2 = 1) (hy : ∀ i, y i ∈ (gview x i).Moves) {i j : Fin k} (hij : i ≠ j) :
    0 ≤ inner ℝ ((x i).1 - (y i).1) ((y j).1 - (y i).1) ∧
    0 ≤ inner ℝ ((y j).1 - (x j).1) ((y j).1 - (y i).1) ∧
    ‖(x j).1 - (x i).1‖ ^ 2 ≤ inner ℝ ((x j).1 - (x i).1) ((y j).1 - (y i).1) := by
  obtain ⟨ui, ci, hoi, hyi⟩ := red_isOut hc hbd i (hred i) (hy i)
  obtain ⟨uj, cj, hoj, hyj⟩ := red_isOut hc hbd j (hred j) (hy j)
  obtain ⟨si, hsi0, _, halli⟩ := out_all x hc i hoi
  obtain ⟨sj, hsj0, _, hallj⟩ := out_all x hc j hoj
  obtain ⟨_, hci1, _, _⟩ := isOut_facts (dirs_unit x i) hoi
  obtain ⟨_, hcj1, _, _⟩ := isOut_facts (dirs_unit x j) hoj
  have h1 : inner ℝ ((y j).1 - (y i).1) ui ≤ 0 := by
    have hji : inner ℝ (rl x i j) ui ≤ 0 := by
      have := halli j hij.symm
      have : 0 ≤ si * ‖rl x i j‖ := mul_nonneg hsi0 (norm_nonneg _)
      linarith
    have hrl : 0 ≤ inner ℝ (rl x j i) ui := by
      have : rl x j i = -rl x i j := by simp [rl]
      rw [this, inner_neg_left]; linarith
    have hgain := gain_le x hc j hoj hoi.unit_u hij hrl
    have hmax : max (2 * cj) 1 ≤ 2 := max_le (by linarith) (by norm_num)
    have huu : inner ℝ ui ui = 1 := by rw [real_inner_self_eq_norm_sq, hoi.unit_u]; norm_num
    have hdec : (y j).1 - (y i).1 = rl x i j + disp cj • uj - disp ci • ui := by
      rw [hyi, hyj]; simp only [rl]; module
    rw [hdec, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, huu]
    simp only [RCLike.conj_to_real]
    linarith [disp_ge ci]
  have h2 : inner ℝ ((y i).1 - (y j).1) uj ≤ 0 := by
    have hij' : inner ℝ (rl x j i) uj ≤ 0 := by
      have := hallj i hij
      have : 0 ≤ sj * ‖rl x j i‖ := mul_nonneg hsj0 (norm_nonneg _)
      linarith
    have hrl : 0 ≤ inner ℝ (rl x i j) uj := by
      have : rl x i j = -rl x j i := by simp [rl]
      rw [this, inner_neg_left]; linarith
    have hgain := gain_le x hc i hoi hoj.unit_u hij.symm hrl
    have hmax : max (2 * ci) 1 ≤ 2 := max_le (by linarith) (by norm_num)
    have huu : inner ℝ uj uj = 1 := by rw [real_inner_self_eq_norm_sq, hoj.unit_u]; norm_num
    have hdec : (y i).1 - (y j).1 = rl x j i + disp ci • ui - disp cj • uj := by
      rw [hyi, hyj]; simp only [rl]; module
    rw [hdec, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, huu]
    simp only [RCLike.conj_to_real]
    linarith [disp_ge cj]
  refine ⟨?_, ?_, ?_⟩
  · have hdec : (x i).1 - (y i).1 = -(disp ci • ui) := by rw [hyi]; module
    rw [hdec, inner_neg_left, inner_smul_left, real_inner_comm]
    simp only [RCLike.conj_to_real]
    have hdp : 0 ≤ disp ci := by linarith [disp_ge ci]
    nlinarith
  · have hdec : (y j).1 - (x j).1 = disp cj • uj := by rw [hyj]; module
    rw [hdec, inner_smul_left, real_inner_comm]
    simp only [RCLike.conj_to_real]
    have hdp : 0 ≤ disp cj := by linarith [disp_ge cj]
    have : inner ℝ ((y j).1 - (y i).1) uj = -inner ℝ ((y i).1 - (y j).1) uj := by
      rw [← inner_neg_left]; congr 1; module
    rw [this]; nlinarith
  · have hdec : (y j).1 - (y i).1 =
        disp cj • uj + ((x j).1 - (x i).1) - disp ci • ui := by
      rw [hyi, hyj]; module
    rw [hdec, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hji : inner ℝ ((x j).1 - (x i).1) ui ≤ 0 := by
      have := halli j hij.symm
      have : 0 ≤ si * ‖rl x i j‖ := mul_nonneg hsi0 (norm_nonneg _)
      linarith
    have hij' : 0 ≤ inner ℝ ((x j).1 - (x i).1) uj := by
      have := hallj i hij
      have h1 : 0 ≤ sj * ‖rl x j i‖ := mul_nonneg hsj0 (norm_nonneg _)
      have h2 : (x j).1 - (x i).1 = -rl x j i := by simp [rl]
      rw [h2, inner_neg_left]; linarith
    have hdi : 0 ≤ disp ci := by linarith [disp_ge ci]
    have hdj : 0 ≤ disp cj := by linarith [disp_ge cj]
    nlinarith

/-- Lemma 1(a) (strict support growth): when there are at least 3 robots, the hull expands strictly
in every unit direction `w`. -/
private lemma hull_expand_strict {k : ℕ} {x y : LConf k} (hc : FatConfig (pos x)) (hbd : RedHull x)
    (hred : ∀ i, (x i).2 = 1) (hy : ∀ i, y i ∈ (gview x i).Moves) {i j l : Fin k}
    (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) {w : P} (hw : ‖w‖ = 1) (a : Fin k) :
    ∃ m : Fin k, inner ℝ (x a).1 w < inner ℝ (y m).1 w := by
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ (fun r => inner ℝ (x r).1 w) ⟨a, Finset.mem_univ a⟩
  have hle_w : ∀ r : Fin k, inner ℝ (rl x m r) w ≤ 0 := by
    intro r
    simp only [rl, inner_sub_left]
    linarith [hm_max r (Finset.mem_univ r)]
  obtain ⟨um, cm, hom, hym⟩ := red_isOut hc hbd m (hred m) (hy m)
  obtain ⟨e, he_mem, f, hf_mem, hef_eq, _, he_le, _, hef_one⟩ := hom.ext
  have he_unit : ‖e‖ = 1 := dirs_unit x m e he_mem
  have hf_unit : ‖f‖ = 1 := dirs_unit x m f hf_mem
  have he_w : inner ℝ e w ≤ 0 := by
    obtain ⟨r, hrm, _, rfl⟩ := sees_of_dir x m he_mem
    rw [unitV, inner_smul_left]; simp only [RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hle_w r)
  have hf_w : inner ℝ f w ≤ 0 := by
    obtain ⟨r, hrm, _, rfl⟩ := sees_of_dir x m hf_mem
    rw [unitV, inner_smul_left]; simp only [RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hle_w r)
  -- Show e ≠ f (else all robots are collinear, impossible for 3 distinct robots under RedHull)
  have hef_ne : e ≠ f := by
    intro heq
    have hdirs : (gview x m).dirs = {e} := (hef_one heq).1
    have hcol : ∀ r : Fin k, ∃ t : ℝ, (x r).1 - (x m).1 = t • e := by
      intro r
      by_cases hrm : r = m
      · subst hrm; exact ⟨0, by simp⟩
      · by_cases hs : SeesFatBoundary (pos x) m r
        · have hmem : unitV (rl x m r) ∈ (gview x m).dirs := dir_mem x hc hrm hs
          rw [hdirs, Finset.mem_singleton] at hmem
          refine ⟨‖rl x m r‖, ?_⟩
          rw [← hmem]
          exact norm_smul_unitV (fat_ne x hc hrm)
        · obtain ⟨p1, p2, hp1, hp2, hs1, hs2, s, t, _, _, hcomb⟩ :=
            Swept.hidden_in_visible_cone (pos x) hc m r (Ne.symm hrm) hs
          have hm1 : unitV (rl x m p1) = e := by
            have := dir_mem x hc hp1 hs1; rw [hdirs, Finset.mem_singleton] at this; exact this
          have hm2 : unitV (rl x m p2) = e := by
            have := dir_mem x hc hp2 hs2; rw [hdirs, Finset.mem_singleton] at this; exact this
          refine ⟨s * ‖rl x m p1‖ + t * ‖rl x m p2‖, ?_⟩
          have e1 : rl x m p1 = ‖rl x m p1‖ • e := by rw [← hm1]; exact norm_smul_unitV (fat_ne x hc hp1)
          have e2 : rl x m p2 = ‖rl x m p2‖ • e := by rw [← hm2]; exact norm_smul_unitV (fat_ne x hc hp2)
          have hrl_r : rl x m r = s • rl x m p1 + t • rl x m p2 := hcomb
          change rl x m r = _
          calc rl x m r = s • rl x m p1 + t • rl x m p2 := hrl_r
            _ = s • (‖rl x m p1‖ • e) + t • (‖rl x m p2‖ • e) := by rw [← e1, ← e2]
            _ = (s * ‖rl x m p1‖ + t * ‖rl x m p2‖) • e := by rw [smul_smul, smul_smul, ← add_smul]
    -- Pick the middle of {i, j, l} along e
    choose T hT using hcol
    have hT_inj : ∀ r1 r2 : Fin k, r1 ≠ r2 → T r1 ≠ T r2 := by
      intro r1 r2 hne hTeq
      have : (x r1).1 - (x r2).1 = 0 := by
        have h1 := hT r1; have h2 := hT r2
        have : (x r1).1 - (x r2).1 = ((x r1).1 - (x m).1) - ((x r2).1 - (x m).1) := by module
        rw [this, h1, h2, hTeq, sub_self]
      exact fat_ne x hc hne this
    have hmid : ∃ a1 b1 c1 : Fin k, T a1 < T b1 ∧ T b1 < T c1 := by
      have h12 := hT_inj i j hij
      have h13 := hT_inj i l hli.symm
      have h23 := hT_inj j l hlj.symm
      rcases lt_or_gt_of_ne h12 with h1 | h1
      · rcases lt_or_gt_of_ne h23 with h2 | h2
        · exact ⟨i, j, l, h1, h2⟩
        · rcases lt_or_gt_of_ne h13 with h3 | h3
          · exact ⟨i, l, j, h3, h2⟩
          · exact ⟨l, i, j, h3, h1⟩
      · rcases lt_or_gt_of_ne h13 with h3 | h3
        · exact ⟨j, i, l, h1, h3⟩
        · rcases lt_or_gt_of_ne h23 with h2 | h2
          · exact ⟨j, l, i, h2, h3⟩
          · exact ⟨l, j, i, h2, h1⟩
    obtain ⟨a1, b1, c1, hab, hbc⟩ := hmid
    obtain ⟨ub, _, hble, r0, hblt⟩ := hbd b1 (hred b1)
    have hdiff : ∀ r, (x r).1 - (x b1).1 = (T r - T b1) • e := by
      intro r
      have : (x r).1 - (x b1).1 = ((x r).1 - (x m).1) - ((x b1).1 - (x m).1) := by module
      rw [this, hT r, hT b1]; module
    have h1 := hble a1; rw [hdiff a1, inner_smul_left] at h1; simp only [RCLike.conj_to_real] at h1
    have h2 := hble c1; rw [hdiff c1, inner_smul_left] at h2; simp only [RCLike.conj_to_real] at h2
    have heu : inner ℝ e ub = 0 := by nlinarith
    rw [hdiff r0, inner_smul_left] at hblt; simp only [RCLike.conj_to_real, heu, mul_zero] at hblt
    exact lt_irrefl 0 hblt
  -- Show 0 < inner ℝ um w
  have hum_w : 0 < inner ℝ um w := by
    rcases eq_or_lt_of_le he_le with he0 | helt
    · -- s_m = 0: e, f ⊥ um, e ≠ f => f = -e
      have hfe : f = -e := by
        rcases eq_or_neg_of_perp hom.unit_u he_unit hf_unit
          (by rw [real_inner_comm]; exact he0)
          (by rw [real_inner_comm]; exact hef_eq.symm.trans he0) with h | h
        · exact absurd h.symm hef_ne
        · exact h
      rw [hfe, inner_neg_left] at hf_w
      have hew0 : inner ℝ e w = 0 := by linarith
      rcases eq_or_neg_of_perp he_unit hom.unit_u hw he0 hew0 with h | h
      · rw [h, real_inner_self_eq_norm_sq, hom.unit_u]; norm_num
      · exfalso
        obtain ⟨d, hd_mem, hd_lt⟩ := hom.neg
        obtain ⟨r, _, _, rfl⟩ := sees_of_dir x m hd_mem
        have hdw : inner ℝ (unitV (rl x m r)) w ≤ 0 := by
          rw [unitV, inner_smul_left]; simp only [RCLike.conj_to_real]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hle_w r)
        rw [h, inner_neg_right] at hdw
        linarith
    · -- s_m > 0: e + f = (2 * inner e um) • um
      obtain ⟨p, hp_unit, hup⟩ := perp_unit um
      have he_eq : e = inner ℝ e um • um + inner ℝ e p • p := by
        have := frPt_eq (o := 0) hom.unit_u hp_unit hup e
        simpa [frPt] using this
      have hf_eq : f = inner ℝ f um • um + inner ℝ f p • p := by
        have := frPt_eq (o := 0) hom.unit_u hp_unit hup f
        simpa [frPt] using this
      have hne_sq : inner ℝ e p ^ 2 = inner ℝ f p ^ 2 := by
        have h1 := bas_norm hom.unit_u hp_unit hup e
        have h2 := bas_norm hom.unit_u hp_unit hup f
        rw [he_unit] at h1; rw [hf_unit, ← hef_eq] at h2; linarith
      have hep_opp : inner ℝ f p = -inner ℝ e p := by
        have : (inner ℝ f p - inner ℝ e p) * (inner ℝ f p + inner ℝ e p) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · exfalso
          apply hef_ne
          rw [he_eq, hf_eq, hef_eq, show inner ℝ f p = inner ℝ e p by linarith]
        · linarith
      have hsum_ef : e + f = (2 * inner ℝ e um) • um := by
        conv_lhs => rw [he_eq, hf_eq, ← hef_eq, hep_opp]
        module
      have hprod : (2 * inner ℝ e um) * inner ℝ um w = inner ℝ e w + inner ℝ f w := by
        have := congrArg (fun v => inner ℝ v w) hsum_ef
        rw [inner_add_left, inner_smul_left] at this
        simp only [RCLike.conj_to_real] at this
        exact this.symm
      by_contra hle0
      push Not at hle0
      have hew0 : inner ℝ e w = 0 := by nlinarith
      have hfw0 : inner ℝ f w = 0 := by nlinarith
      rcases eq_or_neg_of_perp hw he_unit hf_unit
        (by rw [real_inner_comm]; exact hew0)
        (by rw [real_inner_comm]; exact hfw0) with h | h
      · exact hef_ne h.symm
      · rw [h, inner_neg_left] at hef_eq; linarith
  refine ⟨m, ?_⟩
  have h1 : inner ℝ (x a).1 w ≤ inner ℝ (x m).1 w := hm_max a (Finset.mem_univ a)
  have h2 : inner ℝ (y m).1 w = inner ℝ (x m).1 w + disp cm * inner ℝ um w := by
    rw [hym, inner_add_left, inner_smul_left]; simp only [RCLike.conj_to_real]
  have hdp : 0 < disp cm := by linarith [disp_ge cm]
  nlinarith

/-- A convex combination of two negative reals is negative. -/
private lemma neg_of_convex {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (ha : a < 0) (hb : b < 0) : s * a + t * b < 0 := by
  rcases eq_or_lt_of_le hs with rfl | hs' <;> nlinarith

/-- Case 1 of `sight_step`: `i` and `j` lie on the same closed side of the chord `i' j'`. -/
private lemma sight_same_side {k : ℕ} {x y : LConf k} (hc : FatConfig (pos x)) (hbd : RedHull x)
    (hred : ∀ i, (x i).2 = 1) (hy : ∀ i, y i ∈ (gview x i).Moves) (hstrict : Strict y)
    {i j : Fin k} (hij : i ≠ j) {e n : P} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0)
    (hje : (y j).1 - (y i).1 = ‖(y j).1 - (y i).1‖ • e)
    (hYi : 0 ≤ inner ℝ ((x i).1 - (y i).1) n) (hYj : 0 ≤ inner ℝ ((x j).1 - (y i).1) n) :
    SeesFatBoundary (pos y) i j := by
  set o := (y i).1
  set D := ‖(y j).1 - o‖
  have hD : 2 ≤ D := by
    have := dist_move_seg hc hred hy hij.symm (right_mem_segment ℝ (x i).1 (y i).1)
    rwa [dist_eq_norm] at this
  have hDpos : 0 < D := by linarith
  obtain ⟨hm1, hm2, hm3⟩ := path_mono hc hbd hred hy hij
  set Xi := inner ℝ ((x i).1 - o) e
  set Yi := inner ℝ ((x i).1 - o) n
  set Xj := inner ℝ ((x j).1 - o) e
  set Yj := inner ℝ ((x j).1 - o) n
  have hXi0 : 0 ≤ Xi := by
    rw [hje, inner_smul_right] at hm1; nlinarith
  have hXjD : Xj ≤ D := by
    have hdec : (y j).1 - (x j).1 = ((y j).1 - o) - ((x j).1 - o) := by module
    rw [hdec, hje, inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he] at hm2
    simp only [RCLike.conj_to_real] at hm2
    nlinarith
  have hXij : Xi < Xj := by
    have hpos : 0 < ‖(x j).1 - (x i).1‖ ^ 2 := by
      have := fat_ne x hc hij.symm
      positivity
    have hdec : (x j).1 - (x i).1 = ((x j).1 - o) - ((x i).1 - o) := by module
    have h3 : inner ℝ ((x j).1 - (x i).1) e = Xj - Xi := by rw [hdec, inner_sub_left]
    rw [hje, inner_smul_right, h3] at hm3
    nlinarith
  -- Key property: every robot l ≠ i, j with 0 ≤ X(l') ≤ D and Y(l') ≥ 0 has Y(l') ≥ 2
  have hhigh : ∀ l : Fin k, l ≠ i → l ≠ j →
      0 ≤ inner ℝ ((y l).1 - o) e → inner ℝ ((y l).1 - o) e ≤ D →
      0 ≤ inner ℝ ((y l).1 - o) n → 2 ≤ inner ℝ ((y l).1 - o) n := by
    intro l hli hlj hXl0 hXlD hYl0
    set Xl := inner ℝ ((y l).1 - o) e
    set Yl := inner ℝ ((y l).1 - o) n
    -- Pick p on [i',i] ∪ [i,j] ∪ [j,j'] with X(p) = Xl, Y(p) ≥ 0, dist(l', p) ≥ 2, and p in conv{i',i,j,j'}
    have hp_ex : ∃ p : P, inner ℝ (p - o) e = Xl ∧ 0 ≤ inner ℝ (p - o) n ∧ 2 ≤ dist (y l).1 p ∧
        (p ∈ segment ℝ o (x i).1 ∨ p ∈ segment ℝ (x i).1 (x j).1 ∨ p ∈ segment ℝ (x j).1 (y j).1) := by
      by_cases h1 : Xl ≤ Xi
      · by_cases hXi_eq : Xi = 0
        · refine ⟨(x i).1, by linarith, hYi,
            dist_move_seg hc hred hy hli (left_mem_segment ℝ (x i).1 (y i).1),
            Or.inl (right_mem_segment ℝ o (x i).1)⟩
        · have hXipos : 0 < Xi := lt_of_le_of_ne hXi0 (Ne.symm hXi_eq)
          set t := Xl / Xi
          have ht0 : 0 ≤ t := div_nonneg hXl0 hXipos.le
          have ht1 : t ≤ 1 := (div_le_one hXipos).mpr h1
          refine ⟨(1 - t) • o + t • (x i).1, ?_, ?_, ?_, Or.inl ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩⟩
          · have hdec : (1 - t) • o + t • (x i).1 - o = t • ((x i).1 - o) := by module
            rw [hdec, inner_smul_left]; simp only [RCLike.conj_to_real]
            change t * Xi = Xl; simp only [t]; field_simp [hXipos.ne']
          · have hdec : (1 - t) • o + t • (x i).1 - o = t • ((x i).1 - o) := by module
            rw [hdec, inner_smul_left]; simp only [RCLike.conj_to_real]; exact mul_nonneg ht0 hYi
          · exact dist_move_seg hc hred hy hli ⟨t, 1 - t, ht0, by linarith, by ring, by module⟩
      · by_cases h2 : Xl ≤ Xj
        · set t := (Xl - Xi) / (Xj - Xi)
          have hden : 0 < Xj - Xi := by linarith
          have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
          have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
          refine ⟨(1 - t) • (x i).1 + t • (x j).1, ?_, ?_, ?_,
            Or.inr (Or.inl ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩)⟩
          · have hdec : (1 - t) • (x i).1 + t • (x j).1 - o =
                (1 - t) • ((x i).1 - o) + t • ((x j).1 - o) := by module
            rw [hdec, inner_add_left, inner_smul_left, inner_smul_left]
            simp only [RCLike.conj_to_real]
            change (1 - t) * Xi + t * Xj = Xl; simp only [t]; field_simp [hden.ne']; ring
          · have hdec : (1 - t) • (x i).1 + t • (x j).1 - o =
                (1 - t) • ((x i).1 - o) + t • ((x j).1 - o) := by module
            rw [hdec, inner_add_left, inner_smul_left, inner_smul_left]
            simp only [RCLike.conj_to_real]; nlinarith
          · exact dist_old_seg hc hbd hred hy l i j ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
        · have hden : 0 < D - Xj := by linarith
          set t := (Xl - Xj) / (D - Xj)
          have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
          have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
          have hye_j : inner ℝ ((y j).1 - o) e = D := by
            rw [hje, inner_smul_left, real_inner_self_eq_norm_sq, he]; simp
          have hyn_j : inner ℝ ((y j).1 - o) n = 0 := by
            rw [hje, inner_smul_left, hen]; simp
          refine ⟨(1 - t) • (x j).1 + t • (y j).1, ?_, ?_, ?_,
            Or.inr (Or.inr ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩)⟩
          · have hdec : (1 - t) • (x j).1 + t • (y j).1 - o =
                (1 - t) • ((x j).1 - o) + t • ((y j).1 - o) := by module
            rw [hdec, inner_add_left, inner_smul_left, inner_smul_left, hye_j]
            simp only [RCLike.conj_to_real]
            change (1 - t) * Xj + t * D = Xl; simp only [t]; field_simp [hden.ne']; ring
          · have hdec : (1 - t) • (x j).1 + t • (y j).1 - o =
                (1 - t) • ((x j).1 - o) + t • ((y j).1 - o) := by module
            rw [hdec, inner_add_left, inner_smul_left, inner_smul_left, hyn_j]
            simp only [RCLike.conj_to_real]; nlinarith
          · exact dist_move_seg hc hred hy hlj ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    obtain ⟨p, hpX, hpY0, hpdist, hpseg⟩ := hp_ex
    -- Show Yl > Y(p), because if 0 ≤ Yl ≤ Y(p) then l' is in conv{i',i,j,j'}, contradicting Strict y
    have hYl_gt : inner ℝ (p - o) n < Yl := by
      by_contra hle_p
      push Not at hle_p
      obtain ⟨w0, hw0⟩ := hstrict l
      have hw0_ne : w0 ≠ 0 := by
        intro h0; have := hw0 i hli.symm; rw [h0, inner_zero_right] at this; exact lt_irrefl 0 this
      set w := unitV w0
      have hw_unit : ‖w‖ = 1 := sf_unitV_norm hw0_ne
      have hw_y : ∀ r, r ≠ l → inner ℝ ((y r).1 - (y l).1) w < 0 := by
        intro r hrl
        simp only [w, unitV, inner_smul_right]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hw0_ne)) (hw0 r hrl)
      have hw_yle : ∀ r, inner ℝ (y r).1 w ≤ inner ℝ (y l).1 w := by
        intro r
        by_cases hrl : r = l
        · subst hrl; exact le_rfl
        · have := hw_y r hrl; rw [inner_sub_left] at this; linarith
      have hw_x : ∀ a, inner ℝ ((x a).1 - (y l).1) w < 0 := by
        intro a
        obtain ⟨m, hm⟩ := hull_expand_strict hc hbd hred hy hij hli hlj hw_unit a
        rw [inner_sub_left]; linarith [hw_yle m]
      have hw_p : inner ℝ (p - (y l).1) w < 0 := by
        rcases hpseg with ⟨s, t, hs, ht, hst, rfl⟩ | ⟨s, t, hs, ht, hst, rfl⟩ | ⟨s, t, hs, ht, hst, rfl⟩
        · have hdec : s • o + t • (x i).1 - (y l).1 = s • (o - (y l).1) + t • ((x i).1 - (y l).1) := by
            have : (y l).1 = (s + t) • (y l).1 := by rw [hst, one_smul]
            conv_lhs => rw [this]
            module
          rw [hdec, inner_add_left, inner_smul_left, inner_smul_left]; simp only [RCLike.conj_to_real]
          exact neg_of_convex hs ht hst (hw_y i hli.symm) (hw_x i)
        · have hdec : s • (x i).1 + t • (x j).1 - (y l).1 =
              s • ((x i).1 - (y l).1) + t • ((x j).1 - (y l).1) := by
            have : (y l).1 = (s + t) • (y l).1 := by rw [hst, one_smul]
            conv_lhs => rw [this]
            module
          rw [hdec, inner_add_left, inner_smul_left, inner_smul_left]; simp only [RCLike.conj_to_real]
          exact neg_of_convex hs ht hst (hw_x i) (hw_x j)
        · have hdec : s • (x j).1 + t • (y j).1 - (y l).1 =
              s • ((x j).1 - (y l).1) + t • ((y j).1 - (y l).1) := by
            have : (y l).1 = (s + t) • (y l).1 := by rw [hst, one_smul]
            conv_lhs => rw [this]
            module
          rw [hdec, inner_add_left, inner_smul_left, inner_smul_left]; simp only [RCLike.conj_to_real]
          exact neg_of_convex hs ht hst (hw_x j) (hw_y j hlj.symm)
      -- q = o + Xl • e ∈ segment o (y j).1
      set q := frPt o e n Xl 0
      have hq_seg : q = (1 - Xl / D) • o + (Xl / D) • (y j).1 := by
        have h1 : (y j).1 = o + D • e := by rw [← hje]; module
        simp only [q, frPt, zero_smul, add_zero]
        rw [h1, smul_add, smul_smul]
        have : Xl / D * D = Xl := div_mul_cancel₀ Xl hDpos.ne'
        rw [this]; module
      have hw_q : inner ℝ (q - (y l).1) w < 0 := by
        rw [hq_seg]
        set s := Xl / D
        have hs0 : 0 ≤ s := div_nonneg hXl0 hDpos.le
        have hs1 : s ≤ 1 := (div_le_one hDpos).mpr hXlD
        have hdec : (1 - s) • o + s • (y j).1 - (y l).1 =
            (1 - s) • (o - (y l).1) + s • ((y j).1 - (y l).1) := by module
        rw [hdec, inner_add_left, inner_smul_left, inner_smul_left]; simp only [RCLike.conj_to_real]
        exact neg_of_convex (by linarith) hs0 (by ring) (hw_y i hli.symm) (hw_y j hlj.symm)
      -- (y l).1 is on segment q p
      have hyl_eq : (y l).1 = frPt o e n Xl Yl := frPt_eq he hn hen (y l).1
      have hp_eq : p = frPt o e n Xl (inner ℝ (p - o) n) := by
        rw [← hpX]; exact frPt_eq he hn hen p
      by_cases hpY_eq : inner ℝ (p - o) n = 0
      · have hyl_q : (y l).1 = q := by
          rw [hyl_eq]; simp only [q]; congr 1; linarith
        rw [← hyl_q, sub_self, inner_zero_left] at hw_q; exact lt_irrefl 0 hw_q
      · have hpY_pos : 0 < inner ℝ (p - o) n := lt_of_le_of_ne hpY0 (Ne.symm hpY_eq)
        set τ := Yl / inner ℝ (p - o) n
        have hτ0 : 0 ≤ τ := div_nonneg hYl0 hpY_pos.le
        have hτ1 : τ ≤ 1 := (div_le_one hpY_pos).mpr hle_p
        have hyl_comb : (y l).1 = (1 - τ) • q + τ • p := by
          rw [hyl_eq, hp_eq]; simp only [q, frPt, zero_smul, add_zero]
          have hmul : τ * inner ℝ (p - o) n = Yl := div_mul_cancel₀ Yl hpY_pos.ne'
          calc o + Xl • e + Yl • n
              = o + Xl • e + (τ * inner ℝ (p - o) n) • n := by rw [hmul]
            _ = (1 - τ) • (o + Xl • e) + τ • (o + Xl • e + inner ℝ (p - o) n • n) := by module
        have hzero : (1 - τ) * inner ℝ (q - (y l).1) w + τ * inner ℝ (p - (y l).1) w = 0 := by
          have : (1 - τ) • (q - (y l).1) + τ • (p - (y l).1) = 0 := by
            have : (1 - τ) • (q - (y l).1) + τ • (p - (y l).1) = ((1 - τ) • q + τ • p) - (y l).1 := by module
            rw [this, ← hyl_comb, sub_self]
          have h := congrArg (fun v => inner ℝ v w) this
          rw [inner_add_left, inner_smul_left, inner_smul_left, inner_zero_left] at h
          simp only [RCLike.conj_to_real] at h
          exact h
        have hneg := neg_of_convex (s := 1 - τ) (t := τ) (by linarith only [hτ1]) hτ0 (by ring) hw_q hw_p
        linarith only [hzero, hneg]
    have hdsq := frPt_dist_sq (o := o) he hn hen (y l).1 p
    change dist (y l).1 p ^ 2 = (Xl - inner ℝ (p - o) e) ^ 2 + (Yl - inner ℝ (p - o) n) ^ 2 at hdsq
    have h4 : 4 ≤ (Yl - inner ℝ (p - o) n) ^ 2 := by
      nlinarith only [hpdist, hdsq, hpX, dist_nonneg (x := (y l).1) (y := p)]
    nlinarith only [h4, hYl_gt, hpY0]
  -- Choose ε ∈ (0, 1) smaller than -Y(l') for all l ≠ i, j with Y(l') < 0
  have heps : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ l : Fin k, l ≠ i → l ≠ j → inner ℝ ((y l).1 - o) n < 0 → ε < -inner ℝ ((y l).1 - o) n := by
    classical
    set S := Finset.univ.filter (fun l : Fin k => l ≠ i ∧ l ≠ j ∧ inner ℝ ((y l).1 - o) n < 0)
    by_cases hne : S.Nonempty
    · obtain ⟨l0, hl0, hl0_min⟩ := Finset.exists_min_image S (fun l => -inner ℝ ((y l).1 - o) n) hne
      have hl0_neg : 0 < -inner ℝ ((y l0).1 - o) n := by linarith [(Finset.mem_filter.mp hl0).2.2.2]
      refine ⟨min (1 / 2) ((-inner ℝ ((y l0).1 - o) n) / 2), lt_min (by norm_num) (by linarith),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun l hli hlj hlt => ?_⟩
      have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hli, hlj, hlt⟩
      have hle := hl0_min l hlS
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · refine ⟨1 / 2, by norm_num, by norm_num, fun l hli hlj hlt => ?_⟩
      exact absurd ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hli, hlj, hlt⟩⟩ hne
  obtain ⟨ε, hε0, hε1, hε⟩ := heps
  set h := 1 - ε
  have hh0 : 0 < h := by linarith
  have hh1 : h < 1 := by linarith
  set w := Real.sqrt (1 - h ^ 2)
  have hw_sq : w ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith)
  have hw0 : 0 < w := Real.sqrt_pos.mpr (by nlinarith)
  set p := frPt o e n w h
  set q := frPt o e n (D - w) h
  refine ⟨p, ?_, q, ?_, fun l hli hlj => ?_⟩
  · rw [Metric.mem_sphere]
    change dist p o = 1
    have hsq := frPt_dist_sq (o := o) he hn hen p o
    rw [frPt_inner_e he hen, frPt_inner_n hn hen, sub_self, inner_zero_left, inner_zero_left,
      sub_zero, sub_zero] at hsq
    have h1 : dist p o ^ 2 = 1 := by linarith only [hsq, hw_sq]
    nlinarith only [h1, dist_nonneg (x := p) (y := o)]
  · rw [Metric.mem_sphere]
    change dist q (y j).1 = 1
    have hsq := frPt_dist_sq (o := o) he hn hen q (y j).1
    have hye : inner ℝ ((y j).1 - o) e = D := by
      rw [hje, inner_smul_left, real_inner_self_eq_norm_sq, he]; simp [D, o]
    have hyn : inner ℝ ((y j).1 - o) n = 0 := by
      rw [hje, inner_smul_left, hen]; simp
    rw [frPt_inner_e he hen, frPt_inner_n hn hen, hye, hyn] at hsq
    have h1 : dist q (y j).1 ^ 2 = 1 := by nlinarith only [hsq, hw_sq]
    nlinarith only [h1, dist_nonneg (x := q) (y := (y j).1)]
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz_seg, hz_ball⟩
    rw [Metric.mem_closedBall] at hz_ball
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
    set τ := a * w + b * (D - w)
    have hz_eq : a • p + b • q = frPt o e n τ h := by
      simp only [p, q, frPt, τ]
      have h1 : o = (a + b) • o := by rw [hab, one_smul]
      have h2 : h • n = (a + b) • (h • n) := by rw [hab, one_smul]
      conv_rhs => rw [h1, h2]
      module
    have hτ_lo : w ≤ τ := by
      have hw1 : w ≤ 1 := by nlinarith only [hw_sq, hh0, hw0]
      nlinarith only [ha, hb, hab, hD, hw1]
    have hτ_hi : τ ≤ D - w := by
      have hw1 : w ≤ 1 := by nlinarith only [hw_sq, hh0, hw0]
      nlinarith only [ha, hb, hab, hD, hw1]
    set Xl := inner ℝ ((y l).1 - o) e
    set Yl := inner ℝ ((y l).1 - o) n
    have hdsq : dist (a • p + b • q) (y l).1 ^ 2 = (τ - Xl) ^ 2 + (h - Yl) ^ 2 := by
      rw [hz_eq, frPt_dist_sq he hn hen, frPt_inner_e he hen, frPt_inner_n hn hen]
    have hgt : 1 < (τ - Xl) ^ 2 + (h - Yl) ^ 2 := by
      by_cases hlo : Xl < 0
      · have hdist_i : 4 ≤ Xl ^ 2 + Yl ^ 2 := by
          have hd := dist_move_seg hc hred hy hli (right_mem_segment ℝ (x i).1 (y i).1)
          have hsq := frPt_dist_sq (o := o) he hn hen (y l).1 o
          rw [sub_self, inner_zero_left, inner_zero_left, sub_zero, sub_zero] at hsq
          nlinarith only [hd, hsq, dist_nonneg (x := (y l).1) (y := o)]
        have hstep : (w - Xl) ^ 2 ≤ (τ - Xl) ^ 2 := by nlinarith only [hτ_lo, hw0, hlo]
        have hYl_le : 2 * h * Yl < Xl ^ 2 + Yl ^ 2 := by
          nlinarith only [hdist_i, hh0, hh1, sq_nonneg (Yl - 2)]
        nlinarith only [hstep, hYl_le, hw_sq, hw0, hlo]
      · by_cases hhi : D < Xl
        · have hdist_j : 4 ≤ (Xl - D) ^ 2 + Yl ^ 2 := by
            have hd := dist_move_seg hc hred hy hlj (right_mem_segment ℝ (x j).1 (y j).1)
            have hsq := frPt_dist_sq (o := o) he hn hen (y l).1 (y j).1
            have hye : inner ℝ ((y j).1 - o) e = D := by
              rw [hje, inner_smul_left, real_inner_self_eq_norm_sq, he]; simp
            have hyn : inner ℝ ((y j).1 - o) n = 0 := by
              rw [hje, inner_smul_left, hen]; simp
            rw [hye, hyn, sub_zero] at hsq
            nlinarith only [hd, hsq, dist_nonneg (x := (y l).1) (y := (y j).1)]
          have hstep : ((D - w) - Xl) ^ 2 ≤ (τ - Xl) ^ 2 := by nlinarith only [hτ_hi, hw0, hhi]
          have hYl_le : 2 * h * Yl < (Xl - D) ^ 2 + Yl ^ 2 := by
            nlinarith only [hdist_j, hh0, hh1, sq_nonneg (Yl - 2)]
          nlinarith only [hstep, hYl_le, hw_sq, hw0, hhi]
        · push Not at hlo hhi
          have hh_def : h = 1 - ε := rfl
          by_cases hY0 : 0 ≤ Yl
          · have hY2 := hhigh l hli hlj hlo hhi hY0
            nlinarith only [hY2, hε0, hh_def, sq_nonneg (τ - Xl)]
          · push Not at hY0
            have hYeps : ε < -Yl := hε l hli hlj hY0
            nlinarith only [hYeps, hε0, hh_def, sq_nonneg (τ - Xl)]
    change dist (a • p + b • q) (y l).1 ≤ 1 at hz_ball
    nlinarith only [hgt, hdsq, hz_ball, dist_nonneg (x := a • p + b • q) (y := (y l).1)]

/-- Range 3 of `no_robot_in_tri`: a barycentric point `y l = a • o + b • T + c • y j` with
`s(y l) > R` lies strictly within distance 2 of `segment ℝ (x j).1 (y j).1`. -/
private lemma tri_range3_false {k : ℕ} {x y : LConf k} (hc : FatConfig (pos x))
    (hred : ∀ i, (x i).2 = 1) (hy : ∀ i, y i ∈ (gview x i).Moves) {i j l : Fin k}
    (hlj : l ≠ j) {uij nij T : P} {a b c R : ℝ}
    (huij_unit : ‖uij‖ = 1) (hnij_unit : ‖nij‖ = 1) (huijnij : inner ℝ uij nij = 0)
    (hRpos : 0 < R)
    (hjs : inner ℝ ((x j).1 - (x i).1) uij = R) (hperp_ij : inner ℝ ((x j).1 - (x i).1) nij = 0)
    (hy_i' : -2 ≤ inner ℝ ((y i).1 - (x i).1) nij ∧ inner ℝ ((y i).1 - (x i).1) nij < 0)
    (hy_j' : 0 < inner ℝ ((y j).1 - (x i).1) nij ∧ inner ℝ ((y j).1 - (x i).1) nij ≤ 2)
    (hy_T : -2 < inner ℝ (T - (x i).1) nij ∧ inner ℝ (T - (x i).1) nij < 2)
    (hs_i' : inner ℝ ((y i).1 - (x i).1) uij ≤ 0)
    (hTj : ‖T - (y j).1‖ = 2)
    (ha_pos : 0 < a) (hb_nn : 0 ≤ b) (hc_nn : 0 ≤ c) (habc : a + b + c = 1) (hbc_pos : 0 < b + c)
    (hyl_bary : (y l).1 = a • (y i).1 + b • T + c • (y j).1)
    (hcase2 : R < inner ℝ ((y l).1 - (x i).1) uij) : False := by
  set o := (y i).1
  set sl := inner ℝ ((y l).1 - (x i).1) uij
  set p1 := (b / (b + c)) • T + (c / (b + c)) • (y j).1
  have hyl_p1 : (y l).1 = a • o + (1 - a) • p1 := by
    have h1 : 1 - a = b + c := by linarith only [habc]
    rw [hyl_bary, h1]; simp only [p1, o]
    have hb' : (b + c) * (b / (b + c)) = b := mul_div_cancel₀ b hbc_pos.ne'
    have hc' : (b + c) * (c / (b + c)) = c := mul_div_cancel₀ c hbc_pos.ne'
    calc a • (y i).1 + b • T + c • (y j).1
        = a • (y i).1 + ((b + c) * (b / (b + c))) • T + ((b + c) * (c / (b + c))) • (y j).1 := by
            rw [hb', hc']
      _ = a • (y i).1 + (b + c) • ((b / (b + c)) • T + (c / (b + c)) • (y j).1) := by module
  set sp1 := inner ℝ (p1 - (x i).1) uij
  set yp1 := inner ℝ (p1 - (x i).1) nij
  have hsl_p1 : sl = a * inner ℝ (o - (x i).1) uij + (1 - a) * sp1 := by
    have hdec : (y l).1 - (x i).1 = a • (o - (x i).1) + (1 - a) • (p1 - (x i).1) := by
      rw [hyl_p1]; module
    simp only [sl, sp1]; rw [hdec, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
  have ha_lt1 : a < 1 := by linarith only [habc, hbc_pos]
  have hsp1_gt : R < sp1 := by nlinarith only [hsl_p1, hs_i', ha_pos, ha_lt1, hcase2, hRpos]
  have hsp1_gt_sl : sl < sp1 := by nlinarith only [hsl_p1, hs_i', ha_pos, ha_lt1, hcase2, hRpos]
  have hden : 0 < sp1 - inner ℝ (o - (x i).1) uij := by linarith only [hs_i', hsp1_gt, hRpos]
  set α := (sp1 - R) / (sp1 - inner ℝ (o - (x i).1) uij)
  have hα0 : 0 < α := div_pos (by linarith only [hsp1_gt]) hden
  have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith only [hs_i', hRpos])
  set P0 := α • o + (1 - α) • p1
  have hP0_s : inner ℝ (P0 - (x i).1) uij = R := by
    have hdec : P0 - (x i).1 = α • (o - (x i).1) + (1 - α) • (p1 - (x i).1) := by
      simp only [P0]; module
    rw [hdec, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    change α * inner ℝ (o - (x i).1) uij + (1 - α) * sp1 = R
    simp only [α]; field_simp [hden.ne']; ring
  have hyp1_bounds : -2 < yp1 ∧ yp1 ≤ 2 := by
    have hsum1 : b / (b + c) + c / (b + c) = 1 := by field_simp [hbc_pos.ne']
    have hdec : p1 - (x i).1 = (b / (b + c)) • (T - (x i).1) + (c / (b + c)) • ((y j).1 - (x i).1) := by
      simp only [p1]
      calc (b / (b + c)) • T + (c / (b + c)) • (y j).1 - (x i).1
          = (b / (b + c)) • (T - (x i).1) + (c / (b + c)) • ((y j).1 - (x i).1) +
            (b / (b + c) + c / (b + c) - 1) • (x i).1 := by module
        _ = (b / (b + c)) • (T - (x i).1) + (c / (b + c)) • ((y j).1 - (x i).1) := by
            rw [hsum1]; module
    simp only [yp1]; rw [hdec, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have hb1 : 0 ≤ b / (b + c) := div_nonneg hb_nn hbc_pos.le
    have hc1 : 0 ≤ c / (b + c) := div_nonneg hc_nn hbc_pos.le
    refine ⟨?_, by nlinarith only [hb1, hc1, hsum1, hy_T.2, hy_j'.2]⟩
    rcases eq_or_lt_of_le hb1 with hb0 | hb_pos
    · rw [← hb0] at hsum1 ⊢; nlinarith only [hsum1, hy_j'.1]
    · nlinarith only [hb_pos, hc1, hsum1, hy_T.1, hy_j'.1]
  have hP0_y : -2 < inner ℝ (P0 - (x i).1) nij ∧ inner ℝ (P0 - (x i).1) nij < 2 := by
    have hdec : P0 - (x i).1 = α • (o - (x i).1) + (1 - α) • (p1 - (x i).1) := by
      simp only [P0]; module
    rw [hdec, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    change -2 < α * inner ℝ (o - (x i).1) nij + (1 - α) * yp1 ∧
      α * inner ℝ (o - (x i).1) nij + (1 - α) * yp1 < 2
    exact ⟨by nlinarith only [hα0, hα1, hy_i'.1, hyp1_bounds.1],
           by nlinarith only [hα0, hα1, hy_i'.2, hyp1_bounds.2]⟩
  have hP0_dist : ‖P0 - (x j).1‖ < 2 := by
    have hsq := frPt_dist_sq (o := (x i).1) huij_unit hnij_unit huijnij P0 (x j).1
    rw [dist_eq_norm, hP0_s, hjs, hperp_ij, sub_self, zero_pow two_ne_zero, zero_add, sub_zero] at hsq
    nlinarith only [hsq, hP0_y.1, hP0_y.2, norm_nonneg (P0 - (x j).1)]
  have hp1_dist : ‖p1 - (y j).1‖ ≤ 2 := by
    have hsum1 : b / (b + c) + c / (b + c) = 1 := by field_simp [hbc_pos.ne']
    have hdec : p1 - (y j).1 = (b / (b + c)) • (T - (y j).1) := by
      simp only [p1]
      calc (b / (b + c)) • T + (c / (b + c)) • (y j).1 - (y j).1
          = (b / (b + c)) • (T - (y j).1) + (b / (b + c) + c / (b + c) - 1) • (y j).1 := by module
        _ = (b / (b + c)) • (T - (y j).1) := by rw [hsum1]; module
    rw [hdec, norm_smul, Real.norm_of_nonneg (div_nonneg hb_nn hbc_pos.le), hTj]
    have hle1 : b / (b + c) ≤ 1 := (div_le_one hbc_pos).mpr (by linarith only [hc_nn])
    linarith only [hle1]
  set τ := (sl - R) / (sp1 - R)
  have hτ0 : 0 < τ := div_pos (by linarith only [hcase2]) (by linarith only [hsp1_gt])
  have hτ1 : τ < 1 := (div_lt_one (by linarith only [hsp1_gt])).mpr (by linarith only [hsp1_gt_sl])
  have hyl_τ : (y l).1 = (1 - τ) • P0 + τ • p1 := by
    have ha_eq : (1 - τ) * α = a := by
      simp only [τ, α]
      have h1 : sp1 - R ≠ 0 := by linarith only [hsp1_gt]
      have h2 : sp1 - inner ℝ (o - (x i).1) uij ≠ 0 := hden.ne'
      field_simp [h1, h2]
      linarith only [hsl_p1]
    calc (y l).1 = a • o + (1 - a) • p1 := hyl_p1
      _ = ((1 - τ) * α) • o + (1 - (1 - τ) * α) • p1 := by rw [ha_eq]
      _ = (1 - τ) • (α • o + (1 - α) • p1) + τ • p1 := by module
  set q := (1 - τ) • (x j).1 + τ • (y j).1
  have hq_seg : q ∈ segment ℝ (x j).1 (y j).1 :=
    ⟨1 - τ, τ, by linarith only [hτ1], hτ0.le, by ring, rfl⟩
  have hd := dist_move_seg hc hred hy hlj hq_seg
  rw [dist_eq_norm] at hd
  have hlt2 : ‖(y l).1 - q‖ < 2 := by
    have hdec : (y l).1 - q = (1 - τ) • (P0 - (x j).1) + τ • (p1 - (y j).1) := by
      rw [hyl_τ]; simp only [q]; module
    rw [hdec]
    calc ‖(1 - τ) • (P0 - (x j).1) + τ • (p1 - (y j).1)‖
        ≤ ‖(1 - τ) • (P0 - (x j).1)‖ + ‖τ • (p1 - (y j).1)‖ := norm_add_le _ _
      _ = (1 - τ) * ‖P0 - (x j).1‖ + τ * ‖p1 - (y j).1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hτ1]),
            Real.norm_of_nonneg hτ0.le]
      _ < (1 - τ) * 2 + τ * 2 := by nlinarith only [hτ0, hτ1, hP0_dist, hp1_dist]
      _ = 2 := by ring
  linarith only [hd, hlt2]

/-- Ranges 1–3 of `no_robot_in_tri` once the barycentric representation in `Δ(o, T, y j)` and the
`(uij, nij)` frame bounds are established. -/
private lemma tri_bary_false {k : ℕ} {x y : LConf k} (hc : FatConfig (pos x)) (hbd : RedHull x)
    (hred : ∀ i, (x i).2 = 1) (hy : ∀ i, y i ∈ (gview x i).Moves) {i j l : Fin k}
    (hli : l ≠ i) (hlj : l ≠ j) {n uij nij T : P} {a b c R : ℝ}
    (huij_unit : ‖uij‖ = 1) (hnij_unit : ‖nij‖ = 1) (huijnij : inner ℝ uij nij = 0)
    (hRpos : 0 < R)
    (hjs : inner ℝ ((x j).1 - (x i).1) uij = R) (hperp_ij : inner ℝ ((x j).1 - (x i).1) nij = 0)
    (huij_n_neg : inner ℝ uij n < 0) (hnij_n_pos : 0 < inner ℝ nij n)
    (hYi : 0 < inner ℝ ((x i).1 - (y i).1) n) (hY0 : inner ℝ ((y l).1 - (y i).1) n ≤ 0)
    (hy_i' : -2 ≤ inner ℝ ((y i).1 - (x i).1) nij ∧ inner ℝ ((y i).1 - (x i).1) nij < 0)
    (hy_j' : 0 < inner ℝ ((y j).1 - (x i).1) nij ∧ inner ℝ ((y j).1 - (x i).1) nij ≤ 2)
    (hy_T : -2 < inner ℝ (T - (x i).1) nij ∧ inner ℝ (T - (x i).1) nij < 2)
    (hs_i' : inner ℝ ((y i).1 - (x i).1) uij ≤ 0)
    (hs_j' : R ≤ inner ℝ ((y j).1 - (x i).1) uij)
    (hs_T : inner ℝ ((y i).1 - (x i).1) uij < inner ℝ (T - (x i).1) uij)
    (hTj : ‖T - (y j).1‖ = 2)
    (ha_pos : 0 < a) (hb_nn : 0 ≤ b) (hc_nn : 0 ≤ c) (habc : a + b + c = 1) (hbc_pos : 0 < b + c)
    (hyl_bary : (y l).1 = a • (y i).1 + b • T + c • (y j).1) : False := by
  set o := (y i).1
  set sl := inner ℝ ((y l).1 - (x i).1) uij
  set yl := inner ℝ ((y l).1 - (x i).1) nij
  have hdec_bary : (y l).1 - (x i).1 =
      a • (o - (x i).1) + b • (T - (x i).1) + c • ((y j).1 - (x i).1) := by
    calc (y l).1 - (x i).1
        = a • o + b • T + c • (y j).1 - (x i).1 := by rw [hyl_bary]
      _ = a • (o - (x i).1) + b • (T - (x i).1) + c • ((y j).1 - (x i).1) +
          (a + b + c - 1) • (x i).1 := by module
      _ = a • (o - (x i).1) + b • (T - (x i).1) + c • ((y j).1 - (x i).1) := by rw [habc]; module
  have hsl_eq : sl = a * inner ℝ (o - (x i).1) uij + b * inner ℝ (T - (x i).1) uij +
      c * inner ℝ ((y j).1 - (x i).1) uij := by
    simp only [sl]; rw [hdec_bary, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left]; simp only [RCLike.conj_to_real]
  have hyl_eq : yl = a * inner ℝ (o - (x i).1) nij + b * inner ℝ (T - (x i).1) nij +
      c * inner ℝ ((y j).1 - (x i).1) nij := by
    simp only [yl]; rw [hdec_bary, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left]; simp only [RCLike.conj_to_real]
  have hyl_gt : -2 < yl := by
    have h1 : -2 * a ≤ a * inner ℝ (o - (x i).1) nij := by
      have := mul_le_mul_of_nonneg_left hy_i'.1 ha_pos.le; linarith only [this]
    have h2 : -2 * (b + c) < b * inner ℝ (T - (x i).1) nij + c * inner ℝ ((y j).1 - (x i).1) nij := by
      rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
      · have hc_pos : 0 < c := by linarith only [hb0, hbc_pos]
        have hcj : -2 * c < c * inner ℝ ((y j).1 - (x i).1) nij := by
          have := mul_lt_mul_of_pos_left (by linarith only [hy_j'.1] : -2 < inner ℝ ((y j).1 - (x i).1) nij) hc_pos
          linarith only [this]
        have hbT : b * inner ℝ (T - (x i).1) nij = 0 := by rw [← hb0, zero_mul]
        linarith only [hb0, hcj, hbT]
      · have hbT : -2 * b < b * inner ℝ (T - (x i).1) nij := by
          have := mul_lt_mul_of_pos_left hy_T.1 hb_pos; linarith only [this]
        have hcj : -2 * c ≤ c * inner ℝ ((y j).1 - (x i).1) nij := by
          have := mul_le_mul_of_nonneg_left (by linarith only [hy_j'.1] : -2 ≤ inner ℝ ((y j).1 - (x i).1) nij) hc_nn
          linarith only [this]
        linarith only [hbT, hcj]
    linarith only [hyl_eq, habc, h1, h2]
  have hyl_lt : yl < 2 := by
    have h1 : a * inner ℝ (o - (x i).1) nij < 2 * a := by
      have := mul_lt_mul_of_pos_left (by linarith only [hy_i'.2] : inner ℝ (o - (x i).1) nij < 2) ha_pos
      linarith only [this]
    have h2 : b * inner ℝ (T - (x i).1) nij + c * inner ℝ ((y j).1 - (x i).1) nij ≤ 2 * (b + c) := by
      have hbT := mul_le_mul_of_nonneg_left hy_T.2.le hb_nn
      have hcj := mul_le_mul_of_nonneg_left hy_j'.2 hc_nn
      linarith only [hbT, hcj]
    linarith only [hyl_eq, habc, h1, h2]
  have hsl_ge : inner ℝ (o - (x i).1) uij ≤ sl := by
    have h1 : b * inner ℝ (o - (x i).1) uij ≤ b * inner ℝ (T - (x i).1) uij :=
      mul_le_mul_of_nonneg_left hs_T.le hb_nn
    have h2 : c * inner ℝ (o - (x i).1) uij ≤ c * inner ℝ ((y j).1 - (x i).1) uij :=
      mul_le_mul_of_nonneg_left (by linarith only [hs_i', hs_j', hRpos]) hc_nn
    have h3 : (a + b + c) * inner ℝ (o - (x i).1) uij = inner ℝ (o - (x i).1) uij := by
      rw [habc, one_mul]
    linarith only [hsl_eq, h1, h2, h3]
  by_cases hcase1 : sl ≤ 0
  · have hyl_neg : yl < 0 := by
      have h1 := (bas huij_unit hnij_unit huijnij).1 ((y l).1 - (x i).1) n
      have h2 : inner ℝ ((y l).1 - (x i).1) n = inner ℝ ((y l).1 - o) n - inner ℝ ((x i).1 - o) n := by
        rw [show (y l).1 - (x i).1 = ((y l).1 - o) - ((x i).1 - o) by module, inner_sub_left]
      rw [h2, real_inner_comm uij n, real_inner_comm nij n] at h1
      change inner ℝ ((y l).1 - o) n - inner ℝ ((x i).1 - o) n =
        sl * inner ℝ uij n + yl * inner ℝ nij n at h1
      have h3 : 0 ≤ sl * inner ℝ uij n := mul_nonneg_of_nonpos_of_nonpos hcase1 huij_n_neg.le
      nlinarith only [h1, h3, hnij_n_pos, hY0, hYi]
    by_cases hso0 : inner ℝ (o - (x i).1) uij = 0
    · have hsl0 : sl = 0 := by linarith only [hcase1, hsl_ge, hso0]
      have hd := dist_move_seg hc hred hy hli (left_mem_segment ℝ (x i).1 (y i).1)
      have hsq := frPt_dist_sq (o := (x i).1) huij_unit hnij_unit huijnij (y l).1 (x i).1
      rw [sub_self, inner_zero_left, inner_zero_left, sub_zero, sub_zero] at hsq
      change dist (y l).1 (x i).1 ^ 2 = sl ^ 2 + yl ^ 2 at hsq
      rw [hsl0] at hsq
      nlinarith only [hd, hsq, hyl_gt, hyl_neg, dist_nonneg (x := (y l).1) (y := (x i).1)]
    · have hso_neg : inner ℝ (o - (x i).1) uij < 0 := lt_of_le_of_ne hs_i' hso0
      set τ := sl / inner ℝ (o - (x i).1) uij
      have hτ0 : 0 ≤ τ := div_nonneg_of_nonpos hcase1 hso_neg.le
      have hτ1 : τ ≤ 1 := by rw [div_le_iff_of_neg hso_neg]; linarith only [hsl_ge]
      set p := τ • o + (1 - τ) • (x i).1
      have hp_seg : p ∈ segment ℝ (x i).1 (y i).1 :=
        ⟨1 - τ, τ, by linarith only [hτ1], hτ0, by ring, by simp only [p, o]; module⟩
      have hp_s : inner ℝ (p - (x i).1) uij = sl := by
        have hdec : p - (x i).1 = τ • (o - (x i).1) := by simp only [p]; module
        rw [hdec, inner_smul_left]; simp only [RCLike.conj_to_real, τ]; field_simp [hso_neg.ne]
      have hp_y : inner ℝ (p - (x i).1) nij = τ * inner ℝ (o - (x i).1) nij := by
        have hdec : p - (x i).1 = τ • (o - (x i).1) := by simp only [p]; module
        rw [hdec, inner_smul_left]; simp only [RCLike.conj_to_real]
      have hd := dist_move_seg hc hred hy hli hp_seg
      have hsq := frPt_dist_sq (o := (x i).1) huij_unit hnij_unit huijnij (y l).1 p
      rw [hp_s, hp_y] at hsq
      change dist (y l).1 p ^ 2 = (sl - sl) ^ 2 + (yl - τ * inner ℝ (o - (x i).1) nij) ^ 2 at hsq
      have hpy_lo : -2 ≤ τ * inner ℝ (o - (x i).1) nij := by nlinarith only [hτ0, hτ1, hy_i'.1]
      have hpy_hi : τ * inner ℝ (o - (x i).1) nij ≤ 0 := by nlinarith only [hτ0, hy_i'.2]
      nlinarith only [hd, hsq, hyl_gt, hyl_neg, hpy_lo, hpy_hi, dist_nonneg (x := (y l).1) (y := p)]
  · push Not at hcase1
    by_cases hcase2 : sl ≤ R
    · set τ := sl / R
      have hτ0 : 0 ≤ τ := div_nonneg hcase1.le hRpos.le
      have hτ1 : τ ≤ 1 := (div_le_one hRpos).mpr hcase2
      set p := (1 - τ) • (x i).1 + τ • (x j).1
      have hp_seg : p ∈ segment ℝ (x i).1 (x j).1 := ⟨1 - τ, τ, by linarith only [hτ1], hτ0, by ring, rfl⟩
      have hp_s : inner ℝ (p - (x i).1) uij = sl := by
        have hdec : p - (x i).1 = τ • ((x j).1 - (x i).1) := by simp only [p]; module
        rw [hdec, inner_smul_left, hjs]; simp only [RCLike.conj_to_real, τ]; field_simp [hRpos.ne']
      have hp_y : inner ℝ (p - (x i).1) nij = 0 := by
        have hdec : p - (x i).1 = τ • ((x j).1 - (x i).1) := by simp only [p]; module
        rw [hdec, inner_smul_left, hperp_ij, mul_zero]
      have hd := dist_old_seg hc hbd hred hy l i j hp_seg
      have hsq := frPt_dist_sq (o := (x i).1) huij_unit hnij_unit huijnij (y l).1 p
      rw [hp_s, hp_y, sub_zero] at hsq
      change dist (y l).1 p ^ 2 = (sl - sl) ^ 2 + yl ^ 2 at hsq
      nlinarith only [hd, hsq, hyl_gt, hyl_lt, dist_nonneg (x := (y l).1) (y := p)]
    · push Not at hcase2
      exact tri_range3_false hc hred hy hlj huij_unit hnij_unit huijnij hRpos hjs
        hperp_ij hy_i' hy_j' hy_T hs_i' hTj ha_pos hb_nn hc_nn habc hbc_pos hyl_bary hcase2

/-- Orthonormal tangent frame `(vL, nL)` for `2 < D` with `S = √(D^2 - 4)`. -/
private lemma tangent_frame {e n : P} {D : ℝ} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0)
    (hD2 : 2 < D) :
    let S := Real.sqrt (D ^ 2 - 4)
    let vL := (S / D) • e - (2 / D) • n
    let nL := (2 / D) • e + (S / D) • n
    0 < S ∧ S ^ 2 = D ^ 2 - 4 ∧ ‖vL‖ = 1 ∧ ‖nL‖ = 1 ∧ inner ℝ vL nL = 0 ∧
    inner ℝ vL e = S / D ∧ inner ℝ vL n = -(2 / D) ∧
    inner ℝ nL e = 2 / D ∧ inner ℝ nL n = S / D ∧
    S • vL + (2 : ℝ) • nL = D • e := by
  intro S vL nL
  have hDpos : 0 < D := by linarith only [hD2]
  have hSsq : S ^ 2 = D ^ 2 - 4 := Real.sq_sqrt (by nlinarith only [hD2])
  have hSpos : 0 < S := Real.sqrt_pos.mpr (by nlinarith only [hD2])
  have hsc : (2 / D) ^ 2 + (S / D) ^ 2 = 1 := by field_simp [hDpos.ne']; linarith only [hSsq]
  have hve : inner ℝ vL e = S / D := by
    simp only [vL, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he,
      real_inner_comm e n, hen]; simp
  have hvn : inner ℝ vL n = -(2 / D) := by
    simp only [vL, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn, hen]; simp
  have hne' : inner ℝ nL e = 2 / D := by
    simp only [nL, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he,
      real_inner_comm e n, hen]; simp
  have hnn' : inner ℝ nL n = S / D := by
    simp only [nL, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hn, hen]; simp
  have hvL_unit : ‖vL‖ = 1 := by
    have h1 := bas_norm he hn hen vL
    rw [hve, hvn] at h1; nlinarith only [h1, hsc, norm_nonneg vL]
  have hnL_unit : ‖nL‖ = 1 := by
    have h1 := bas_norm he hn hen nL
    rw [hne', hnn'] at h1; nlinarith only [h1, hsc, norm_nonneg nL]
  have hvLnL : inner ℝ vL nL = 0 := by
    rw [(bas he hn hen).1 vL nL, hve, hvn, hne', hnn']; ring
  have hcomb : S • vL + (2 : ℝ) • nL = D • e := by
    simp only [vL, nL]
    have hce : S * (S / D) + 2 * (2 / D) = D := by field_simp [hDpos.ne']; nlinarith only [hSsq]
    have hcn : -(S * (2 / D)) + 2 * (S / D) = 0 := by ring
    calc S • ((S / D) • e - (2 / D) • n) + (2 : ℝ) • ((2 / D) • e + (S / D) • n)
        = (S * (S / D) + 2 * (2 / D)) • e + (-(S * (2 / D)) + 2 * (S / D)) • n := by module
      _ = D • e := by rw [hce, hcn, zero_smul, add_zero]
  exact ⟨hSpos, hSsq, hvL_unit, hnL_unit, hvLnL, hve, hvn, hne', hnn', hcomb⟩

/-- Core triangle clearance for Case 2: no robot `y l` (`l ≠ i, j`) can lie in the triangle
`Δ(i', j', T)` with `0 < zL < S`, `0 ≤ hL`, and `Y ≤ 0`. -/
private lemma no_robot_in_tri {k : ℕ} {x y : LConf k} (hc : FatConfig (pos x)) (hbd : RedHull x)
    (hred : ∀ i, (x i).2 = 1) (hy : ∀ i, y i ∈ (gview x i).Moves) {i j l : Fin k}
    (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    {e n : P} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0)
    (hje : (y j).1 - (y i).1 = ‖(y j).1 - (y i).1‖ • e)
    (hYi : 0 < inner ℝ ((x i).1 - (y i).1) n) (hYj : inner ℝ ((x j).1 - (y i).1) n < 0)
    (hD2 : 2 < ‖(y j).1 - (y i).1‖) :
    let o := (y i).1
    let D := ‖(y j).1 - o‖
    let S := Real.sqrt (D ^ 2 - 4)
    let vL := (S / D) • e - (2 / D) • n
    let nL := (2 / D) • e + (S / D) • n
    ¬ (0 < inner ℝ ((y l).1 - o) vL ∧ inner ℝ ((y l).1 - o) vL < S ∧
       0 ≤ inner ℝ ((y l).1 - o) nL ∧ inner ℝ ((y l).1 - o) n ≤ 0) := by
  intro o D S vL nL ⟨hz0, hzS, hh0, hY0⟩
  have hDpos : 0 < D := by linarith only [hD2]
  obtain ⟨hSpos, _, hvL_unit, hnL_unit, hvLnL, hve, hvn, hne', hnn', hcomb_De⟩ :=
    tangent_frame he hn hen hD2
  set sa := 2 / D
  set ca := S / D
  have hsa0 : 0 < sa := div_pos (by norm_num) hDpos
  have hca0 : 0 < ca := div_pos hSpos hDpos
  -- Setup (u_ij, n_ij) frame
  obtain ⟨hm1, hm2, hm3⟩ := path_mono hc hbd hred hy hij
  set Xi := inner ℝ ((x i).1 - o) e
  set Yi := inner ℝ ((x i).1 - o) n
  set Xj := inner ℝ ((x j).1 - o) e
  set Yj := inner ℝ ((x j).1 - o) n
  have hXi0 : 0 ≤ Xi := by rw [hje, inner_smul_right] at hm1; nlinarith
  have hXjD : Xj ≤ D := by
    have hdec : (y j).1 - (x j).1 = ((y j).1 - o) - ((x j).1 - o) := by module
    rw [hdec, hje, inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he] at hm2
    simp only [RCLike.conj_to_real] at hm2; nlinarith
  have hdx : 0 < Xj - Xi := by
    have hpos : 0 < ‖(x j).1 - (x i).1‖ ^ 2 := by have := fat_ne x hc hij.symm; positivity
    have hdec : (x j).1 - (x i).1 = ((x j).1 - o) - ((x i).1 - o) := by module
    have h3 : inner ℝ ((x j).1 - (x i).1) e = Xj - Xi := by rw [hdec, inner_sub_left]
    rw [hje, inner_smul_right, h3] at hm3; nlinarith
  have hdy : 0 < Yi - Yj := by linarith
  set R := ‖(x j).1 - (x i).1‖
  have hR2 : 2 ≤ R := by
    have := hc j i hij.symm; rwa [dist_eq_norm] at this
  have hRpos : 0 < R := by linarith
  have hRsq : R ^ 2 = (Xj - Xi) ^ 2 + (Yi - Yj) ^ 2 := by
    have h1 := frPt_dist_sq (o := o) he hn hen (x j).1 (x i).1
    rw [dist_eq_norm] at h1; linarith only [h1]
  set uij := unitV ((x j).1 - (x i).1)
  set nij := ((Yi - Yj) / R) • e + ((Xj - Xi) / R) • n
  have huij_unit : ‖uij‖ = 1 := sf_unitV_norm (fat_ne x hc hij.symm)
  have huij_e : inner ℝ uij e = (Xj - Xi) / R := by
    have hdec : (x j).1 - (x i).1 = ((x j).1 - o) - ((x i).1 - o) := by module
    simp only [uij, unitV, inner_smul_left, RCLike.conj_to_real]
    have h1 : inner ℝ ((x j).1 - (x i).1) e = Xj - Xi := by rw [hdec, inner_sub_left]
    rw [h1]; change R⁻¹ * (Xj - Xi) = (Xj - Xi) / R; ring
  have huij_n : inner ℝ uij n = -(Yi - Yj) / R := by
    have hdec : (x j).1 - (x i).1 = ((x j).1 - o) - ((x i).1 - o) := by module
    simp only [uij, unitV, inner_smul_left, RCLike.conj_to_real]
    have h1 : inner ℝ ((x j).1 - (x i).1) n = Yj - Yi := by rw [hdec, inner_sub_left]
    rw [h1]; change R⁻¹ * (Yj - Yi) = -(Yi - Yj) / R; ring
  have hnij_e : inner ℝ nij e = (Yi - Yj) / R := by
    simp only [nij, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he,
      real_inner_comm e n, hen]; simp
  have hnij_n : inner ℝ nij n = (Xj - Xi) / R := by
    simp only [nij, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hn, hen]; simp
  have hnij_unit : ‖nij‖ = 1 := by
    have h1 := bas_norm he hn hen nij
    rw [hnij_e, hnij_n] at h1
    have h2 : ((Yi - Yj) / R) ^ 2 + ((Xj - Xi) / R) ^ 2 = 1 := by
      field_simp [hRpos.ne']; linarith only [hRsq]
    nlinarith only [h1, h2, norm_nonneg nij]
  have huijnij : inner ℝ uij nij = 0 := by
    rw [(bas he hn hen).1 uij nij, huij_e, huij_n, hnij_e, hnij_n]; ring
  have hperp_ij : inner ℝ ((x j).1 - (x i).1) nij = 0 := by
    have h1 := norm_smul_unitV (fat_ne x hc hij.symm)
    rw [h1, inner_smul_left]; simp only [RCLike.conj_to_real, uij] at *; rw [huijnij, mul_zero]
  -- Key inner products between (vL, nL) and (uij, nij)
  have h_nL_nij : 0 < inner ℝ nL nij := by
    rw [(bas he hn hen).1 nL nij, hne', hnn', hnij_e, hnij_n]
    have h1 : 0 < sa * ((Yi - Yj) / R) := mul_pos hsa0 (div_pos hdy hRpos)
    have h2 : 0 < ca * ((Xj - Xi) / R) := mul_pos hca0 (div_pos hdx hRpos)
    linarith only [h1, h2]
  have h_vL_uij : 0 < inner ℝ vL uij := by
    rw [(bas he hn hen).1 vL uij, hve, hvn, huij_e, huij_n]
    have h1 : 0 < ca * ((Xj - Xi) / R) := mul_pos hca0 (div_pos hdx hRpos)
    have h2 : 0 < sa * ((Yi - Yj) / R) := mul_pos hsa0 (div_pos hdy hRpos)
    have h3 : -sa * (-(Yi - Yj) / R) = sa * ((Yi - Yj) / R) := by ring
    linarith only [h1, h2, h3]
  -- Coordinates of i', j', T in (uij, nij) frame with origin (x i).1
  set T := o + S • vL
  have hT_eq : (y j).1 = T + (2 : ℝ) • nL := by
    simp only [T]; rw [add_assoc, hcomb_De, ← hje]; module
  -- Bounds on s(·) = inner (· - x i) uij and y(·) = inner (· - x i) nij at i', j', T
  have hy_i' : -2 ≤ inner ℝ (o - (x i).1) nij ∧ inner ℝ (o - (x i).1) nij < 0 := by
    have hle := dist_line_le_two hc hbd hred hy hij hnij_unit hperp_ij
    have hneg : inner ℝ (o - (x i).1) nij < 0 := by
      have h1 := (bas he hn hen).1 (o - (x i).1) nij
      have h2 : inner ℝ (o - (x i).1) e = -Xi := by
        rw [show o - (x i).1 = -((x i).1 - o) by module, inner_neg_left]
      have h3 : inner ℝ (o - (x i).1) n = -Yi := by
        rw [show o - (x i).1 = -((x i).1 - o) by module, inner_neg_left]
      rw [h1, h2, h3, hnij_e, hnij_n]
      have : 0 ≤ Xi * ((Yi - Yj) / R) := mul_nonneg hXi0 (div_nonneg hdy.le hRpos.le)
      have : 0 < Yi * ((Xj - Xi) / R) := mul_pos hYi (div_pos hdx hRpos)
      linarith
    exact ⟨(abs_le.mp hle).1, hneg⟩
  have hy_j' : 0 < inner ℝ ((y j).1 - (x i).1) nij ∧ inner ℝ ((y j).1 - (x i).1) nij ≤ 2 := by
    have hperp_ji : inner ℝ ((x i).1 - (x j).1) nij = 0 := by
      rw [show (x i).1 - (x j).1 = -((x j).1 - (x i).1) by module, inner_neg_left, hperp_ij, neg_zero]
    have hle := dist_line_le_two hc hbd hred hy hij.symm hnij_unit hperp_ji
    have heq : inner ℝ ((y j).1 - (x i).1) nij = inner ℝ ((y j).1 - (x j).1) nij := by
      have : (y j).1 - (x i).1 = ((y j).1 - (x j).1) + ((x j).1 - (x i).1) := by module
      rw [this, inner_add_left, hperp_ij, add_zero]
    rw [heq]
    have hpos : 0 < inner ℝ ((y j).1 - (x j).1) nij := by
      have h1 := (bas he hn hen).1 ((y j).1 - (x j).1) nij
      have hye : inner ℝ ((y j).1 - o) e = D := by
        rw [hje, inner_smul_left, real_inner_self_eq_norm_sq, he]; simp [D, o]
      have hyn : inner ℝ ((y j).1 - o) n = 0 := by
        rw [hje, inner_smul_left, hen]; simp
      have h2 : inner ℝ ((y j).1 - (x j).1) e = D - Xj := by
        rw [show (y j).1 - (x j).1 = ((y j).1 - o) - ((x j).1 - o) by module, inner_sub_left, hye]
      have h3 : inner ℝ ((y j).1 - (x j).1) n = -Yj := by
        rw [show (y j).1 - (x j).1 = ((y j).1 - o) - ((x j).1 - o) by module, inner_sub_left, hyn,
          zero_sub]
      rw [h1, h2, h3, hnij_e, hnij_n]
      have : 0 ≤ (D - Xj) * ((Yi - Yj) / R) := mul_nonneg (by linarith) (div_nonneg hdy.le hRpos.le)
      have : 0 < (-Yj) * ((Xj - Xi) / R) := mul_pos (by linarith) (div_pos hdx hRpos)
      linarith
    exact ⟨hpos, (abs_le.mp hle).2⟩
  have hy_T : -2 < inner ℝ (T - (x i).1) nij ∧ inner ℝ (T - (x i).1) nij < 2 := by
    have hdec : T - (x i).1 = ((y j).1 - (x i).1) - (2 : ℝ) • nL := by rw [hT_eq]; module
    rw [hdec, inner_sub_left, inner_smul_left]; simp only [RCLike.conj_to_real]
    have hcs : inner ℝ nL nij ≤ 1 := by
      have := real_inner_le_norm nL nij; rw [hnL_unit, hnij_unit, mul_one] at this; exact this
    exact ⟨by linarith [hy_j'.1], by linarith [hy_j'.2]⟩
  have hs_i' : inner ℝ (o - (x i).1) uij ≤ 0 := by
    obtain ⟨ui, ci, hoi, hyi⟩ := red_isOut hc hbd i (hred i) (hy i)
    obtain ⟨si, hsi0, _, halli⟩ := out_all x hc i hoi
    have h1 := halli j hij.symm
    have h2 : 0 ≤ si * ‖rl x i j‖ := mul_nonneg hsi0 (norm_nonneg _)
    have h3 : inner ℝ (rl x i j) ui ≤ 0 := by linarith only [h1, h2]
    have h4 : o - (x i).1 = disp ci • ui := by rw [show o = (y i).1 from rfl, hyi]; module
    rw [h4, inner_smul_left, real_inner_comm]
    simp only [uij, unitV, inner_smul_left, RCLike.conj_to_real]
    have hdp : 0 ≤ disp ci := by linarith only [disp_ge ci]
    have hinv : 0 ≤ ‖(x j).1 - (x i).1‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos hdp (mul_nonpos_of_nonneg_of_nonpos hinv h3)
  have hs_j' : R ≤ inner ℝ ((y j).1 - (x i).1) uij := by
    obtain ⟨uj, cj, hoj, hyj⟩ := red_isOut hc hbd j (hred j) (hy j)
    obtain ⟨sj, hsj0, _, hallj⟩ := out_all x hc j hoj
    have h1 := hallj i hij
    have h2 : 0 ≤ sj * ‖rl x j i‖ := mul_nonneg hsj0 (norm_nonneg _)
    have h3 : 0 ≤ inner ℝ ((x j).1 - (x i).1) uj := by
      have : (x j).1 - (x i).1 = -rl x j i := by simp [rl]
      rw [this, inner_neg_left]; linarith only [h1, h2]
    have hdec : (y j).1 - (x i).1 = ((x j).1 - (x i).1) + disp cj • uj := by rw [hyj]; module
    rw [hdec, inner_add_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have hself : inner ℝ ((x j).1 - (x i).1) uij = R := by
      rw [norm_smul_unitV (fat_ne x hc hij.symm), inner_smul_left, real_inner_self_eq_norm_sq,
        huij_unit]; simp [R]
    have huj : 0 ≤ inner ℝ uj uij := by
      rw [real_inner_comm]; simp only [uij, unitV, inner_smul_left, RCLike.conj_to_real]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) h3
    have hdp : 0 ≤ disp cj := by linarith only [disp_ge cj]
    rw [hself]; nlinarith only [hdp, huj]
  have hs_T : inner ℝ (o - (x i).1) uij < inner ℝ (T - (x i).1) uij := by
    have hdec : T - (x i).1 = (o - (x i).1) + S • vL := by simp only [T]; module
    rw [hdec, inner_add_left, inner_smul_left]; simp only [RCLike.conj_to_real]
    nlinarith only [hSpos, h_vL_uij]
  -- Barycentric coordinates of y l in Δ(o, T, y j)
  set zL := inner ℝ ((y l).1 - o) vL
  set hL := inner ℝ ((y l).1 - o) nL
  have hyl_fr : (y l).1 = o + zL • vL + hL • nL := by
    exact frPt_eq (o := o) hvL_unit hnL_unit hvLnL (y l).1
  have hY_eq : inner ℝ ((y l).1 - o) n = -sa * zL + ca * hL := by
    have h1 : (y l).1 - o = zL • vL + hL • nL := by rw [hyl_fr]; module
    rw [h1, inner_add_left, inner_smul_left, inner_smul_left, hvn, hnn']
    simp only [RCLike.conj_to_real, sa, ca]; ring
  set a := 1 - zL / S
  set b := zL / S - hL / 2
  set c := hL / 2
  have ha_pos : 0 < a := by simp only [a]; rw [sub_pos, div_lt_one hSpos]; exact hzS
  have hc_nn : 0 ≤ c := by simp only [c]; linarith
  have hb_nn : 0 ≤ b := by
    simp only [b]
    have h1 : ca * hL ≤ sa * zL := by linarith
    have h2 : S * hL ≤ 2 * zL := by
      simp only [sa, ca] at h1
      have := mul_le_mul_of_nonneg_right h1 hDpos.le
      field_simp [hDpos.ne'] at this; linarith
    have h3 : hL / 2 ≤ zL / S := by
      rw [div_le_div_iff₀ (by norm_num) hSpos]; linarith
    linarith
  have habc : a + b + c = 1 := by simp only [a, b, c]; ring
  have hyl_bary : (y l).1 = a • o + b • T + c • (y j).1 := by
    have h1 : b • T + c • (y j).1 = (b + c) • o + ((b + c) * S) • vL + (2 * c) • nL := by
      rw [hT_eq]; simp only [T]; module
    have h2 : (b + c) * S = zL := by
      have hSp : 0 < S := hSpos
      simp only [b, c]; field_simp [hSp.ne']; ring
    have h3 : 2 * c = hL := by simp only [c]; ring
    calc (y l).1 = o + zL • vL + hL • nL := hyl_fr
      _ = (a + (b + c)) • o + ((b + c) * S) • vL + (2 * c) • nL := by
          rw [show a + (b + c) = 1 by linarith, one_smul, h2, h3]
      _ = a • o + (b • T + c • (y j).1) := by rw [h1]; module
      _ = a • o + b • T + c • (y j).1 := by module
  have hbc_pos : 0 < b + c := by
    have heq : b + c = zL / S := by simp only [b, c]; ring
    rw [heq]; exact div_pos hz0 hSpos
  have hjs : inner ℝ ((x j).1 - (x i).1) uij = R := by
    rw [norm_smul_unitV (fat_ne x hc hij.symm), inner_smul_left, real_inner_self_eq_norm_sq,
      huij_unit]; simp [R]
  have hTj : ‖T - (y j).1‖ = 2 := by
    have : T - (y j).1 = -((2 : ℝ) • nL) := by rw [hT_eq]; module
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), hnL_unit, mul_one]
  exact tri_bary_false hc hbd hred hy hli hlj huij_unit hnij_unit huijnij hRpos hjs hperp_ij
    (by rw [huij_n]; exact div_neg_of_neg_of_pos (by linarith only [hdy]) hRpos)
    (by rw [hnij_n]; exact div_pos hdx hRpos)
    hYi hY0 hy_i' hy_j' hy_T hs_i' hs_j' hs_T hTj ha_pos hb_nn hc_nn habc hbc_pos hyl_bary

/-- Perturbation of the inner common tangent `p0 q0`: if every robot `l ≠ i, j` other than `T` and
`T'` is at distance at least `1 + δ` from `segment ℝ p0 q0`, then `i` and `j` see each other. -/
private lemma sight_of_tangent_clear {k : ℕ} (y : LConf k) {i j : Fin k}
    {vL nL : P} {S δ : ℝ} (hvL_unit : ‖vL‖ = 1) (hnL_unit : ‖nL‖ = 1)
    (hvLnL : inner ℝ vL nL = 0) (hSpos : 0 < S) (hδpos : 0 < δ)
    (hyj_eq : (y j).1 = (y i).1 + S • vL + (2 : ℝ) • nL)
    (hδ : ∀ l : Fin k, l ≠ i → l ≠ j → (y l).1 ≠ (y i).1 + S • vL →
      (y l).1 ≠ (y i).1 + (2 : ℝ) • nL →
      ∀ z ∈ segment ℝ ((y i).1 + nL) ((y i).1 + nL + S • vL), 1 + δ ≤ dist z (y l).1) :
    SeesFatBoundary (pos y) i j := by
  set o := (y i).1
  set p0 := o + nL
  set q0 := p0 + S • vL
  set T := o + S • vL
  set T' := o + (2 : ℝ) • nL
  set s := min (1 / 2 : ℝ) (min (S / 4) (δ / 4))
  have hs0 : 0 < s := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hs_half : s ≤ 1 / 2 := min_le_left _ _
  have hs_S : s ≤ S / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hs_δ : s ≤ δ / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  set c := Real.sqrt (1 - s ^ 2)
  have hcsq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith only [hs0, hs_half])
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by nlinarith only [hs0, hs_half])
  have hc1 : c < 1 := by nlinarith only [hcsq, hs0, hc0]
  set pε := o + s • vL + c • nL
  set qε := o + (S - s) • vL + (2 - c) • nL
  refine ⟨pε, ?_, qε, ?_, fun l hli hlj => ?_⟩
  · rw [Metric.mem_sphere]
    change dist pε o = 1
    have hsq := frPt_dist_sq (o := o) hvL_unit hnL_unit hvLnL pε o
    have hpv : inner ℝ (pε - o) vL = s := by
      simpa [pε, frPt] using frPt_inner_e hvL_unit hvLnL s c
    have hpn : inner ℝ (pε - o) nL = c := by
      simpa [pε, frPt] using frPt_inner_n hnL_unit hvLnL s c
    rw [hpv, hpn, sub_self, inner_zero_left, inner_zero_left, sub_zero, sub_zero] at hsq
    have h1 : dist pε o ^ 2 = 1 := by linarith only [hsq, hcsq]
    nlinarith only [h1, dist_nonneg (x := pε) (y := o)]
  · rw [Metric.mem_sphere]
    change dist qε (y j).1 = 1
    have hsq := frPt_dist_sq (o := o) hvL_unit hnL_unit hvLnL qε (y j).1
    have hqv : inner ℝ (qε - o) vL = S - s := by
      simpa [qε, frPt] using frPt_inner_e hvL_unit hvLnL (S - s) (2 - c)
    have hqn : inner ℝ (qε - o) nL = 2 - c := by
      simpa [qε, frPt] using frPt_inner_n hnL_unit hvLnL (S - s) (2 - c)
    have hjv : inner ℝ ((y j).1 - o) vL = S := by
      have hdec : (y j).1 - o = S • vL + (2 : ℝ) • nL := by rw [hyj_eq]; simp only [o]; module
      rw [hdec, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hvL_unit, real_inner_comm vL nL, hvLnL]; simp
    have hjn : inner ℝ ((y j).1 - o) nL = 2 := by
      have hdec : (y j).1 - o = S • vL + (2 : ℝ) • nL := by rw [hyj_eq]; simp only [o]; module
      rw [hdec, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hnL_unit, hvLnL]; simp
    rw [hqv, hqn, hjv, hjn] at hsq
    have h1 : dist qε (y j).1 ^ 2 = 1 := by nlinarith only [hsq, hcsq]
    nlinarith only [h1, dist_nonneg (x := qε) (y := (y j).1)]
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz_seg, hz_ball⟩
    rw [Metric.mem_closedBall] at hz_ball
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz_seg
    change dist (u • pε + v • qε) (y l).1 ≤ 1 at hz_ball
    have hz_eq : u • pε + v • qε = frPt o vL nL (u * s + v * (S - s)) (u * c + v * (2 - c)) := by
      simp only [pε, qε, frPt]
      calc u • (o + s • vL + c • nL) + v • (o + (S - s) • vL + (2 - c) • nL)
          = (u + v) • o + (u * s + v * (S - s)) • vL + (u * c + v * (2 - c)) • nL := by module
        _ = o + (u * s + v * (S - s)) • vL + (u * c + v * (2 - c)) • nL := by rw [huv, one_smul]
    by_cases hT : (y l).1 = T
    · have hsq := frPt_dist_sq (o := o) hvL_unit hnL_unit hvLnL (u • pε + v • qε) (y l).1
      rw [hz_eq, hT, frPt_inner_e hvL_unit hvLnL, frPt_inner_n hnL_unit hvLnL] at hsq
      have hTv : inner ℝ (T - o) vL = S := by
        have : T - o = S • vL := by simp only [T]; module
        rw [this, inner_smul_left, real_inner_self_eq_norm_sq, hvL_unit]; simp
      have hTn : inner ℝ (T - o) nL = 0 := by
        have : T - o = S • vL := by simp only [T]; module
        rw [this, inner_smul_left, hvLnL]; simp
      rw [hTv, hTn, sub_zero] at hsq
      have hgt : 1 < (u * s + v * (S - s) - S) ^ 2 + (u * c + v * (2 - c)) ^ 2 := by
        by_cases hv_half : (1 / 2 : ℝ) ≤ v
        · have h1 : 1 ≤ u * c + v * (2 - c) := by nlinarith only [hu, hv, huv, hv_half, hc1]
          have h2 : s ≤ S - (u * s + v * (S - s)) := by nlinarith only [hu, hv, huv, hs0, hs_S]
          nlinarith only [h1, h2, hs0]
        · have h1 : S / 2 ≤ S - (u * s + v * (S - s)) := by nlinarith only [hu, hv, huv, hv_half, hs0, hs_S]
          have h2 : c ≤ u * c + v * (2 - c) := by nlinarith only [hu, hv, huv, hc1]
          nlinarith only [h1, h2, hcsq, hs0, hs_S, hc0]
      rw [hz_eq, hT] at hz_ball
      nlinarith only [hgt, hsq, hz_ball, dist_nonneg (x := frPt o vL nL (u * s + v * (S - s)) (u * c + v * (2 - c))) (y := T)]
    · by_cases hT' : (y l).1 = T'
      · have hsq := frPt_dist_sq (o := o) hvL_unit hnL_unit hvLnL (u • pε + v • qε) (y l).1
        rw [hz_eq, hT', frPt_inner_e hvL_unit hvLnL, frPt_inner_n hnL_unit hvLnL] at hsq
        have hTv : inner ℝ (T' - o) vL = 0 := by
          have : T' - o = (2 : ℝ) • nL := by simp only [T']; module
          rw [this, inner_smul_left, real_inner_comm vL nL, hvLnL]; simp
        have hTn : inner ℝ (T' - o) nL = 2 := by
          have : T' - o = (2 : ℝ) • nL := by simp only [T']; module
          rw [this, inner_smul_left, real_inner_self_eq_norm_sq, hnL_unit]; simp
        rw [hTv, hTn, sub_zero] at hsq
        have hgt : 1 < (u * s + v * (S - s)) ^ 2 + (u * c + v * (2 - c) - 2) ^ 2 := by
          by_cases hv_half : v ≤ (1 / 2 : ℝ)
          · have h1 : 1 ≤ 2 - (u * c + v * (2 - c)) := by nlinarith only [hu, hv, huv, hv_half, hc1]
            have h2 : s ≤ u * s + v * (S - s) := by nlinarith only [hu, hv, huv, hs0, hs_S]
            nlinarith only [h1, h2, hs0]
          · have h1 : S / 2 ≤ u * s + v * (S - s) := by nlinarith only [hu, hv, huv, hv_half, hs0, hs_S]
            have h2 : c ≤ 2 - (u * c + v * (2 - c)) := by nlinarith only [hu, hv, huv, hc1]
            nlinarith only [h1, h2, hcsq, hs0, hs_S, hc0]
        rw [hz_eq, hT'] at hz_ball
        nlinarith only [hgt, hsq, hz_ball, dist_nonneg (x := frPt o vL nL (u * s + v * (S - s)) (u * c + v * (2 - c))) (y := T')]
      · set z0 := u • p0 + v • q0
        have hz0_seg : z0 ∈ segment ℝ p0 q0 := ⟨u, v, hu, hv, huv, rfl⟩
        have hdist0 := hδ l hli hlj hT hT' z0 hz0_seg
        have hshift : dist (u • pε + v • qε) z0 ≤ 2 * s := by
          have hdec : z0 = frPt o vL nL (v * S) 1 := by
            simp only [z0, p0, q0, frPt]
            calc u • (o + nL) + v • (o + nL + S • vL)
                = (u + v) • o + (v * S) • vL + (u + v) • nL := by module
              _ = o + (v * S) • vL + (1 : ℝ) • nL := by rw [huv, one_smul]
          have hsq := frPt_dist_sq (o := o) hvL_unit hnL_unit hvLnL (u • pε + v • qε) z0
          rw [hz_eq, hdec, frPt_inner_e hvL_unit hvLnL, frPt_inner_n hnL_unit hvLnL,
            frPt_inner_e hvL_unit hvLnL, frPt_inner_n hnL_unit hvLnL] at hsq
          have huv_sq : (u - v) ^ 2 ≤ 1 := by nlinarith only [hu, hv, huv]
          have h1 : (u * s + v * (S - s) - v * S) ^ 2 ≤ s ^ 2 := by
            have : u * s + v * (S - s) - v * S = (u - v) * s := by ring
            rw [this, mul_pow]; nlinarith only [huv_sq, sq_nonneg s]
          have h2 : (u * c + v * (2 - c) - 1) ^ 2 ≤ (1 - c) ^ 2 := by
            have : u * c + v * (2 - c) - 1 = -(u - v) * (1 - c) := by nlinarith only [huv]
            rw [this, mul_pow, neg_sq]; nlinarith only [huv_sq, sq_nonneg (1 - c)]
          have h3 : (1 - c) ^ 2 ≤ s ^ 2 := by nlinarith only [hcsq, hc0, hc1, hs0]
          rw [← hz_eq, ← hdec] at hsq
          nlinarith only [hsq, h1, h2, h3, hs0, dist_nonneg (x := u • pε + v • qε) (y := z0)]
        have htri := dist_triangle z0 (u • pε + v • qε) (y l).1
        rw [dist_comm z0 (u • pε + v • qε)] at htri
        linarith only [hdist0, hshift, htri, hz_ball, hs_δ, hδpos]

/-- Case 2 of `sight_step`: `i` and `j` lie on strictly opposite sides of the chord `i' j'`. -/
private lemma sight_opp_sides {k : ℕ} {x y : LConf k} (hc : FatConfig (pos x)) (hbd : RedHull x)
    (hred : ∀ i, (x i).2 = 1) (hy : ∀ i, y i ∈ (gview x i).Moves) {i j : Fin k} (hij : i ≠ j)
    {e n : P} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0)
    (hje : (y j).1 - (y i).1 = ‖(y j).1 - (y i).1‖ • e)
    (hYi : 0 < inner ℝ ((x i).1 - (y i).1) n) (hYj : inner ℝ ((x j).1 - (y i).1) n < 0) :
    SeesFatBoundary (pos y) i j := by
  set o := (y i).1
  set D := ‖(y j).1 - o‖
  -- Prove 2 < D strictly
  obtain ⟨_, _, hm3⟩ := path_mono hc hbd hred hy hij
  have hD2 : 2 < D := by
    have hR2 : 2 ≤ ‖(x j).1 - (x i).1‖ := by
      have := hc j i hij.symm; rwa [dist_eq_norm] at this
    have hRsq := frPt_dist_sq (o := o) he hn hen (x j).1 (x i).1
    rw [dist_eq_norm] at hRsq
    have hdec : (x j).1 - (x i).1 = ((x j).1 - o) - ((x i).1 - o) := by module
    set dx := inner ℝ ((x j).1 - o) e - inner ℝ ((x i).1 - o) e
    set dy := inner ℝ ((x j).1 - o) n - inner ℝ ((x i).1 - o) n
    have h3 : inner ℝ ((x j).1 - (x i).1) e = dx := by rw [hdec, inner_sub_left]
    rw [hje, inner_smul_right, h3] at hm3
    have hdy_ne : 0 < dy ^ 2 := by nlinarith
    have hdx_pos : 0 < dx := by nlinarith [norm_nonneg ((y j).1 - o)]
    have hdx_lt : dx < ‖(x j).1 - (x i).1‖ := by nlinarith [norm_nonneg ((x j).1 - (x i).1)]
    nlinarith
  have hDpos : 0 < D := by linarith
  set S := Real.sqrt (D ^ 2 - 4)
  have hSsq : S ^ 2 = D ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hSpos : 0 < S := Real.sqrt_pos.mpr (by nlinarith)
  set sa := 2 / D
  set ca := S / D
  have hsc : sa ^ 2 + ca ^ 2 = 1 := by
    simp only [sa, ca]; field_simp [hDpos.ne']; linarith
  set vL := ca • e - sa • n
  set nL := sa • e + ca • n
  have hvL_unit : ‖vL‖ = 1 := by
    have h1 := bas_norm he hn hen vL
    have hve : inner ℝ vL e = ca := by
      simp only [vL, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he,
        real_inner_comm e n, hen]; simp [ca]
    have hvn : inner ℝ vL n = -sa := by
      simp only [vL, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn, hen]; simp [sa]
    rw [hve, hvn] at h1; nlinarith [norm_nonneg vL]
  have hnL_unit : ‖nL‖ = 1 := by
    have h1 := bas_norm he hn hen nL
    have hne' : inner ℝ nL e = sa := by
      simp only [nL, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he,
        real_inner_comm e n, hen]; simp [sa]
    have hnn' : inner ℝ nL n = ca := by
      simp only [nL, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hn, hen]; simp [ca]
    rw [hne', hnn'] at h1; nlinarith [norm_nonneg nL]
  have hvLnL : inner ℝ vL nL = 0 := by
    rw [(bas he hn hen).1 vL nL]
    have hve : inner ℝ vL e = ca := by
      simp only [vL, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he,
        real_inner_comm e n, hen]; simp [ca]
    have hvn : inner ℝ vL n = -sa := by
      simp only [vL, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn, hen]; simp [sa]
    have hne' : inner ℝ nL e = sa := by
      simp only [nL, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he,
        real_inner_comm e n, hen]; simp [sa]
    have hnn' : inner ℝ nL n = ca := by
      simp only [nL, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hn, hen]; simp [ca]
    rw [hve, hvn, hne', hnn']; ring
  set p0 := o + nL
  set q0 := p0 + S • vL
  set T := o + S • vL
  set T' := o + (2 : ℝ) • nL
  have hyj_eq : (y j).1 = p0 + S • vL + nL := by
    have h1 : S • vL + (2 : ℝ) • nL = D • e := by
      simp only [vL, nL, sa, ca]
      have hce : S * (S / D) + 2 * (2 / D) = D := by field_simp [hDpos.ne']; linarith
      have hcn : -(S * (2 / D)) + 2 * (S / D) = 0 := by ring
      calc S • ((S / D) • e - (2 / D) • n) + (2 : ℝ) • ((2 / D) • e + (S / D) • n)
          = (S * (S / D) + 2 * (2 / D)) • e + (-(S * (2 / D)) + 2 * (S / D)) • n := by module
        _ = D • e := by rw [hce, hcn, zero_smul, add_zero]
    simp only [p0]; rw [show o + nL + S • vL + nL = o + (S • vL + (2 : ℝ) • nL) by module, h1, ← hje]
    module
  -- No robot l ≠ i, j has 0 < zL < S and 0 ≤ hL ≤ 2
  have hstrip : ∀ l : Fin k, l ≠ i → l ≠ j →
      0 < inner ℝ ((y l).1 - o) vL → inner ℝ ((y l).1 - o) vL < S →
      inner ℝ ((y l).1 - o) nL < 0 ∨ 2 < inner ℝ ((y l).1 - o) nL := by
    intro l hli hlj hz0 hzS
    by_contra hnot
    push Not at hnot
    obtain ⟨hh0, hh2⟩ := hnot
    by_cases hY0 : inner ℝ ((y l).1 - o) n ≤ 0
    · exact no_robot_in_tri hc hbd hred hy hij hli hlj he hn hen hje hYi hYj hD2
        ⟨hz0, hzS, hh0, hY0⟩
    · push Not at hY0
      -- Apply no_robot_in_tri with (j, i, -e, -n)!
      have hD_sym : ‖(y i).1 - (y j).1‖ = D := by
        rw [show (y i).1 - (y j).1 = -((y j).1 - o) by module, norm_neg]
      have hje_sym : (y i).1 - (y j).1 = ‖(y i).1 - (y j).1‖ • (-e) := by
        rw [hD_sym, smul_neg, ← hje]; module
      have hYi_sym : 0 < inner ℝ ((x j).1 - (y j).1) (-n) := by
        have hyn : inner ℝ ((y j).1 - o) n = 0 := by rw [hje, inner_smul_left, hen]; simp
        rw [inner_neg_right, show (x j).1 - (y j).1 = ((x j).1 - o) - ((y j).1 - o) by module,
          inner_sub_left, hyn, sub_zero]; linarith
      have hYj_sym : inner ℝ ((x i).1 - (y j).1) (-n) < 0 := by
        have hyn : inner ℝ ((y j).1 - o) n = 0 := by rw [hje, inner_smul_left, hen]; simp
        rw [inner_neg_right, show (x i).1 - (y j).1 = ((x i).1 - o) - ((y j).1 - o) by module,
          inner_sub_left, hyn, sub_zero]; linarith
      have htri := no_robot_in_tri hc hbd hred hy hij.symm hlj hli
        (by rw [norm_neg, he]) (by rw [norm_neg, hn]) (by simp [hen]) hje_sym hYi_sym hYj_sym
        (by rwa [hD_sym])
      apply htri
      have hvL_sym : (Real.sqrt (‖(y i).1 - (y j).1‖ ^ 2 - 4) / ‖(y i).1 - (y j).1‖) • (-e) -
          (2 / ‖(y i).1 - (y j).1‖) • (-n) = -vL := by
        rw [hD_sym]; simp only [vL, ca, sa]; module
      have hnL_sym : (2 / ‖(y i).1 - (y j).1‖) • (-e) +
          (Real.sqrt (‖(y i).1 - (y j).1‖ ^ 2 - 4) / ‖(y i).1 - (y j).1‖) • (-n) = -nL := by
        rw [hD_sym]; simp only [nL, ca, sa]; module
      have hyl_j : (y l).1 - (y j).1 = ((y l).1 - o) - S • vL - (2 : ℝ) • nL := by
        rw [hyj_eq]; simp only [p0]; module
      have hv_val : inner ℝ ((y l).1 - (y j).1) (-vL) = S - inner ℝ ((y l).1 - o) vL := by
        rw [hyl_j, inner_neg_right, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
          real_inner_self_eq_norm_sq, hvL_unit, real_inner_comm vL nL, hvLnL]
        simp only [RCLike.conj_to_real]; ring
      have hn_val : inner ℝ ((y l).1 - (y j).1) (-nL) = 2 - inner ℝ ((y l).1 - o) nL := by
        rw [hyl_j, inner_neg_right, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
          real_inner_self_eq_norm_sq, hnL_unit, hvLnL]
        simp only [RCLike.conj_to_real]; ring
      have hY_val : inner ℝ ((y l).1 - (y j).1) (-n) = -inner ℝ ((y l).1 - o) n := by
        have hyn : inner ℝ ((y j).1 - o) n = 0 := by rw [hje, inner_smul_left, hen]; simp
        rw [inner_neg_right, show (y l).1 - (y j).1 = ((y l).1 - o) - ((y j).1 - o) by module,
          inner_sub_left, hyn, sub_zero]
      rw [hvL_sym, hnL_sym, hD_sym, hv_val, hn_val, hY_val]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- For every l ≠ i, j with (y l).1 ≠ T and (y l).1 ≠ T', there is δ > 0 with dist(z, y l) ≥ 1 + δ on [p0, q0]
  have hclear_one : ∀ l : Fin k, l ≠ i → l ≠ j → (y l).1 ≠ T → (y l).1 ≠ T' →
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ segment ℝ p0 q0, 1 + δ ≤ dist z (y l).1 := by
    intro l hli hlj hneT hneT'
    set zL := inner ℝ ((y l).1 - o) vL
    set hL := inner ℝ ((y l).1 - o) nL
    by_cases hz0 : zL ≤ 0
    · -- Closest point on [p0, q0] is p0; dist(p0, y l) > 1 since (y l).1 ≠ T'
      have hdist_i : 4 ≤ zL ^ 2 + hL ^ 2 := by
        have hd := dist_move_seg hc hred hy hli (right_mem_segment ℝ (x i).1 (y i).1)
        have hsq := frPt_dist_sq (o := o) hvL_unit hnL_unit hvLnL (y l).1 o
        rw [sub_self, inner_zero_left, inner_zero_left, sub_zero, sub_zero] at hsq
        nlinarith only [hd, hsq, dist_nonneg (x := (y l).1) (y := o)]
      have hgt : 1 < zL ^ 2 + (hL - 1) ^ 2 := by
        by_contra hle
        push Not at hle
        have h0 : zL ^ 2 + (hL - 2) ^ 2 ≤ 0 := by nlinarith only [hle, hdist_i]
        have hz_eq : zL = 0 := by nlinarith only [h0]
        have hh_eq : hL = 2 := by nlinarith only [h0]
        apply hneT'
        have hfr := frPt_eq (o := o) hvL_unit hnL_unit hvLnL (y l).1
        rw [hfr]; simp only [frPt, T', zL, hL] at *; rw [hz_eq, hh_eq]; module
      set d0 := Real.sqrt (zL ^ 2 + (hL - 1) ^ 2)
      have hd0 : 1 < d0 := by
        rw [Real.lt_sqrt (by norm_num)]; linarith only [hgt]
      refine ⟨d0 - 1, by linarith only [hd0], fun z hz => ?_⟩
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
      have hdec : u • p0 + v • q0 - o = (v * S) • vL + nL := by
        simp only [p0, q0]
        calc u • (o + nL) + v • (o + nL + S • vL) - o
            = (u + v - 1) • o + (u + v) • nL + (v * S) • vL := by module
          _ = (v * S) • vL + nL := by rw [huv]; module
      have hzv : inner ℝ (u • p0 + v • q0 - o) vL = v * S := by
        rw [hdec, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hvL_unit,
          real_inner_comm vL nL, hvLnL]; simp
      have hzn : inner ℝ (u • p0 + v • q0 - o) nL = 1 := by
        rw [hdec, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hnL_unit, hvLnL]; simp
      have hsq := frPt_dist_sq (o := o) hvL_unit hnL_unit hvLnL (u • p0 + v • q0) (y l).1
      rw [hzv, hzn] at hsq
      have hge : d0 ^ 2 ≤ dist (u • p0 + v • q0) (y l).1 ^ 2 := by
        have hsq0 : d0 ^ 2 = zL ^ 2 + (hL - 1) ^ 2 := Real.sq_sqrt (by nlinarith only [hgt])
        have hvS : 0 ≤ v * S := mul_nonneg hv hSpos.le
        nlinarith only [hsq0, hsq, hvS, hz0]
      nlinarith only [hge, hd0, dist_nonneg (x := u • p0 + v • q0) (y := (y l).1)]
    · push Not at hz0
      by_cases hzS : S ≤ zL
      · -- Closest point on [p0, q0] is q0; dist(q0, y l) > 1 since (y l).1 ≠ T
        have hdist_j : 4 ≤ (zL - S) ^ 2 + (hL - 2) ^ 2 := by
          have hd := dist_move_seg hc hred hy hlj (right_mem_segment ℝ (x j).1 (y j).1)
          have hsq := frPt_dist_sq (o := o) hvL_unit hnL_unit hvLnL (y l).1 (y j).1
          have hjv : inner ℝ ((y j).1 - o) vL = S := by
            have hdec : (y j).1 - o = S • vL + (2 : ℝ) • nL := by rw [hyj_eq]; simp only [p0]; module
            rw [hdec, inner_add_left, inner_smul_left, inner_smul_left,
              real_inner_self_eq_norm_sq, hvL_unit, real_inner_comm vL nL, hvLnL]; simp
          have hjn : inner ℝ ((y j).1 - o) nL = 2 := by
            have hdec : (y j).1 - o = S • vL + (2 : ℝ) • nL := by rw [hyj_eq]; simp only [p0]; module
            rw [hdec, inner_add_left, inner_smul_left, inner_smul_left,
              real_inner_self_eq_norm_sq, hnL_unit, hvLnL]; simp
          rw [hjv, hjn] at hsq
          nlinarith only [hd, hsq, dist_nonneg (x := (y l).1) (y := (y j).1)]
        have hgt : 1 < (zL - S) ^ 2 + (hL - 1) ^ 2 := by
          by_contra hle
          push Not at hle
          have h0 : (zL - S) ^ 2 + hL ^ 2 ≤ 0 := by nlinarith only [hle, hdist_j]
          have hz_eq : zL = S := by nlinarith only [h0]
          have hh_eq : hL = 0 := by nlinarith only [h0]
          apply hneT
          have hfr := frPt_eq (o := o) hvL_unit hnL_unit hvLnL (y l).1
          rw [hfr]; simp only [frPt, T, zL, hL] at *; rw [hz_eq, hh_eq]; module
        set d0 := Real.sqrt ((zL - S) ^ 2 + (hL - 1) ^ 2)
        have hd0 : 1 < d0 := by rw [Real.lt_sqrt (by norm_num)]; linarith only [hgt]
        refine ⟨d0 - 1, by linarith only [hd0], fun z hz => ?_⟩
        obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
        have hdec : u • p0 + v • q0 - o = (v * S) • vL + nL := by
          simp only [p0, q0]
          calc u • (o + nL) + v • (o + nL + S • vL) - o
              = (u + v - 1) • o + (u + v) • nL + (v * S) • vL := by module
            _ = (v * S) • vL + nL := by rw [huv]; module
        have hzv : inner ℝ (u • p0 + v • q0 - o) vL = v * S := by
          rw [hdec, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hvL_unit,
            real_inner_comm vL nL, hvLnL]; simp
        have hzn : inner ℝ (u • p0 + v • q0 - o) nL = 1 := by
          rw [hdec, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hnL_unit, hvLnL]; simp
        have hsq := frPt_dist_sq (o := o) hvL_unit hnL_unit hvLnL (u • p0 + v • q0) (y l).1
        rw [hzv, hzn] at hsq
        have hge : d0 ^ 2 ≤ dist (u • p0 + v • q0) (y l).1 ^ 2 := by
          have hsq0 : d0 ^ 2 = (zL - S) ^ 2 + (hL - 1) ^ 2 := Real.sq_sqrt (by nlinarith only [hgt])
          have hvS : v * S ≤ S := by nlinarith only [hu, huv, hSpos]
          nlinarith only [hsq0, hsq, hvS, hzS]
        nlinarith only [hge, hd0, dist_nonneg (x := u • p0 + v • q0) (y := (y l).1)]
      · push Not at hzS
        -- 0 < zL < S: hstrip gives hL < 0 or 2 < hL
        have hsep : 1 < |1 - hL| := by
          rcases hstrip l hli hlj hz0 hzS with h | h
          · rw [abs_of_pos (by linarith only [h])]; linarith only [h]
          · rw [abs_of_neg (by linarith only [h])]; linarith only [h]
        refine ⟨|1 - hL| - 1, by linarith only [hsep], fun z hz => ?_⟩
        obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
        have hdec : u • p0 + v • q0 - o = (v * S) • vL + nL := by
          simp only [p0, q0]
          calc u • (o + nL) + v • (o + nL + S • vL) - o
              = (u + v - 1) • o + (u + v) • nL + (v * S) • vL := by module
            _ = (v * S) • vL + nL := by rw [huv]; module
        have hzn : inner ℝ (u • p0 + v • q0 - o) nL = 1 := by
          rw [hdec, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hnL_unit, hvLnL]; simp
        have hsq := frPt_dist_sq (o := o) hvL_unit hnL_unit hvLnL (u • p0 + v • q0) (y l).1
        rw [hzn] at hsq
        have hge : |1 - hL| ^ 2 ≤ dist (u • p0 + v • q0) (y l).1 ^ 2 := by
          rw [sq_abs, hsq]; nlinarith only [sq_nonneg (inner ℝ (u • p0 + v • q0 - o) vL - zL)]
        nlinarith only [hge, hsep, dist_nonneg (x := u • p0 + v • q0) (y := (y l).1), abs_nonneg (1 - hL)]
  -- Uniform δ > 0 over all l ≠ i, j with y l ∉ {T, T'}
  have hdelta : ∃ δ : ℝ, 0 < δ ∧ ∀ l : Fin k, l ≠ i → l ≠ j → (y l).1 ≠ T → (y l).1 ≠ T' →
      ∀ z ∈ segment ℝ p0 q0, 1 + δ ≤ dist z (y l).1 := by
    classical
    set G := Finset.univ.filter (fun l : Fin k => l ≠ i ∧ l ≠ j ∧ (y l).1 ≠ T ∧ (y l).1 ≠ T')
    by_cases hne : G.Nonempty
    · have hch : ∀ l : Fin k, ∃ δ : ℝ, 0 < δ ∧
          (l ∈ G → ∀ z ∈ segment ℝ p0 q0, 1 + δ ≤ dist z (y l).1) := by
        intro l
        by_cases hlG : l ∈ G
        · obtain ⟨hli, hlj, hT, hT'⟩ := (Finset.mem_filter.mp hlG).2
          obtain ⟨δ, hδ, h⟩ := hclear_one l hli hlj hT hT'
          exact ⟨δ, hδ, fun _ => h⟩
        · exact ⟨1, zero_lt_one, fun h => absurd h hlG⟩
      choose δf hδf_pos hδf using hch
      obtain ⟨l0, hl0, hl0_min⟩ := Finset.exists_min_image G δf hne
      refine ⟨δf l0, hδf_pos l0, fun l hli hlj hT hT' z hz => ?_⟩
      have hlG : l ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hli, hlj, hT, hT'⟩
      have h1 := hδf l hlG z hz
      have h2 := hl0_min l hlG
      linarith
    · refine ⟨1, zero_lt_one, fun l hli hlj hT hT' => ?_⟩
      exact absurd ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hli, hlj, hT, hT'⟩⟩ hne
  obtain ⟨δ, hδpos, hδ⟩ := hdelta
  exact sight_of_tangent_clear y hvL_unit hnL_unit hvLnL hSpos hδpos
    (by rw [hyj_eq]; simp only [p0, o]; module) hδ

/-- **One hull move gives mutual sight** (PROOF.md, Lemma 3): if all robots are Red and on the hull
boundary, and after the round all are strict corners, then every two robots see each other. -/
theorem sight_step {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hbd : RedHull x)
    (hred : ∀ i, (x i).2 = 1) (y : LConf k) (hy : ∀ i, y i ∈ (gview x i).Moves)
    (hstrict : Strict y) : ∀ i j, i ≠ j → SeesFatBoundary (pos y) i j := by
  intro i j hij
  have hne : (y j).1 - (y i).1 ≠ 0 := by
    have hd := dist_move_seg hc hred hy hij.symm (right_mem_segment ℝ (x i).1 (y i).1)
    rw [dist_eq_norm] at hd
    intro h0; rw [h0, norm_zero] at hd; linarith
  set e := unitV ((y j).1 - (y i).1)
  have he : ‖e‖ = 1 := sf_unitV_norm hne
  have hje : (y j).1 - (y i).1 = ‖(y j).1 - (y i).1‖ • e := norm_smul_unitV hne
  obtain ⟨n, hn, hen⟩ := perp_unit e
  set Yi := inner ℝ ((x i).1 - (y i).1) n
  set Yj := inner ℝ ((x j).1 - (y i).1) n
  by_cases h1 : 0 ≤ Yi ∧ 0 ≤ Yj
  · exact sight_same_side hc hbd hred hy hstrict hij he hn hen hje h1.1 h1.2
  · by_cases h2 : Yi ≤ 0 ∧ Yj ≤ 0
    · exact sight_same_side hc hbd hred hy hstrict hij he (by rw [norm_neg, hn])
        (by rw [inner_neg_right, hen, neg_zero]) hje
        (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith)
    · by_cases h3 : 0 < Yi
      · have hYj : Yj < 0 := by
          by_contra h; push Not at h; exact h1 ⟨h3.le, h⟩
        exact sight_opp_sides hc hbd hred hy hij he hn hen hje h3 hYj
      · push Not at h3
        have hYj : 0 < Yj := by
          by_contra h; push Not at h; exact h2 ⟨h3, h⟩
        have hYi : Yi < 0 := by
          by_contra h; push Not at h; exact h1 ⟨h, hYj.le⟩
        exact sight_opp_sides hc hbd hred hy hij he (by rw [norm_neg, hn])
          (by rw [inner_neg_right, hen, neg_zero]) hje
          (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith)

/-- **Final sight within `O(k)` rounds after all robots are Red** (amendment (a) of the
coordinator's ruling of 21 Dec 2026: the bound may grow with `k`). -/
theorem sight_after : ∃ C : ℕ, ∀ (k : ℕ) (c : Config k), 2 ≤ k → FatConfig c →
    ∀ xs : ℕ → LConf k, IsRun c xs → ∀ T₀ : ℕ, (∀ i, (xs T₀ i).2 = 1) →
      ∃ T, T₀ ≤ T ∧ T ≤ T₀ + C * k + C ∧ ∀ i j, i ≠ j → SeesFatBoundary (pos (xs T)) i j := by
  obtain ⟨C, h⟩ := strict_after
  refine ⟨C + 1, fun k c hk hc xs hr T₀ hT₀ => ⟨T₀ + C * k + C + 1, by omega, by nlinarith, ?_⟩⟩
  have hred : ∀ n i, (xs (T₀ + n) i).2 = 1 := by
    intro n
    induction n with
    | zero => exact hT₀
    | succ n ih =>
      intro i
      by_contra h0
      have h1 : (xs (T₀ + n + 1) i).2 = 0 := by
        have h2 : (xs (T₀ + n + 1) i).2 ≠ 1 := h0
        omega
      have h2 := off_stay _ i _ (hr.mem_moves (T₀ + n) i) h1
      rw [h2, ih i] at h1; exact absurd h1 (by decide)
  obtain ⟨h1, -, h3⟩ := run_inv hc hr (T₀ + C * k + C)
  exact sight_step _ h1 h3 (by rw [add_assoc]; exact hred _) _ (hr.mem_moves _)
    (h k c hk hc xs hr T₀ hT₀ _ (by omega))

end MobilityMatters.Survey.MutualVisibility.FatFsync.Alsaedi
