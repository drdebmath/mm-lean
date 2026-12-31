module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertLookS1Align1 (piece of #3814)

**To prove** `look_arr_s1_align1`: on every admitted run of case S1, an idle *Look* of a robot showing `align 1`,
given the prefix certificate (`Inv` and `PhaseQ (G inst r Y a b)` up to `t`), keeps its new
reservation separated from every other one ([Bhagat2024Fat] §3.4, Lemma 3.8).

Proof. Before the first ready time the S1 clause `G` allows no robot to show `align 1`. After it,
`PostQ` gives the window clauses `Win` at `t`, among them `AlignPath`. The rule of an `align 1`
robot either keeps it in place or moves it horizontally to `((x_p + cx)/2, y)` for a pivot `p`
it sees. Only `a` and `b` show a pivot colour (`Entrants`), so `p` is `a` or `b` (`a1_tgt`).
The new reservation then lies on the segment that `AlignPath` separates from every other
reservation, and the other reservations only shrink (`si_res_step`).

| source | Lean name | status |
|---|---|---|
| rule of an `align 1` robot in global coordinates: stays, or moves to the middle of a half window of a seen pivot | `a1_tgt` | PROVED |
| the same, the pivot is on the `alignTgt` side (`AlSideAt`, W3721J side restriction of `AlignPath`); one pivot of a window is on that side | `a1_tgt_side`, `al_side_exists` | PROVED |
| [Bhagat2024Fat] §3.4, Lemma 3.8 (case S1, arranged phase) | `look_arr_s1_align1` | PROVED (from the prefix certificate `Inv` + `PhaseQ`, whose `Win` clause `AlignPath` is supplied by #3721/#3797) |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Align1

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

open Classical in
/-- The rule of an `align 1` robot (local coordinates). -/
theorem a1_brule (z : P) (c : Col) (hc : c = cAlign1 ∨ c = cAlign1o) (O : Finset (P × Col)) :
    bRule z c O =
      (if TwoPiv O then (cAlign2, !₂[(pivX O (alignTgt z c O) + cx O) / 2, z 1]) else (c, z)) := by
  rcases hc with rfl | rfl <;>
    simp (config := {decide := true}) only [bRule, ite_true, ite_false, or_true, true_or]

/-- **Target of an `align 1` robot** (global coordinates): if every seen pivot entry is `u` or
`v`, the robot stays or moves to `((x_u + cx)/2, y)` or `((x_v + cx)/2, y)` with `cx` the middle
of `u`, `v`. -/
theorem a1_tgt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) {c : Col} (hc : c = cAlign1 ∨ c = cAlign1o)
    (O : Finset (P × Col)) (u v : P × Col)
    (hO : ∀ x ∈ O, x.2 ∈ pivFam → x = u ∨ x = v) :
    (gRule σ p c O).2 = p ∨
      (gRule σ p c O).2 = !₂[(u.1 0 + (u.1 0 + v.1 0) / 2) / 2, p 1] ∨
      (gRule σ p c O).2 = !₂[(v.1 0 + (u.1 0 + v.1 0) / 2) / 2, p 1] := by
  have hss := sq_sigma hσ
  have e : (gRule σ p c O).2 =
      flipX σ (bRule (flipX σ p) c (flipO σ O)).2 := rfl
  rw [e, a1_brule _ _ hc]
  split_ifs with hT
  · right
    have hsub : pivs (flipO σ O) ⊆ {(flipX σ u.1, u.2), (flipX σ v.1, v.2)} := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx1
      rcases hO y hy hx2 with h | h <;> subst h <;> simp
    have heq : pivs (flipO σ O) = {(flipX σ u.1, u.2), (flipX σ v.1, v.2)} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hT.1]; exact Finset.card_le_two)
    have hmax : pxMax (flipO σ O) = max (σ * u.1 0) (σ * v.1 0) := by
      unfold pxMax; simp only [heq, Finset.insert_nonempty, dite_true]
      rw [Finset.sup'_insert (H := Finset.singleton_nonempty _), Finset.sup'_singleton,
        flip_apply0, flip_apply0]
    have hmin : pxMin (flipO σ O) = min (σ * u.1 0) (σ * v.1 0) := by
      unfold pxMin; simp only [heq, Finset.insert_nonempty, dite_true]
      rw [Finset.inf'_insert (H := Finset.singleton_nonempty _), Finset.inf'_singleton,
        flip_apply0, flip_apply0]
    have hcx : cx (flipO σ O) = (σ * u.1 0 + σ * v.1 0) / 2 := by
      unfold cx; rw [hmax, hmin, min_add_max]
    have hpv : pivX (flipO σ O) (alignTgt (flipX σ p) c (flipO σ O)) = σ * u.1 0 ∨
        pivX (flipO σ O) (alignTgt (flipX σ p) c (flipO σ O)) = σ * v.1 0 := by
      unfold pivX; split_ifs
      · rw [hmax]; exact max_choice _ _
      · rw [hmin]; exact min_choice _ _
    rcases hpv with h | h
    · left
      apply point_ext
      · rw [flip_apply0]; simp only [Matrix.cons_val_zero]; rw [h, hcx]
        linear_combination (u.1 0 * (3 / 4) + v.1 0 / 4) * hss
      · rw [flip_apply1]; simp only [Matrix.cons_val_one]
        rw [flip_apply1]
    · right
      apply point_ext
      · rw [flip_apply0]; simp only [Matrix.cons_val_zero]; rw [h, hcx]
        linear_combination (v.1 0 * (3 / 4) + u.1 0 / 4) * hss
      · rw [flip_apply1]; simp only [Matrix.cons_val_one]
        rw [flip_apply1]
  · left
    apply point_ext
    · rw [flip_apply0, flip_apply0]; linear_combination (p 0) * hss
    · rw [flip_apply1, flip_apply1]

/-- Sign bookkeeping of `alignTgt` (W3721J). -/
theorem al_side_aux {σ x C w s : ℝ} (hσ : σ = 1 ∨ σ = -1) {col : Col}
    (hc : col = cAlign1 ∨ col = cAlign1o) (hx : x ≠ C)
    (hs : s = if col = cAlign1o then -sgn (σ * x - σ * C) else sgn (σ * x - σ * C))
    (hw : (0 < s ∧ 0 < σ * (w - C)) ∨ (¬ 0 < s ∧ σ * (w - C) < 0)) :
    AlSideAt x C col w := by
  right
  have hne : cAlign1 ≠ cAlign1o := by decide
  have hx' : x - C ≠ 0 := sub_ne_zero.2 hx
  rcases hσ with rfl | rfl <;> rcases hc with rfl | rfl <;> unfold sgn at hs <;>
    simp only [hne, if_true, if_false, ite_true, ite_false] at hs <;>
    split_ifs at hs with g1 g2 <;> subst hs <;>
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first
    | (norm_num at h1; done)
    | (exfalso; apply hx'; linarith)
    | (left; exact ⟨rfl, by nlinarith⟩)
    | (right; exact ⟨hne, by nlinarith⟩)

theorem a1_max_gt_avg {a b : ℝ} (h : a ≠ b) : (a + b) / 2 < max a b := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [max_eq_right h.le]; linarith
  · rw [max_eq_left h.le]; linarith

theorem a1_min_lt_avg {a b : ℝ} (h : a ≠ b) : min a b < (a + b) / 2 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [min_eq_left h.le]; linarith
  · rw [min_eq_right h.le]; linarith

/-- **Target and side of an `align 1` robot** (global coordinates): it stays, or it moves to the
half-window point of a seen pivot `w ∈ {u, v}` on the side that `alignTgt` names: the own side
for `align1`, the other side for `align1o`, either at the centre. -/
theorem a1_tgt_side {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) {c : Col}
    (hc : c = cAlign1 ∨ c = cAlign1o) (O : Finset (P × Col)) (u v : P × Col)
    (hO : ∀ x ∈ O, x.2 ∈ pivFam → x = u ∨ x = v) (huv : u.1 0 ≠ v.1 0) :
    (gRule σ p c O).2 = p ∨ ∃ w : P × Col, (w = u ∨ w = v) ∧
      (gRule σ p c O).2 = !₂[(w.1 0 + (u.1 0 + v.1 0) / 2) / 2, p 1] ∧
      AlSideAt (p 0) ((u.1 0 + v.1 0) / 2) c (w.1 0) := by
  have hss := sq_sigma hσ
  have e : (gRule σ p c O).2 =
      flipX σ (bRule (flipX σ p) c (flipO σ O)).2 := rfl
  rw [e, a1_brule _ _ hc]
  split_ifs with hT
  · right
    have hsub : pivs (flipO σ O) ⊆ {(flipX σ u.1, u.2), (flipX σ v.1, v.2)} := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx1
      rcases hO y hy hx2 with h | h <;> subst h <;> simp
    have heq : pivs (flipO σ O) = {(flipX σ u.1, u.2), (flipX σ v.1, v.2)} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hT.1]; exact Finset.card_le_two)
    have hmax : pxMax (flipO σ O) = max (σ * u.1 0) (σ * v.1 0) := by
      unfold pxMax; simp only [heq, Finset.insert_nonempty, dite_true]
      rw [Finset.sup'_insert (H := Finset.singleton_nonempty _), Finset.sup'_singleton,
        flip_apply0, flip_apply0]
    have hmin : pxMin (flipO σ O) = min (σ * u.1 0) (σ * v.1 0) := by
      unfold pxMin; simp only [heq, Finset.insert_nonempty, dite_true]
      rw [Finset.inf'_insert (H := Finset.singleton_nonempty _), Finset.inf'_singleton,
        flip_apply0, flip_apply0]
    have hcx : cx (flipO σ O) = (σ * u.1 0 + σ * v.1 0) / 2 := by
      unfold cx; rw [hmax, hmin, min_add_max]
    have hsuv : σ * u.1 0 ≠ σ * v.1 0 := by
      intro h; apply huv
      exact mul_left_cancel₀ (show σ ≠ 0 by rcases hσ with rfl | rfl <;> norm_num) h
    set s := alignTgt (flipX σ p) c (flipO σ O) with hsdef
    have hpv : ∃ w : P × Col, (w = u ∨ w = v) ∧ pivX (flipO σ O) s = σ * w.1 0 ∧
        ((0 < s ∧ 0 < σ * (w.1 0 - (u.1 0 + v.1 0) / 2)) ∨
          (¬ 0 < s ∧ σ * (w.1 0 - (u.1 0 + v.1 0) / 2) < 0)) := by
      unfold pivX
      split_ifs with hs
      · rw [hmax]
        have hg := a1_max_gt_avg hsuv
        rcases max_choice (σ * u.1 0) (σ * v.1 0) with h | h <;> rw [h] at hg ⊢
        · exact ⟨u, Or.inl rfl, rfl, Or.inl ⟨hs, by linarith⟩⟩
        · exact ⟨v, Or.inr rfl, rfl, Or.inl ⟨hs, by linarith⟩⟩
      · rw [hmin]
        have hg := a1_min_lt_avg hsuv
        rcases min_choice (σ * u.1 0) (σ * v.1 0) with h | h <;> rw [h] at hg ⊢
        · exact ⟨u, Or.inl rfl, rfl, Or.inr ⟨hs, by linarith⟩⟩
        · exact ⟨v, Or.inr rfl, rfl, Or.inr ⟨hs, by linarith⟩⟩
    obtain ⟨w, hw, hpw, hside⟩ := hpv
    refine ⟨w, hw, ?_, ?_⟩
    · apply point_ext
      · rw [flip_apply0]; simp only [Matrix.cons_val_zero]; rw [hpw, hcx]
        linear_combination (w.1 0 / 2 + (u.1 0 + v.1 0) / 4) * hss
      · rw [flip_apply1]; simp only [Matrix.cons_val_one]
        rw [flip_apply1]
    · by_cases hpc : p 0 = (u.1 0 + v.1 0) / 2
      · exact Or.inl hpc
      · apply al_side_aux hσ hc hpc _ hside
        rw [hsdef]
        unfold alignTgt
        have hfx : flipX σ p 0 = σ * p 0 := flip_apply0 σ p
        rw [hcx, hfx]
        have hne0 : sgn (σ * p 0 - (σ * u.1 0 + σ * v.1 0) / 2) ≠ 0 := by
          have hz : σ * p 0 - (σ * u.1 0 + σ * v.1 0) / 2 ≠ 0 := by
            intro h; apply hpc
            have h' : σ * (p 0 - (u.1 0 + v.1 0) / 2) = 0 := by linarith
            rcases mul_eq_zero.1 h' with h'' | h''
            · rcases hσ with rfl | rfl <;> norm_num at h''
            · linarith
          unfold sgn; split_ifs with g1 g2
          · norm_num
          · norm_num
          · exact absurd (le_antisymm (not_lt.1 g1) (not_lt.1 g2)) hz
        rw [if_neg hne0, show σ * ((u.1 0 + v.1 0) / 2) = (σ * u.1 0 + σ * v.1 0) / 2 by ring]
  · left
    apply point_ext
    · rw [flip_apply0, flip_apply0]; linear_combination (p 0) * hss
    · rw [flip_apply1, flip_apply1]

/-- One of the two pivots of a window is on the `alignTgt` side of any abscissa `x`. -/
theorem al_side_exists {x A B : ℝ} (col : Col) (hAB : A ≠ B) :
    AlSideAt x ((A + B) / 2) col A ∨ AlSideAt x ((A + B) / 2) col B := by
  unfold AlSideAt
  by_cases hx : x = (A + B) / 2
  · exact Or.inl (Or.inl hx)
  have h1 : (A - (A + B) / 2) * (x - (A + B) / 2) ≠ 0 :=
    mul_ne_zero (by intro h; apply hAB; linarith) (sub_ne_zero.2 hx)
  have h2 : (B - (A + B) / 2) * (x - (A + B) / 2) = -((A - (A + B) / 2) * (x - (A + B) / 2)) := by
    ring
  by_cases hc : col = cAlign1o
  · rcases lt_or_gt_of_ne h1 with h | h
    · exact Or.inl (Or.inr (Or.inl ⟨hc, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hc, by rw [h2]; linarith⟩))
  · rcases lt_or_gt_of_ne h1 with h | h
    · exact Or.inr (Or.inr (Or.inr ⟨hc, by rw [h2]; linarith⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨hc, h⟩))

/-- ***Look*s of an `align 1` robot** (its horizontal move to the half window) are safe given the prefix certificate.** -/
theorem look_arr_s1_align1 :
    LookSafeS1 (fun c => c = cAlign1 ∨ c = cAlign1o) := by
  intro k inst hk hinj hfat r d hadm Y a b hS t i hpre hev hidle hcol j hji
  obtain ⟨-, hent, hcase⟩ := hpre t le_rfl
  rcases hcase with ⟨hG, -⟩ | hpost
  · exfalso
    by_cases hab : i = a ∨ i = b
    · rcases (hG i).2 hab with ⟨h | h, -⟩ | ⟨h, -⟩ | ⟨h | h | h, -⟩ <;>
        rcases hcol with hc | hc <;> rw [hc] at h <;> exact absurd h (by decide)
    · push Not at hab
      rcases ((hG i).1 hab.1 hab.2).1 with h | h <;> rcases hcol with hc | hc <;> rw [hc] at h <;>
        exact absurd h (by decide)
  obtain ⟨x, y, t₀, hxy, ht0, ⟨-, hwin⟩, harr⟩ := hpost
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hAP, -⟩, -⟩ := hwin t ht0 le_rfl
  have hmem : ∀ l, l ∈ ({x, y} : Finset (Fin k)) ↔ l ∈ ({a, b} : Finset (Fin k)) := by
    intro l; rw [hxy]
  have hx : x = a ∨ x = b := by simpa using (hmem x).1 (by simp)
  have hy : y = a ∨ y = b := by simpa using (hmem y).1 (by simp)
  have ha : a = x ∨ a = y := by simpa using (hmem a).2 (by simp)
  have hb : b = x ∨ b = y := by simpa using (hmem b).2 (by simp)
  have hcx : cxAt r x y t = cxAt r a b t := by
    unfold cxAt
    rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rw [h1, h2]
    · rcases hb with h | h <;> simp only [h, h1, h2]
    · ring
    · rcases ha with h | h <;> simp only [h, h1, h2]
  -- the other robot `j` does not look
  have hjeq : (r.state (t + 1)).conf j = (r.state t).conf j ∧
      (r.state (t + 1)).phase j = (r.state t).phase j := by
    rcases si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl with
      h | ⟨he, -⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · exact h
    · rw [hev] at he; cases he; exact absurd rfl hji
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  obtain ⟨hpj, htj⟩ := si_tgt_congr r t j hjeq.1 hjeq.2
  have hresj : res r (t + 1) j = res r t j := by unfold res; rw [hpj, htj]
  have hpi : r.posAt (t + 1) i = r.posAt t i := by
    rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
      ⟨hc, -⟩ | ⟨-, -, hc, -⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · show ((r.state (t + 1)).conf i).1.1 = ((r.state t).conf i).1.1
      rw [hc]
    · show ((r.state (t + 1)).conf i).1.1 = ((r.state t).conf i).1.1
      rw [hc]
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  have h14 : 14 ≤ |r.posAt t x 0 - r.posAt t y 0| := (harr t ht0 le_rfl).2.2.1.2.2.2.2.2.1
  have huv : r.posAt t a 0 ≠ r.posAt t b 0 := by
    intro h
    rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rw [h1, h2] at h14 <;>
      first | (rw [h] at h14; norm_num at h14) | norm_num at h14
  -- the new target lies on the path of the pivot `p ∈ {a, b}` on the `alignTgt` side (W3721J)
  have hshape : ∃ p, (p = a ∨ p = b) ∧
      AlSideAt (r.posAt t i 0) (cxAt r a b t) (colAt r t i) (r.posAt t p 0) ∧
      tgt r (t + 1) i ∈ segment ℝ (r.posAt t i)
        !₂[(r.posAt t p 0 + cxAt r a b t) / 2, r.posAt t i 1] := by
    have hstay : tgt r (t + 1) i = r.posAt t i → ∃ p, (p = a ∨ p = b) ∧
        AlSideAt (r.posAt t i 0) (cxAt r a b t) (colAt r t i) (r.posAt t p 0) ∧
        tgt r (t + 1) i ∈ segment ℝ (r.posAt t i)
          !₂[(r.posAt t p 0 + cxAt r a b t) / 2, r.posAt t i 1] := by
      intro htg
      rcases al_side_exists (x := r.posAt t i 0) (colAt r t i) huv with h | h
      · exact ⟨a, Or.inl rfl, h, by rw [htg]; exact left_mem_segment ℝ _ _⟩
      · exact ⟨b, Or.inr rfl, h, by rw [htg]; exact left_mem_segment ℝ _ _⟩
    rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
      ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · apply hstay; unfold tgt; rw [hp, hidle, hpi]
    · have hci : colAt r (t + 1) i = colAt r t i := by unfold colAt; rw [hc]
      obtain ⟨h1, h2, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) i (r.adv t) _ hp
      rw [h1, h2, hci, hpi] at htg
      have hO : ∀ z ∈ gviewF (r.state t).seen i, z.2 ∈ pivFam →
          z = (r.state t).seen a ∨ z = (r.state t).seen b := by
        intro z hz hzp
        obtain ⟨l, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hz
        by_cases hl : l ∈ ({a, b} : Finset (Fin k))
        · rcases Finset.mem_insert.1 hl with h | h
          · left; rw [h]
          · right; rw [Finset.mem_singleton.1 h]
        · exact absurd (Finset.mem_union_right _ hzp) (hent t le_rfl l hl)
      rcases a1_tgt_side hσ (r.posAt t i) hcol _ _ _ hO huv with h | ⟨w, hw, h, hs⟩
      · apply hstay; rw [htg, h]
      · rcases hw with rfl | rfl
        · exact ⟨a, Or.inl rfl, hs, by rw [htg, h]; exact right_mem_segment ℝ _ _⟩
        · exact ⟨b, Or.inr rfl, hs, by rw [htg, h]; exact right_mem_segment ℝ _ _⟩
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  obtain ⟨p, hp, hside, htm⟩ := hshape
  have hpxy : p = x ∨ p = y := by
    rcases hp with h | h <;> rw [h]
    exacts [ha, hb]
  have hsub : res r (t + 1) i ⊆ segment ℝ (r.posAt t i)
      !₂[(r.posAt t p 0 + cxAt r x y t) / 2, r.posAt t i 1] := by
    unfold res; rw [hpi, hcx]
    exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) htm
  rw [← hcx] at hside
  intro p' hp' q hq
  rw [hresj] at hq
  rw [hpi, hpj]
  exact hAP i hcol hidle p hpxy hside j hji p' (hsub hp') q hq

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Align1
