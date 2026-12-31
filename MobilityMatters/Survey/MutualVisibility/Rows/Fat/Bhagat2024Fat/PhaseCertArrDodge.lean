module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.UpAngleFeas
public import MobilityMatters.Survey.MutualVisibility.Shared.DgAngle
public import MobilityMatters.Survey.MutualVisibility.Shared.DgExt
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Shared.DupDgRstep
public import MobilityMatters.Survey.MutualVisibility.Shared.DgSinceCommon
public import MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc


@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertArrDodge (piece of #3797)

[Bhagat2024Fat] §3.3–3.5, Lemma 3.1. Piece of #3797 (`arr_step : ArrStepObl r a b`, PhaseCertArrStep.lean). **To prove** `arr_dodge`: on every admitted run from a legal start, for pivots x, y weakly ready at t₀ ≤ t (`ArrInvW r x y t₀ s` for every s ∈ [t₀, t]), `Inv` up to t+1 and the entrant clause `Entrants r {x, y} (t + 1)`, the clauses of the intermediate, aligning and dodging robots `DodgePart` holds at t + 1. Cases of the step: stale Looks (ReadyW clause (a): ready form, or quiet Compute via `pivot_quiet`/`select_quiet`), Compute, progress, arrive. Former #3623 under the ReadyW migration. `hpiv`, `hrest` (clauses at t+1) are supplied by the sibling pieces. Import only PhaseCertificateCore (and Mathlib modules / small leaves), never PhaseCertificate, Safety, the Entrants*/Arranged* consumers or a sibling piece. Keep the stub statement exactly.

Restub (#3721 third extension, 15 Dec 09:44 ruling): `hX : ExpNoDodge r x y (t + 1)` is given (the successor obligation `exp_step`, proved without `ArrInv` at `t + 1`); clause 8 for `dodgeFam` robots follows from `hX` and `hpiv`.  The `Win` window now also carries `Landed`, `HeldNoEntry`, `DodgeHeld`, `VertexHigh`; `sees_up` (F3) is in the core.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.3–3.5, Lemma 3.1 | `arr_dodge` | PROVED |
| (rule level) sources and outputs of the aligning and dodging colours | `dg_src`, `dg_off`, `dg_al1`, `dg_mv1`, `dg_mv2`, `dg_mv3` | PROVED |
| (geometry) the upward move by `3` (outward shift `< 5/4`), the targets `h3` and `u_k` | `dg_up`, `dg_h3`, `dg_h4` | PROVED |
| (run level) the *Look* behind a *Compute*, one step of an aligning or dodging robot | `dg_hold`, `dg_dsnap`, `dg_comp`, `dg_step` | PROVED |
| (run level) the region of a `move1` robot and its target, kept from the ready time | `DgMv`, `dg_mv_step` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrDodge

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! ## Rule level -/

/-- The colours whose rule outputs never move the robot. -/
def dgFix : Finset Col := {cOff, cMid, cPivot, cPrefree, cFree, cExpanded, cVertex}

/-- A pivot colour outside `expFam` is `pivot` or `free`. -/
theorem dg_piv_cases : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c = cPivot ∨ c = cPrefree ∨ c = cFree := by decide

/-- **An output of `dgFix` keeps the robot at its point** (rule level, every colour). -/
theorem dg_fix_rule (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 ∈ dgFix) : (bRule p col O).2 = p := by
  fin_cases col <;>
    simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | exact absurd h (by decide)
    | (unfold offRule at h ⊢
       split_ifs at h ⊢ <;> (try unfold selectRule at h ⊢) <;> (try unfold interRule at h ⊢) <;>
         (try split_ifs at h ⊢) <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h ⊢; split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h ⊢; split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h ⊢; split_ifs at h ⊢ <;> rfl)
    | (unfold prefreeRule at h ⊢; split_ifs at h ⊢ <;> rfl)
    | (unfold freeRule at h ⊢; split_ifs at h ⊢ <;> rfl)
    | (unfold expRule at h ⊢; split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h ⊢; split_ifs at h ⊢ <;> rfl)
    | (unfold vertexRule at h ⊢; split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))

/-- The same in global coordinates. -/
theorem dg_fix_grule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (h : (gRule σ p col O).1 ∈ dgFix) : (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [dg_fix_rule _ _ _ h]
  exact Bridge.fb_flip_flip hσ p

/-- **Sources of the aligning and dodging colours** (rule level, every colour). -/
theorem dg_src (p : P) (col : Col) (O : Finset (P × Col)) (h : (bRule p col O).1 ∈ dodgeFam) :
    col = cOff ∨ col = cMid ∨ (col = cAlign1 ∨ col = cAlign1o) ∨ col = cMv1 ∨ col = cMv2 ∨
      col = cMv3 :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_src p col O h

/-- **Sources of `off`/`mid`** (rule level, every colour). -/
theorem dg_off_src (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 ∈ ({cOff, cMid} : Finset Col)) :
    col = cOff ∨ col = cMid ∨ col = cAlign2 := by
  fin_cases col <;>
    simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false] at h ⊢
  all_goals first
    | decide
    | exact absurd h (by decide)
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold prefreeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold freeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold vertexRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

/-- `selectRule` never outputs an aligning or dodging colour. -/
theorem dg_select (p : P) (col : Col) (O : Finset (P × Col)) (hc : col = cOff ∨ col = cMid) :
    (selectRule p col O).1 ∉ dodgeFam := by
  rcases hc with rfl | rfl <;> unfold selectRule markCol <;> split_ifs <;> (dsimp only; decide)

/-- **An `off`/`mid` robot starting to align or dodge** (rule level). -/
theorem dg_off (p : P) (col : Col) (O : Finset (P × Col)) (hcol : col = cOff ∨ col = cMid)
    (h : (bRule p col O).1 ∈ dodgeFam) :
    TwoPiv O ∧ p 1 < pY O ∧ p 1 = secY O ∧
      ((DodgeSel p O ∧ bRule p col O = (cMv1, upDest' p O (sgn (p 0 - cx O)) 3)) ∨
        (AlignSel p O ∧ FreeS O (alignSide p O) ∧
          (bRule p col O = (cAlign1, upDest p O (alignSide p O) 3) ∨
            bRule p col O = (cAlign1o, upDest p O (alignSide p O) 3)))) := by
  have hb : bRule p col O = offRule p col O := by
    unfold bRule
    rw [ite_eq_left hcol]
  have hn : col ∉ dodgeFam := by
    rcases hcol with h' | h' <;> rw [h'] <;> decide
  rw [hb] at h ⊢
  unfold offRule at h ⊢
  by_cases h1 : TwoPiv O ∧ p 1 < pY O
  · rw [ite_eq_left h1] at h ⊢
    refine ⟨h1.1, h1.2, ?_⟩
    unfold interRule at h ⊢
    by_cases h2 : p 1 = secY O
    · refine ⟨h2, ?_⟩
      rw [ite_eq_right (not_not.2 h2)] at h ⊢
      by_cases h3 : BothPivot O
      · rw [ite_eq_left h3] at h ⊢
        by_cases h4 : DodgeSel p O
        · rw [ite_eq_left h4]; exact Or.inl ⟨h4, rfl⟩
        · rw [ite_eq_right h4] at h; exact absurd h hn
      · rw [ite_eq_right h3] at h ⊢
        by_cases h4 : AlignSel p O ∧ FreeS O (alignSide p O)
        · rw [if_pos h4]
          refine Or.inr ⟨h4.1, h4.2, ?_⟩
          split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
        · rw [if_neg h4] at h; exact absurd h hn
    · rw [ite_eq_left h2] at h; exact absurd h hn
  · rw [ite_eq_right h1] at h
    exact absurd h (dg_select p col O hcol)

open Classical in
/-- The rule of an `align1` robot. -/
theorem dg_al1 (p : P) (c : Col) (hc : c = cAlign1 ∨ c = cAlign1o) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p c O = (cAlign2, !₂[(pivX O (alignTgt p c O) + cx O) / 2, p 1])) ∨
      bRule p c O = (c, p) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_al1 p c hc O

/-- The rule of a `move1` robot. -/
theorem dg_mv1 (p : P) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p cMv1 O = (cMv2, !₂[cx O + 3 * sgn (p 0 - cx O), pY O + 1])) ∨
      bRule p cMv1 O = (cMv1, p) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_mv1 p O

/-- The rule of a `move2` robot. -/
theorem dg_mv2 (p : P) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p cMv2 O =
      (cMv3, !₂[(arcX O (sgn (p 0 - cx O)) (h3Y O (sgn (p 0 - cx O))) + cx O) / 2,
        h3Y O (sgn (p 0 - cx O))])) ∨
      bRule p cMv2 O = (cMv2, p) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_mv2 p O

/-- The rule of a `move3` robot. -/
theorem dg_mv3 (p : P) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p cMv3 O =
      (cMv4, !₂[arcX O (sgn (p 0 - cx O)) (topY O (sgn (p 0 - cx O)) + 3),
        topY O (sgn (p 0 - cx O)) + 3])) ∨
      bRule p cMv3 O = (cMv3, p) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_mv3 p O

/-! ## Geometry -/

theorem dg_v0 (x y : ℝ) : (!₂[x, y] : P) 0 = x := by simp

theorem dg_v1 (x y : ℝ) : (!₂[x, y] : P) 1 = y := by simp

theorem dg_ext {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q :=
  MobilityMatters.Survey.MutualVisibility.Shared.DgExt.dg_ext h0 h1

/-- The product of two signs is a sign. -/
theorem dg_pm {σ e : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) : σ * e = 1 ∨ σ * e = -1 := by
  rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num

/-- The side of a point off the centre line. -/
theorem dg_side {x c : ℝ} (h : x ≠ c) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * (x - c) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩

theorem dg_abs {x c e : ℝ} (he : e = 1 ∨ e = -1) (h : 0 < e * (x - c)) : |x - c| = e * (x - c) := by
  rcases he with rfl | rfl
  · rw [abs_of_pos (by linarith)]; ring
  · rw [abs_of_neg (by linarith)]; ring

/-- The side seen in a flipped frame. -/
theorem dg_sgn {σ e x c : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) (h : 0 < e * (x - c)) :
    sgn (σ * x - σ * c) = σ * e :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_sgn hσ he h

/-- The pivot of side `s` is at distance `rad` from the centre. -/
theorem dg_pivX (O : Finset (P × Col)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    s * (pivX O s - cx O) = rad O :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc.dup_pivX O hs

theorem dg_pivX2 (O : Finset (P × Col)) (s : ℝ) :
    pivX O s = cx O + rad O ∨ pivX O s = cx O + -rad O := by
  unfold pivX cx rad
  split_ifs
  · left; ring
  · right; ring

/-- The half-window target is at most half a radius from the centre. -/
theorem dg_half {σ c R V : ℝ} (hσ : σ = 1 ∨ σ = -1) (hV : |V| ≤ R) :
    2 * |σ * ((σ * c + V + σ * c) / 2) - c| ≤ R := by
  obtain ⟨h1, h2⟩ := abs_le.1 hV
  have h : |σ * ((σ * c + V + σ * c) / 2) - c| ≤ R / 2 := by
    rcases hσ with rfl | rfl
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- The half-window target is exactly `|V| / 2` from the centre. -/
theorem dg_half_eq {σ c V : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    |σ * ((σ * c + V + σ * c) / 2) - c| = |V| / 2 := by
  rcases hσ with rfl | rfl
  · rw [show (1 : ℝ) * ((1 * c + V + 1 * c) / 2) - c = V / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [show (-1 : ℝ) * ((-1 * c + V + -1 * c) / 2) - c = -V / 2 by ring, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The angle of an upward move lies in `[0, π/8]`. -/
theorem dg_angle (p : P) (O : Finset (P × Col)) (κ : ℝ) :
    0 ≤ upAngle p O κ ∧ upAngle p O κ ≤ Real.pi / 8 := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.DgAngle.upAngle_mem_Icc p O κ

/-- The upward move by `3` rises by exactly `3`. -/
theorem dg_up1 (p : P) (O : Finset (P × Col)) (t : ℝ) : upDest p O t 3 1 = p 1 + 3 := by
  obtain ⟨hα0, hα1⟩ := dg_angle p O (-t)
  have hc : 0 < Real.cos (upAngle p O (-t)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  unfold upDest
  split_ifs with h
  · rw [dg_v1, div_mul_cancel₀ _ hc.ne']
  · rw [dg_v1]

/-- **The upward move by `3` towards the side `t`** shifts by less than `5/4`, outwards. -/
theorem dg_up (p : P) (O : Finset (P × Col)) (t : ℝ) (ht : t = 1 ∨ t = -1) :
    0 ≤ t * (upDest p O t 3 0 - p 0) ∧ t * (upDest p O t 3 0 - p 0) < 5 / 4 := by
  have ht2 : t * t = 1 := sq_sigma ht
  obtain ⟨hα0, hα1⟩ := dg_angle p O (-t)
  have hc : 0 < Real.cos (upAngle p O (-t)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsn : 0 ≤ Real.sin (upAngle p O (-t)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  have hc2 : (0.8525 : ℝ) ≤ Real.cos (upAngle p O (-t)) ^ 2 := by
    have h2 : Real.cos (Real.pi / 4) ≤ Real.cos (2 * upAngle p O (-t)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_four] at h2
    have h3 : (1.41 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    rw [Real.cos_sq]
    linarith
  have hsc := Real.sin_sq_add_cos_sq (upAngle p O (-t))
  have h12 : 12 * Real.sin (upAngle p O (-t)) < 5 * Real.cos (upAngle p O (-t)) := by
    by_contra hh
    have hh' := not_lt.1 hh
    have hm := mul_nonneg (sub_nonneg.2 hh')
      (show 0 ≤ 12 * Real.sin (upAngle p O (-t)) + 5 * Real.cos (upAngle p O (-t)) by linarith)
    nlinarith only [hm, hsc, hc2]
  unfold upDest
  split_ifs with h
  · rw [dg_v0]
    have e : t * (p 0 + t * (3 / Real.cos (upAngle p O (-t))) * Real.sin (upAngle p O (-t)) - p 0)
        = 3 * Real.sin (upAngle p O (-t)) / Real.cos (upAngle p O (-t)) := by
      linear_combination (3 * Real.sin (upAngle p O (-t)) / Real.cos (upAngle p O (-t))) * ht2
    rw [e]
    refine ⟨div_nonneg (by linarith) hc.le, ?_⟩
    rw [div_lt_iff₀ hc]
    linarith
  · rw [dg_v0]
    constructor <;> norm_num

/-- `topY` is between `L_p` and a bound of the arc robots. -/
theorem dg_topY (O : Finset (P × Col)) (s B : ℝ) (hB : pY O ≤ B)
    (h : ∀ x ∈ arcS O s, x.1 1 ≤ B) : pY O ≤ topY O s ∧ topY O s ≤ B := by
  unfold topY
  split_ifs with hn
  · exact ⟨le_max_left _ _, max_le hB (Finset.sup'_le _ _ fun x hx => h x hx)⟩
  · exact ⟨le_rfl, hB⟩

/-- **The third halting point `h3`** is strictly inside `S(t)`. -/
theorem dg_h3 {σ e c R Y T : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) (h1 : Y ≤ T)
    (h2 : T ≤ Y + R - 4) (hR : 7 ≤ R) :
    dist (flipX σ !₂[(σ * c + σ * e * Real.sqrt (R ^ 2 - (T - Y) ^ 2) + σ * c) / 2, T]) !₂[c, Y]
      < R := by
  have hss := sq_sigma hσ
  have hee := sq_sigma he
  have hT2 : (T - Y) ^ 2 ≤ (R - 4) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hS := Real.sq_sqrt (show 0 ≤ R ^ 2 - (T - Y) ^ 2 by nlinarith only [hT2, hR])
  set S := Real.sqrt (R ^ 2 - (T - Y) ^ 2)
  have hd : dist (flipX σ !₂[(σ * c + σ * e * S + σ * c) / 2, T]) !₂[c, Y] ^ 2 =
      S ^ 2 / 4 + (T - Y) ^ 2 := by
    rw [pc_dist_sq, flip_apply0, flip_apply1, dg_v0, dg_v1, dg_v0, dg_v1]
    have h0 : σ * ((σ * c + σ * e * S + σ * c) / 2) - c = e * S / 2 := by
      linear_combination (c + e * S / 2) * hss
    rw [h0]
    linear_combination (S ^ 2 / 4) * hee
  by_contra hh
  have hh' := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ R) (not_lt.1 hh) 2
  rw [hd, hS] at hh'
  nlinarith only [hh', hT2, hR]

/-- **The placing point `u_k`** is on `S(t)`. -/
theorem dg_h4 {σ e c R Y T : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) (h1 : Y ≤ T)
    (h2 : T ≤ Y + R - 4) (hR : 7 ≤ R) :
    dist (flipX σ !₂[σ * c + σ * e * Real.sqrt (R ^ 2 - (T + 3 - Y) ^ 2), T + 3]) !₂[c, Y] = R := by
  have hss := sq_sigma hσ
  have hee := sq_sigma he
  have hT2 : (T + 3 - Y) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hS := Real.sq_sqrt (show 0 ≤ R ^ 2 - (T + 3 - Y) ^ 2 by linarith)
  set S := Real.sqrt (R ^ 2 - (T + 3 - Y) ^ 2)
  have hd : dist (flipX σ !₂[σ * c + σ * e * S, T + 3]) !₂[c, Y] ^ 2 = R ^ 2 := by
    rw [pc_dist_sq, flip_apply0, flip_apply1, dg_v0, dg_v1, dg_v0, dg_v1]
    have h0 : σ * (σ * c + σ * e * S) - c = e * S := by
      linear_combination (c + e * S) * hss
    rw [h0]
    linear_combination (S ^ 2) * hee + hS
  have hD := dist_nonneg (x := flipX σ !₂[σ * c + σ * e * S, T + 3]) (y := (!₂[c, Y] : P))
  have hm : (dist (flipX σ !₂[σ * c + σ * e * S, T + 3]) !₂[c, Y] - R) *
      (dist (flipX σ !₂[σ * c + σ * e * S, T + 3]) !₂[c, Y] + R) = 0 := by
    linear_combination hd
  rcases mul_eq_zero.mp hm with h | h
  · linarith
  · linarith

/-- An open half plane is convex. -/
theorem dg_seg_lt {p q z : P} (α β γ : ℝ) (hp : α * p 0 + β * p 1 < γ)
    (hq : α * q 0 + β * q 1 < γ) (hz : z ∈ segment ℝ p q) : α * z 0 + β * z 1 < γ := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  show α * (u * p 0 + v * q 0) + β * (u * p 1 + v * q 1) < γ
  have e : u * γ + v * γ = γ := by rw [← add_mul, huv, one_mul]
  have h2 := mul_nonneg hv (sub_nonneg.2 hq.le)
  rcases hu.eq_or_lt with h0 | h0
  · have hv1 : v = 1 := by linarith
    rw [← h0, hv1]; linarith
  · have h1 := mul_pos h0 (sub_pos.2 hp)
    nlinarith only [h1, h2, e]

/-- A point of a segment between two points not below `c` is not below `c`. -/
theorem dg_seg_ge {p q z : P} {c : ℝ} (hp : c ≤ p 1) (hq : c ≤ q 1)
    (hz : z ∈ segment ℝ p q) : c ≤ z 1 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  show c ≤ u * p 1 + v * q 1
  have h1 := mul_le_mul_of_nonneg_left hp hu
  have h2 := mul_le_mul_of_nonneg_left hq hv
  have h3 : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  linarith

/-- One box of the region of a `move1` robot: side `e`, more than `A` below `L_p`, within `V` of
the centre line. -/
abbrev DgReg (c Y e A V : ℝ) (z : P) : Prop :=
  0 < e * (z 0 - c) ∧ z 1 + A < Y ∧ e * (z 0 - c) < V

/-- The two boxes of `DodgeLow`. -/
abbrev DgAW (R A V : ℝ) : Prop := (A = 5 ∧ V = R + 5 / 4) ∨ (A = 2 ∧ V = 5 * R / 8 + 5 / 4)

theorem dg_reg_seg {c Y e A V : ℝ} {p q z : P} (hp : DgReg c Y e A V p) (hq : DgReg c Y e A V q)
    (hz : z ∈ segment ℝ p q) : DgReg c Y e A V z := by
  obtain ⟨p1, p2, p3⟩ := hp
  obtain ⟨q1, q2, q3⟩ := hq
  have h1 := dg_seg_lt (-e) 0 (-e * c) (by linarith) (by linarith) hz
  have h2 := dg_seg_lt 0 1 (Y - A) (by linarith) (by linarith) hz
  have h3 := dg_seg_lt e 0 (V + e * c) (by linarith) (by linarith) hz
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## Run level -/

/-- Both pivots show `pivot` or `free`. -/
abbrev DgPF {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (s : ℕ) : Prop :=
  (colAt r s a = cPivot ∨ colAt r s a = cPrefree ∨ colAt r s a = cFree) ∧ (colAt r s b = cPivot ∨ colAt r s b = cPrefree ∨ colAt r s b = cFree)

theorem dg_pf_not {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {a b : Fin k}
    {s : ℕ} (h : DgPF r a b s) : ¬ (colAt r s a ∈ expFam ∨ colAt r s b ∈ expFam) := by
  obtain ⟨ha, hb⟩ := h
  rintro (hx | hx)
  · rcases ha with h | h | h <;> rw [h] at hx <;> exact absurd hx (by decide)
  · rcases hb with h | h | h <;> rw [h] at hx <;> exact absurd hx (by decide)

theorem dg_pf_of {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {a b : Fin k}
    {t₀ s : ℕ} (hP : PivPart r a b t₀ s)
    (h : ¬ (colAt r s a ∈ expFam ∨ colAt r s b ∈ expFam)) : DgPF r a b s :=
  ⟨dg_piv_cases _ hP.1 fun hx => h (Or.inl hx), dg_piv_cases _ hP.2.1 fun hx => h (Or.inr hx)⟩

/-- **One step of one robot**: unchanged, *Look*, *Compute*, progress or arrival. -/
theorem dg_rstep {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k) :
    (r.posAt (s + 1) l = r.posAt s l ∧ colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = (r.state s).phase l) ∨
    (r.ev s = .look l ∧ (r.state s).phase l = .idle ∧ r.posAt (s + 1) l = r.posAt s l ∧
        colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = .looked (r.adv s) (r.state s).seen) ∨
    (r.ev s = .compute l ∧ ∃ (a : PlaneAdv k) (cf : Fin k → P × Col),
        (r.state s).phase l = .looked a cf ∧
        r.posAt (s + 1) l = r.posAt s l ∧ (cf l).1 = r.posAt s l ∧ (cf l).2 = colAt r s l ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          colAt r (s + 1) l = (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∧
          (r.state (s + 1)).phase l = .moving (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2) ∨
    (∃ (y : P) (q : P), r.ev s = .progress l q ∧ (r.state s).phase l = .moving y ∧
        r.posAt (s + 1) l ∈ segment ℝ (r.posAt s l) y ∧ colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = .moving y) ∨
    (∃ y : P, r.ev s = .arrive l ∧ (r.state s).phase l = .moving y ∧ r.posAt (s + 1) l = y ∧
        colAt r (s + 1) l = colAt r s l ∧ (r.state (s + 1)).phase l = .idle) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgRstep.dup_rstep inst r d hadm s l

/-- **Pending target of a `dgFix` robot**: its own point. -/
theorem dg_fix_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t l (y : P), colAt r t l ∈ dgFix → (r.state t).phase l = .moving y → y = r.posAt t l := by
  intro t
  induction t with
  | zero =>
    intro l y _ h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro l y hc hph
    rcases dg_rstep inst r d hadm t l with ⟨hp, hcc, hp1⟩ | ⟨-, -, -, -, hp1⟩ |
      ⟨-, a, cf, -, hp, hcf, -, σ, hσ, hcn, hpn⟩ | ⟨y', q, -, hph0, hon, hcc, hp1⟩ |
        ⟨y', -, -, -, -, hp1⟩
    · rw [hp]; exact ih l y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · rw [hpn] at hph; cases hph
      rw [dg_fix_grule hσ _ _ _ (hcn ▸ hc), hcf, hp]
    · rw [hp1] at hph; cases hph
      have hy := ih l y (hcc ▸ hc) hph0
      rw [← hy, segment_same] at hon
      rw [Set.mem_singleton_iff.1 hon]
    · rw [hp1] at hph; cases hph

/-- A robot showing a colour of `dgFix` before and after a step without *Compute*, or computing,
does not move: here for a colour of `dgFix` at `s + 1`. -/
theorem dg_still {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k)
    (hc : colAt r (s + 1) l ∈ dgFix) : r.posAt (s + 1) l = r.posAt s l := by
  rcases dg_rstep inst r d hadm s l with ⟨hp, -, -⟩ | ⟨-, -, hp, -, -⟩ | ⟨-, a, cf, -, hp, -⟩ |
    ⟨y, q, -, hph0, hon, hcc, -⟩ | ⟨y, -, hph0, hp, hcc, -⟩
  · exact hp
  · exact hp
  · exact hp
  · rw [dg_fix_pending inst r d hadm s l y (hcc ▸ hc) hph0, segment_same] at hon
    exact Set.mem_singleton_iff.1 hon
  · rw [hp]; exact dg_fix_pending inst r d hadm s l y (hcc ▸ hc) hph0

theorem dg_cx {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    {s m : ℕ} (ha : r.posAt s a = r.posAt m a) (hb : r.posAt s b = r.posAt m b) :
    cxAt r a b s = cxAt r a b m ∧ radAt r a b s = radAt r a b m := by
  unfold cxAt radAt
  rw [ha, hb]
  exact ⟨rfl, rfl⟩

/-- Pivots showing `pivot`/`free` on `(m, s]` stay. -/
theorem dg_static {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (m s : ℕ)
    (hms : m ≤ s) : (∀ u, m < u → u ≤ s → DgPF r a b u) →
      r.posAt s a = r.posAt m a ∧ r.posAt s b = r.posAt m b := by
  induction s, hms using Nat.le_induction with
  | base => exact fun _ => ⟨rfl, rfl⟩
  | succ s hs ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun u hu hu' => h u hu (by omega)
    obtain ⟨ha, hb⟩ := h (s + 1) (by omega) le_rfl
    have ha' : colAt r (s + 1) a ∈ dgFix := by rcases ha with e | e | e <;> rw [e] <;> decide
    have hb' : colAt r (s + 1) b ∈ dgFix := by rcases hb with e | e | e <;> rw [e] <;> decide
    exact ⟨(dg_still inst r d hadm s a ha').trans h1, (dg_still inst r d hadm s b hb').trans h2⟩

/-- A held snapshot persists until the *Compute*. -/
theorem dg_persist {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (l : Fin k)
    (a' : PlaneAdv k) (cf : Fin k → P × Col) (m : ℕ) (h0 : (r.state m).phase l = .looked a' cf)
    (s : ℕ) (hms : m ≤ s) : (∀ v, m ≤ v → v < s → r.ev v ≠ .compute l) →
      (r.state s).phase l = .looked a' cf ∧ r.posAt s l = r.posAt m l ∧
        colAt r s l = colAt r m l :=
  MobilityMatters.Survey.MutualVisibility.Shared.DgSinceCommon.dup_persist inst r d hadm l a' cf m h0 s hms

/-- **From an idle *Look* at `m`** to any time before the *Compute*: the snapshot of `m` is held, at
the position and colour of `m`. -/
theorem dg_since {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (l : Fin k) (m : ℕ)
    (hev : r.ev m = .look l) (hid : (r.state m).phase l = .idle) (s : ℕ)
    (hnc : ∀ v, m < v → v < s → r.ev v ≠ .compute l) :
    ∀ u, m < u → u ≤ s → (r.state u).phase l = .looked (r.adv m) (r.state m).seen ∧
      r.posAt u l = r.posAt m l ∧ colAt r u l = colAt r m l :=
  MobilityMatters.Survey.MutualVisibility.Shared.DgSinceCommon.dup_since inst r d hadm l m hev hid s hnc

/-! ## Views -/

theorem dg_mem_view {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (m : ℕ) (i : Fin k) (σ : ℝ) :
    (flipX σ (r.posAt m i), colAt r m i) ∈ flipO σ (viewAt r m i) :=
  Finset.mem_image_of_mem (fun x : P × Col => (flipX σ x.1, x.2))
    ((Bridge.fb_mem_gviewF _ _ _).2 ⟨i, Or.inl rfl, rfl⟩)

theorem dg_view_cases {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {m : ℕ} {i : Fin k} {σ : ℝ} {x : P × Col} (hx : x ∈ flipO σ (viewAt r m i)) :
    ∃ j, x = (flipX σ (r.posAt m j), colAt r m j) := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hz
  exact ⟨j, rfl⟩

/-- Two pivots on one line. -/
theorem dg_pair (O : Finset (P × Col)) (A B : P × Col) (hAB : pivs O = {A, B})
    (hY : A.1 1 = B.1 1) :
    pY O = A.1 1 ∧ cx O = (A.1 0 + B.1 0) / 2 ∧ rad O = |A.1 0 - B.1 0| / 2 :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupDgRstep.dup_pair O A B hAB hY

/-! ## The window -/

/-- The data of the arranged window, with clause 8 of `DodgePart` up to `t + 1`. -/
structure DgW {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (a b : Fin k) (t₀ t : ℕ) : Prop where
  adm : RunAdmitted bhagatProg inst r d
  arr : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r a b t₀ s
  win : ∀ s, t₀ ≤ s → s ≤ t → Win r a b t₀ s
  ent : Entrants r {a, b} (t + 1)
  h8 : ∀ s, t₀ ≤ s → s ≤ t + 1 → (∃ l, colAt r s l ∈ dodgeFam) → DgPF r a b s

theorem dg_piv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : DgW inst r d a b t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) : PivPart r a b t₀ s := by
  obtain ⟨-, -, hP, -⟩ := W.arr s h0 hs
  exact hP

theorem dg_rad {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : DgW inst r d a b t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) : 7 ≤ radAt r a b s := by
  obtain ⟨-, -, -, -, -, hg, -⟩ := dg_piv W s h0 hs
  unfold radAt
  linarith

/-- **A two-pivot view** shows the line, the centre and the radius of the window. -/
theorem dg_view {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : DgW inst r d a b t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (i : Fin k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : TwoPiv (flipO σ (viewAt r m i))) :
    pY (flipO σ (viewAt r m i)) = lpY r a t₀ ∧
      cx (flipO σ (viewAt r m i)) = σ * cxAt r a b m ∧
      rad (flipO σ (viewAt r m i)) = radAt r a b m := by
  obtain ⟨-, -, hya, hyb, -, hg, -⟩ := dg_piv W m h0 hm
  set A : P × Col := (flipX σ (r.posAt m a), colAt r m a) with hAdef
  set B : P × Col := (flipX σ (r.posAt m b), colAt r m b) with hBdef
  have hsub : pivs (flipO σ (viewAt r m i)) ⊆ {A, B} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨j, rfl⟩ := dg_view_cases hx1
    by_cases hja : j = a
    · rw [hja]; exact Finset.mem_insert_self _ _
    by_cases hjb : j = b
    · rw [hjb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exfalso
    have hn : j ∉ ({a, b} : Finset (Fin k)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hja, hjb⟩
    exact W.ent m (by omega) j hn (Finset.mem_union_right _ hx2)
  have heq : pivs (flipO σ (viewAt r m i)) = {A, B} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hT.1]; exact Finset.card_le_two)
  have hy' : A.1 1 = B.1 1 := by
    simp only [hAdef, hBdef, flip_apply1]; rw [hya, hyb]
  obtain ⟨h1, h3, h4⟩ := dg_pair _ A B heq hy'
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; simp only [hAdef, flip_apply1]; exact hya
  · rw [h3]; simp only [hAdef, hBdef, flip_apply0]; unfold cxAt; ring
  · rw [h4]; simp only [hAdef, hBdef, flip_apply0]; unfold radAt
    rw [← mul_sub, abs_mul]
    rcases hσ with rfl | rfl <;> norm_num

/-- **The *Look* behind a held `align1`/`move1` output**: the pivots have not moved since, and the
robot was more than `8` below `L_p`, or more than `5` below it, off the centre line and within half
a radius of it. -/
theorem dg_hold {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : DgW inst r d a b t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (l : Fin k) (a' : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state s).phase l = .looked a' cf) (hc : colAt r s l = cOff ∨ colAt r s l = cMid)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hout : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col)) :
    ∃ m, t₀ ≤ m ∧ m < s ∧ cf = (r.state m).seen ∧ r.posAt s l = r.posAt m l ∧
      colAt r s l = colAt r m l ∧ r.posAt s a = r.posAt m a ∧ r.posAt s b = r.posAt m b ∧
      (r.posAt s l 1 + 8 < lpY r a t₀ ∨
        (r.posAt s l 1 + 5 < lpY r a t₀ ∧ 8 * |r.posAt s l 0 - cxAt r a b s| ≤ 5 * radAt r a b s ∧
          r.posAt s l 0 ≠ cxAt r a b s)) := by
  obtain ⟨-, -, -, -, -, hAH, -⟩ := W.win s h0 hs
  obtain ⟨m, h1, h2, hev, hid, hcf, hnc, -⟩ := hAH.2 l a' cf hph hc ⟨σ, hσ, hout⟩
  have hsince := dg_since inst r d W.adm l m hev hid s hnc
  obtain ⟨-, hpl, hcl⟩ := hsince s h2 le_rfl
  have hcm : colAt r m l = cOff ∨ colAt r m l = cMid := by rw [← hcl]; exact hc
  have hPF : ∀ u, m < u → u ≤ s → DgPF r a b u := by
    intro u hu hus
    refine dg_pf_of (dg_piv W u (by omega) (by omega)) fun hx => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEN, -⟩ := W.win u (by omega) (by omega)
    obtain ⟨g1, -, g3⟩ := hsince u hu hus
    have := (hEN hx l).2 _ _ g1 (by rw [g3]; exact hcm) σ hσ
    rw [hcf] at hout
    exact this hout
  obtain ⟨hpa, hpb⟩ := dg_static inst r d W.adm a b m s h2.le hPF
  have hcolm : ∀ j, colAt r (m + 1) j = colAt r m j := by
    intro j
    by_contra hne
    have he := (EntryLook.el_col (r.state m) (r.adv m) (r.ev m) j hne).1
    rw [hev] at he
    cases he
  have hPFm : DgPF r a b m := by
    have h := hPF (m + 1) (by omega) (by omega)
    rw [DgPF, hcolm a, hcolm b] at h
    exact h
  obtain ⟨hcx, hrad⟩ := dg_cx r a b hpa hpb
  refine ⟨m, h1, h2, hcf, hpl, hcl, hpa, hpb, ?_⟩
  rw [hpl, hcx, hrad]
  obtain ⟨-, -, -, -, hD, -⟩ := W.arr m h1 (by omega)
  obtain ⟨-, -, -, -, hOC, -⟩ := W.win m h1 (by omega)
  rcases hD.1 l hcm with h | ⟨h5, h | h⟩
  · exact Or.inl h
  · by_cases hx : r.posAt m l 0 = cxAt r a b m
    · exact Or.inl (hOC.1 (dg_pf_not hPFm) l hcm hx)
    · exact Or.inr ⟨h5, h, hx⟩
  · exact absurd h (dg_pf_not hPFm)

/-- **The *Look* behind a *Compute* of an aligning or dodging robot**: it was taken since `t₀`, in
the same colour, and the pivots have not moved since. -/
theorem dg_dsnap {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : DgW inst r d a b t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (l : Fin k) (a' : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state s).phase l = .looked a' cf) (hc : colAt r s l ∈ dodgeFam) :
    ∃ m, t₀ ≤ m ∧ m < s ∧ cf = (r.state m).seen ∧ r.posAt s l = r.posAt m l ∧
      colAt r s l = colAt r m l ∧ r.posAt s a = r.posAt m a ∧ r.posAt s b = r.posAt m b := by
  obtain ⟨hRW, -, -, -, -, -, hSn, -⟩ := W.arr s h0 hs
  rcases hSn l a' cf hph with ⟨m, h1, h2, hev, hid, hcf, hnc⟩ | ⟨h0', hnc⟩
  · have hsince := dg_since inst r d W.adm l m hev hid s hnc
    obtain ⟨-, hpl, hcl⟩ := hsince s h2 le_rfl
    have hPF : ∀ u, m < u → u ≤ s → DgPF r a b u := by
      intro u hu hus
      obtain ⟨-, -, g3⟩ := hsince u hu hus
      exact W.h8 u (by omega) (by omega) ⟨l, by rw [g3, ← hcl]; exact hc⟩
    obtain ⟨hpa, hpb⟩ := dg_static inst r d W.adm a b m s h2.le hPF
    exact ⟨m, h1, h2, hcf, hpl, hcl, hpa, hpb⟩
  · exfalso
    obtain ⟨-, -, g3⟩ := dg_persist inst r d W.adm l a' cf t₀ h0' s h0 hnc
    rw [g3] at hc
    rcases readyW_cols hRW l with e | e | e <;> rw [e] at hc <;> exact absurd hc (by decide)

/-- The outcomes of a *Compute* that ends in an aligning or dodging colour `nc`, from the colour
`oc` at `x`, with new target `y` (centre `c`, radius `R`, line `Y`). -/
abbrev DgOut (c R Y : ℝ) (oc nc : Col) (x y : P) : Prop :=
  (nc = oc ∧ y = x) ∨
  (nc = cMv1 ∧ ∃ e A V : ℝ, (e = 1 ∨ e = -1) ∧ DgAW R A V ∧ DgReg c Y e A V x ∧
    DgReg c Y e A V y) ∨
  ((nc = cAlign1 ∨ nc = cAlign1o) ∧ x 1 + 8 < Y ∧ y 1 = x 1 + 3) ∨
  ((oc = cAlign1 ∨ oc = cAlign1o) ∧ nc = cAlign2 ∧ y 1 = x 1 ∧ 2 * |y 0 - c| ≤ R ∧
    R ≤ 8 * |y 0 - c| ∧ 8 * |y 0 - c| ≤ 5 * R) ∨
  (nc = cMv2 ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * (x 0 - c) ∧ y = !₂[c + 3 * e, Y + 1]) ∨
  (oc = cMv2 ∧ nc = cMv3 ∧ Y ≤ y 1 ∧ dist y !₂[c, Y] < R) ∨
  (oc = cMv3 ∧ nc = cMv4 ∧ Y ≤ y 1 ∧ dist y !₂[c, Y] = R)

/-- *Compute* of an `off`/`mid` robot that starts to align or dodge. -/
theorem dg_comp_off {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : DgW inst r d a b t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (l : Fin k) (a' : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state s).phase l = .looked a' cf) (hp1 : (cf l).1 = r.posAt s l)
    (hc1 : (cf l).2 = colAt r s l) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hom : colAt r s l = cOff ∨ colAt r s l = cMid)
    (hnc : (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).1 ∈ dodgeFam) :
    DgOut (cxAt r a b s) (radAt r a b s) (lpY r a t₀) (colAt r s l)
      (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).1 (r.posAt s l)
      (flipX σ (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).2) := by
  have hss := sq_sigma hσ
  obtain ⟨hT, hlow, hsec, hsel⟩ := dg_off _ _ _ hom hnc
  have hout : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col) := by
    rw [hp1, hc1, gRule_eq]
    rcases hsel with ⟨-, hb⟩ | ⟨-, -, hb | hb⟩
    · rw [hb]; show cMv1 ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col); decide
    · rw [hb]; show cAlign1 ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col); decide
    · rw [hb]; show cAlign1o ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col); decide
  -- an aligning output comes from more than `8` below `L_p` (`AlignHist`)
  have h8 : (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).1 ∈
      ({cAlign1, cAlign1o} : Finset Col) → r.posAt s l 1 + 8 < lpY r a t₀ := by
    intro h
    obtain ⟨-, -, -, -, -, hAH, -⟩ := W.win s h0 hs
    obtain ⟨s₀, -, -, -, -, -, -, -, h9⟩ := hAH.2 l a' cf hph hom ⟨σ, hσ, hout⟩
    obtain ⟨g1, g2⟩ := h9 ⟨σ, hσ, by rw [hp1, hc1, gRule_eq]; exact h⟩
    rw [g1]
    exact g2 a (W.arr t₀ le_rfl (h0.trans hs)).1.1.2.1
  obtain ⟨m, h1, h2, hcf, hpl, hcl, hpa, hpb, hpos⟩ := dg_hold W s h0 hs l a' cf hph hom σ hσ hout
  have hO : gviewF cf l = viewAt r m l := by rw [hcf]; rfl
  rw [hO] at hT hlow hsec hsel h8 ⊢
  obtain ⟨hpY, hcx, hrad⟩ := dg_view W m h1 (by omega) l hσ hT
  obtain ⟨hcs, hrs⟩ := dg_cx r a b hpa hpb
  rw [← hcs] at hcx
  rw [← hrs] at hrad
  have hR := dg_rad W s h0 hs
  have hmem := dg_mem_view r m l σ
  rw [← hpl] at hmem
  generalize hOO : flipO σ (viewAt r m l) = O at hT hlow hsec hsel hpY hcx hrad hmem h8 ⊢
  generalize cxAt r a b s = c at hcx hpos ⊢
  generalize radAt r a b s = R at hrad hpos hR ⊢
  generalize lpY r a t₀ = Y at hpY hpos h8 ⊢
  generalize hx : r.posAt s l = x at hlow hsec hsel hpos hmem h8 ⊢
  rcases hsel with ⟨hS, hb⟩ | ⟨hS, -, hb⟩
  · rw [hb]
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    obtain ⟨hne, hlt, -⟩ := hS
    have hp0 : flipX σ x 0 - cx O = σ * x 0 - σ * c := by rw [flip_apply0, hcx]
    rw [hp0] at hne hlt
    have hxc : x 0 ≠ c := by
      intro h
      apply hne
      rw [h, sub_self]
      simp [sgn]
    obtain ⟨e, he, hex⟩ := dg_side hxc
    have hsg := dg_sgn hσ he hex
    rw [hsg, flip_apply0] at hlt
    show ∃ e A V : ℝ, (e = 1 ∨ e = -1) ∧ DgAW R A V ∧ DgReg c Y e A V x ∧
      DgReg c Y e A V (flipX σ (upDest' (flipX σ x) O (sgn (flipX σ x 0 - cx O)) 3))
    rw [hp0, hsg]
    have hse := dg_pm hσ he
    have hpx := dg_pivX O hse
    rw [hcx, hrad] at hpx
    have hid : σ * e * (σ * x 0 - pivX O (σ * e)) =
        e * (x 0 - c) - σ * e * (pivX O (σ * e) - σ * c) := by
      linear_combination (e * x 0 - e * c) * hss
    have hlt' : e * (x 0 - c) < R := by linarith
    have u1 := UpAngleFeas.upDest'_y (flipX σ x) O (σ * e) (h := 3) (by norm_num)
    obtain ⟨u2, u3⟩ := UpAngleFeas.upDest'_shift (flipX σ x) O hse
    rw [flip_apply1] at u1
    rw [flip_apply0] at u2 u3
    generalize upDest' (flipX σ x) O (σ * e) 3 = u at u1 u2 u3 ⊢
    have hy0 : e * (flipX σ u 0 - c) = σ * e * (u 0 - σ * x 0) + e * (x 0 - c) := by
      rw [flip_apply0]
      linear_combination (e * x 0) * hss
    have hy1 : flipX σ u 1 = x 1 + 3 := by rw [flip_apply1, u1]
    rcases hpos with h8 | ⟨h5, h2', -⟩
    · exact ⟨e, 5, R + 5 / 4, he, Or.inl ⟨rfl, rfl⟩, ⟨hex, by linarith, by linarith⟩,
        ⟨by rw [hy0]; linarith, by rw [hy1]; linarith, by rw [hy0]; linarith⟩⟩
    · rw [dg_abs he hex] at h2'
      exact ⟨e, 2, 5 * R / 8 + 5 / 4, he, Or.inr ⟨rfl, rfl⟩, ⟨hex, by linarith, by linarith⟩,
        ⟨by rw [hy0]; linarith, by rw [hy1]; linarith, by rw [hy0]; linarith⟩⟩
  · have hy : flipX σ (upDest (flipX σ x) O (alignSide (flipX σ x) O) 3) 1 = x 1 + 3 := by
      rw [flip_apply1, dg_up1, flip_apply1]
    rcases hb with hb | hb <;> rw [hb] at h8 ⊢
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, h8 (by simp), hy⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, h8 (by simp), hy⟩))

/-- *Compute* of an aligning or dodging robot that stays aligning or dodging. -/
theorem dg_comp_mv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : DgW inst r d a b t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (l : Fin k) (a' : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state s).phase l = .looked a' cf) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hom : (colAt r s l = cAlign1 ∨ colAt r s l = cAlign1o) ∨ colAt r s l = cMv1 ∨
      colAt r s l = cMv2 ∨ colAt r s l = cMv3) :
    DgOut (cxAt r a b s) (radAt r a b s) (lpY r a t₀) (colAt r s l)
      (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).1 (r.posAt s l)
      (flipX σ (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).2) := by
  have hss := sq_sigma hσ
  have hdf : colAt r s l ∈ dodgeFam := by
    rcases hom with (h | h) | h | h | h <;> rw [h] <;> decide
  obtain ⟨m, h1, h2, hcf, hpl, hcl, hpa, hpb⟩ := dg_dsnap W s h0 hs l a' cf hph hdf
  have hO : gviewF cf l = viewAt r m l := by rw [hcf]; rfl
  rw [hO]
  obtain ⟨hcs, hrs⟩ := dg_cx r a b hpa hpb
  have hR := dg_rad W s h0 hs
  have hview := fun hT => dg_view W m h1 (by omega) l hσ hT
  rw [← hcs, ← hrs] at hview
  -- the side of a dodging robot and the arc robots of that side
  have hside : colAt r s l ∈ mvFam → TwoPiv (flipO σ (viewAt r m l)) → ∃ e : ℝ,
      (e = 1 ∨ e = -1) ∧ 0 < e * (r.posAt s l 0 - cxAt r a b s) ∧
      sgn (flipX σ (r.posAt s l) 0 - cx (flipO σ (viewAt r m l))) = σ * e ∧
      lpY r a t₀ ≤ topY (flipO σ (viewAt r m l)) (σ * e) ∧
      topY (flipO σ (viewAt r m l)) (σ * e) ≤ lpY r a t₀ + radAt r a b s - 4 := by
    intro hmv hT
    obtain ⟨hpY, hcx, hrad⟩ := hview hT
    obtain ⟨-, -, -, hDE, -⟩ := W.win m h1 (by omega)
    obtain ⟨e, he, hpe, -, hv⟩ := hDE l (by rw [← hcl]; exact hmv)
    rw [← hpl, ← hcs] at hpe
    rw [← hcs, ← hrs] at hv
    refine ⟨e, he, hpe, ?_, ?_⟩
    · rw [flip_apply0, hcx]; exact dg_sgn hσ he hpe
    · rw [← hpY]
      refine dg_topY _ _ _ (by linarith) fun x hx => ?_
      obtain ⟨hx1, hx2, hx3, -⟩ := Finset.mem_filter.1 hx
      obtain ⟨j, rfl⟩ := dg_view_cases hx1
      have hx3' : 0 < σ * e * (flipX σ (r.posAt m j) 0 - cx (flipO σ (viewAt r m l))) := hx3
      rw [flip_apply0, hcx] at hx3'
      have hid : σ * e * (σ * r.posAt m j 0 - σ * cxAt r a b s) =
          e * (r.posAt m j 0 - cxAt r a b s) := by
        linear_combination (e * r.posAt m j 0 - e * cxAt r a b s) * hss
      rw [hid] at hx3'
      have := hv j hx2 hx3'
      show flipX σ (r.posAt m j) 1 ≤ _
      rw [flip_apply1, hpY]
      linarith
  rcases hom with h | h | h | h
  · rcases dg_al1 (flipX σ (r.posAt s l)) _ h (flipO σ (viewAt r m l)) with ⟨hT, hb⟩ | hb
    · rw [hb]
      obtain ⟨hpY, hcx, hrad⟩ := hview hT
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl, ?_, ?_⟩)))
      · show flipX σ !₂[_, flipX σ (r.posAt s l) 1] 1 = _
        rw [flip_apply1, dg_v1, flip_apply1]
      · show 2 * |flipX σ !₂[_, _] 0 - _| ≤ radAt r a b s ∧
          radAt r a b s ≤ 8 * |flipX σ !₂[_, _] 0 - _| ∧ 8 * |flipX σ !₂[_, _] 0 - _| ≤ _
        rw [flip_apply0, dg_v0]
        have hR0 : 0 ≤ radAt r a b s := by linarith
        rcases dg_pivX2 (flipO σ (viewAt r m l))
          (alignTgt (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (viewAt r m l))) with hq | hq
        · rw [hq, hcx, hrad, dg_half_eq hσ, abs_of_nonneg hR0]; refine ⟨?_, ?_, ?_⟩ <;> linarith
        · rw [hq, hcx, hrad, dg_half_eq hσ, abs_neg, abs_of_nonneg hR0]
          refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rw [hb]
      exact Or.inl ⟨rfl, Bridge.fb_flip_flip hσ _⟩
  · rw [h] at hside ⊢
    rcases dg_mv1 (flipX σ (r.posAt s l)) (flipO σ (viewAt r m l)) with ⟨hT, hb⟩ | hb
    · rw [hb]
      obtain ⟨hpY, hcx, hrad⟩ := hview hT
      obtain ⟨e, he, hpe, hsg, -, -⟩ := hside (by decide) hT
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e, he, hpe, ?_⟩))))
      rw [hsg]
      apply dg_ext
      · show flipX σ !₂[_, _] 0 = _
        rw [flip_apply0, dg_v0, dg_v0, hcx]
        linear_combination (cxAt r a b s + 3 * e) * hss
      · show flipX σ !₂[_, _] 1 = _
        rw [flip_apply1, dg_v1, dg_v1, hpY]
    · rw [hb]
      exact Or.inl ⟨rfl, Bridge.fb_flip_flip hσ _⟩
  · rw [h] at hside ⊢
    rcases dg_mv2 (flipX σ (r.posAt s l)) (flipO σ (viewAt r m l)) with ⟨hT, hb⟩ | hb
    · rw [hb]
      obtain ⟨hpY, hcx, hrad⟩ := hview hT
      obtain ⟨e, he, hpe, hsg, hT1, hT2⟩ := hside (by decide) hT
      rw [hsg]
      have hT1' : lpY r a t₀ ≤ h3Y (flipO σ (viewAt r m l)) (σ * e) := hT1.trans (le_max_left _ _)
      have hT2' : h3Y (flipO σ (viewAt r m l)) (σ * e) ≤ lpY r a t₀ + radAt r a b s - 4 :=
        max_le hT2 (by rw [hpY]; linarith)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩)))))
      · show _ ≤ flipX σ !₂[_, _] 1
        rw [flip_apply1, dg_v1]; exact hT1'
      · show dist (flipX σ !₂[_, _]) _ < _
        unfold arcX
        rw [hcx, hrad, hpY]
        exact dg_h3 hσ he hT1' hT2' hR
    · rw [hb]
      exact Or.inl ⟨rfl, Bridge.fb_flip_flip hσ _⟩
  · rw [h] at hside ⊢
    rcases dg_mv3 (flipX σ (r.posAt s l)) (flipO σ (viewAt r m l)) with ⟨hT, hb⟩ | hb
    · rw [hb]
      obtain ⟨hpY, hcx, hrad⟩ := hview hT
      obtain ⟨e, he, hpe, hsg, hT1, hT2⟩ := hside (by decide) hT
      rw [hsg]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_⟩)))))
      · show _ ≤ flipX σ !₂[_, _] 1
        rw [flip_apply1, dg_v1]; linarith
      · show dist (flipX σ !₂[_, _]) _ = _
        unfold arcX
        rw [hcx, hrad, hpY]
        exact dg_h4 hσ he hT1 hT2 hR
    · rw [hb]
      exact Or.inl ⟨rfl, Bridge.fb_flip_flip hσ _⟩

/-- **One step of a robot that is aligning or dodging at `s + 1`**: it rests, or it advances
towards its pending target, or it computes in place. -/
theorem dg_step {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : DgW inst r d a b t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (l : Fin k) (hc : colAt r (s + 1) l ∈ dodgeFam) :
    (colAt r (s + 1) l = colAt r s l ∧ r.posAt (s + 1) l = r.posAt s l ∧
      (∀ y : P, (r.state (s + 1)).phase l = .moving y → (r.state s).phase l = .moving y) ∧
      ((∀ y : P, (r.state (s + 1)).phase l ≠ .moving y) →
        ∀ y : P, (r.state s).phase l ≠ .moving y)) ∨
    (colAt r (s + 1) l = colAt r s l ∧ ∃ y : P, (r.state s).phase l = .moving y ∧
      r.posAt (s + 1) l ∈ segment ℝ (r.posAt s l) y ∧
      (∀ y' : P, (r.state (s + 1)).phase l = .moving y' → y' = y) ∧
      ((∀ y' : P, (r.state (s + 1)).phase l ≠ .moving y') → r.posAt (s + 1) l = y)) ∨
    ((∀ y : P, (r.state s).phase l ≠ .moving y) ∧ r.posAt (s + 1) l = r.posAt s l ∧
      ∃ y : P, (∀ y' : P, (r.state (s + 1)).phase l = .moving y' → y' = y) ∧
        (r.state (s + 1)).phase l = .moving y ∧
        DgOut (cxAt r a b s) (radAt r a b s) (lpY r a t₀) (colAt r s l) (colAt r (s + 1) l)
          (r.posAt s l) y) := by
  rcases dg_rstep inst r d W.adm s l with ⟨hp, hcc, hp1⟩ | ⟨-, hi, hp, hcc, hp1⟩ |
    ⟨-, a', cf, hph, hp, hcf, hcl, σ, hσ, hcn, hpn⟩ | ⟨y, q, -, hph, hon, hcc, hp1⟩ |
      ⟨y, -, hph, hp, hcc, hp1⟩
  · left
    exact ⟨hcc, hp, fun y hy => hp1 ▸ hy, fun hn y hy => hn y (hp1.trans hy)⟩
  · left
    refine ⟨hcc, hp, fun y hy => ?_, fun _ y hy => ?_⟩
    · rw [hp1] at hy; cases hy
    · rw [hi] at hy; cases hy
  · right; right
    refine ⟨fun y hy => ?_, hp, _, fun y' hy' => ?_, hpn, ?_⟩
    · rw [hph] at hy; cases hy
    · rw [hpn] at hy'; cases hy'; rfl
    · rw [hcn] at hc ⊢
      rw [hcf, hcl, gRule_eq] at hc ⊢
      have hc' : (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).1 ∈
        dodgeFam := hc
      rcases dg_src _ _ _ hc' with h | h | h
      · exact dg_comp_off W s h0 hs l a' cf hph hcf hcl σ hσ (Or.inl h) hc'
      · exact dg_comp_off W s h0 hs l a' cf hph hcf hcl σ hσ (Or.inr h) hc'
      · exact dg_comp_mv W s h0 hs l a' cf hph σ hσ h
  · right; left
    refine ⟨hcc, y, hph, hon, fun y' hy' => ?_, fun hn => absurd hp1 (hn y)⟩
    rw [hp1] at hy'; cases hy'; rfl
  · right; left
    refine ⟨hcc, y, hph, by rw [hp]; exact right_mem_segment ℝ _ _, fun y' hy' => ?_,
      fun _ => hp⟩
    rw [hp1] at hy'; cases hy'

/-- Centre and radius are unchanged by a step after which a dodging colour shows. -/
theorem dg_same {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : DgW inst r d a b t₀ t) (s : ℕ)
    (hPF : DgPF r a b (s + 1)) :
    cxAt r a b (s + 1) = cxAt r a b s ∧ radAt r a b (s + 1) = radAt r a b s := by
  obtain ⟨ha, hb⟩ := dg_static inst r d W.adm a b s (s + 1) (by omega)
    (fun u hu hu' => by rw [show u = s + 1 by omega]; exact hPF)
  exact dg_cx r a b ha hb

/-- **The region of a `move1` robot**, stronger than `DodgeLow`: its position and its pending target
are in one box, on one side. -/
def DgMv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ s : ℕ) : Prop :=
  ∀ l, colAt r s l = cMv1 → ∃ e A V : ℝ, (e = 1 ∨ e = -1) ∧ DgAW (radAt r a b s) A V ∧
    DgReg (cxAt r a b s) (lpY r a t₀) e A V (r.posAt s l) ∧
      ∀ y : P, (r.state s).phase l = .moving y → DgReg (cxAt r a b s) (lpY r a t₀) e A V y

theorem dg_mv_step {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : DgW inst r d a b t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (hM : DgMv r a b t₀ s) : DgMv r a b t₀ (s + 1) := by
  intro l hl
  have hdf : colAt r (s + 1) l ∈ dodgeFam := by rw [hl]; decide
  obtain ⟨hcx, hrad⟩ := dg_same W s (W.h8 (s + 1) (by omega) (by omega) ⟨l, hdf⟩)
  rw [hcx, hrad]
  rcases dg_step W s h0 hs l hdf with ⟨hcc, hp, hm1, -⟩ | ⟨hcc, y, hy, hseg, hm1, -⟩ |
    ⟨hnm, hp, y, hm1, -, hout⟩
  · obtain ⟨e, A, V, he, hAW, q1, q2⟩ := hM l (hcc.symm.trans hl)
    exact ⟨e, A, V, he, hAW, by rw [hp]; exact q1, fun y hy => q2 y (hm1 y hy)⟩
  · obtain ⟨e, A, V, he, hAW, q1, q2⟩ := hM l (hcc.symm.trans hl)
    exact ⟨e, A, V, he, hAW, dg_reg_seg q1 (q2 y hy) hseg,
      fun y' hy' => by rw [hm1 y' hy']; exact q2 y hy⟩
  · rw [hp]
    rcases hout with ⟨hcc, hyx⟩ | ⟨-, e, A, V, he, hAW, q1, q2⟩ | ⟨hn | hn, -⟩ | ⟨-, hn, -⟩ | ⟨hn, -⟩ |
      ⟨-, hn, -⟩ | ⟨-, hn, -⟩
    · obtain ⟨e, A, V, he, hAW, q1, -⟩ := hM l (hcc.symm.trans hl)
      exact ⟨e, A, V, he, hAW, q1, fun y' hy' => by rw [hm1 y' hy', hyx]; exact q1⟩
    · exact ⟨e, A, V, he, hAW, q1, fun y' hy' => by rw [hm1 y' hy']; exact q2⟩
    all_goals exact absurd (hl.symm.trans hn) (by decide)

/-- The region gives `DodgeLow`. -/
theorem dg_low {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {a b : Fin k}
    {t₀ s : ℕ} {e A V : ℝ} {z : P} (he : e = 1 ∨ e = -1) (hAW : DgAW (radAt r a b s) A V)
    (h : DgReg (cxAt r a b s) (lpY r a t₀) e A V z) : DodgeLow r a b t₀ s z := by
  obtain ⟨h1, h2, h3⟩ := h
  have habs := dg_abs he h1
  refine ⟨by rw [habs]; exact h1, ?_⟩
  rw [habs]
  rcases hAW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨h2, h3⟩
  · exact Or.inr ⟨h2, by linarith⟩

/-- **Clause 1** of `DodgePart` at `t + 1`: the `off`/`mid` robots. -/
theorem dg_clause1 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : DgW inst r d a b t₀ t) (ht : t₀ ≤ t)
    (hpiv : PivPart r a b t₀ (t + 1)) (l : Fin k)
    (hl : colAt r (t + 1) l = cOff ∨ colAt r (t + 1) l = cMid) :
    r.posAt (t + 1) l 1 + 8 < lpY r a t₀ ∨
      (r.posAt (t + 1) l 1 + 5 < lpY r a t₀ ∧
        (8 * |r.posAt (t + 1) l 0 - cxAt r a b (t + 1)| ≤ 5 * radAt r a b (t + 1) ∨
          colAt r (t + 1) a ∈ expFam ∨ colAt r (t + 1) b ∈ expFam)) := by
  obtain ⟨-, -, hP, -, hD, hE, -, -⟩ := W.arr t ht le_rfl
  obtain ⟨hD1, hD2, hD3, -⟩ := hD
  have hfix : colAt r (t + 1) l ∈ dgFix := by rcases hl with h | h <;> rw [h] <;> decide
  have hpos := dg_still inst r d W.adm t l hfix
  have hsrc : (colAt r t l = cOff ∨ colAt r t l = cMid) ∨
      (colAt r t l = cAlign2 ∧ ∀ y : P, (r.state t).phase l ≠ .moving y) := by
    rcases dg_rstep inst r d W.adm t l with ⟨-, hcc, -⟩ | ⟨-, -, -, hcc, -⟩ |
      ⟨-, a', cf, hph, -, -, hcl, σ, -, hcn, -⟩ | ⟨y, q, -, -, -, hcc, -⟩ | ⟨y, -, -, -, hcc, -⟩
    · exact Or.inl (hcc ▸ hl)
    · exact Or.inl (hcc ▸ hl)
    · rw [hcn, hcl, gRule_eq] at hl
      have hl' : (bRule (flipX σ (cf l).1) (colAt r t l) (flipO σ (gviewF cf l))).1 ∈
          ({cOff, cMid} : Finset Col) := by
        rcases hl with h | h
        · exact Finset.mem_insert.2 (Or.inl h)
        · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h))
      rcases dg_off_src _ _ _ hl' with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · refine Or.inr ⟨h, fun y hy => ?_⟩
        rw [hph] at hy; cases hy
    · exact Or.inl (hcc ▸ hl)
    · exact Or.inl (hcc ▸ hl)
  rw [hpos]
  by_cases hX : colAt r (t + 1) a ∈ expFam ∨ colAt r (t + 1) b ∈ expFam
  · rcases hsrc with h | ⟨h, -⟩
    · rcases hD1 l h with h8 | ⟨h5, -⟩
      · exact Or.inl h8
      · exact Or.inr ⟨h5, Or.inr hX⟩
    · exact Or.inr ⟨(hD2 l (Or.inr (Or.inl h))).1, Or.inr hX⟩
  · have hPF := dg_pf_of hpiv hX
    obtain ⟨hcx, hrad⟩ := dg_same W t hPF
    rw [hcx, hrad]
    rcases hsrc with h | ⟨h, hnm⟩
    · rcases hD1 l h with h8 | ⟨h5, h' | hXt⟩
      · exact Or.inl h8
      · exact Or.inr ⟨h5, Or.inl h'⟩
      · by_cases h8 : r.posAt t l 1 + 8 < lpY r a t₀
        · exact Or.inl h8
        refine Or.inr ⟨h5, Or.inl ?_⟩
        obtain ⟨cx0, R0, e, hR0, he, hpp, -, -, -, hoff⟩ := hE hXt
        have hl0 := (hoff l h (not_lt.1 h8)).1
        -- the colours of the pivots before the step
        have hcol : ∀ p, colAt r t p ∈ pivFam →
            (colAt r (t + 1) p = cPivot ∨ colAt r (t + 1) p = cPrefree ∨ colAt r (t + 1) p = cFree) →
            colAt r t p = cPivot ∨ (colAt r t p = cPrefree ∨ colAt r t p = cFree) ∨ colAt r t p = cExpanded := by
          intro p hp hp1
          by_cases hx : colAt r t p ∈ expFam
          · refine Or.inr (Or.inr ?_)
            rcases dg_rstep inst r d W.adm t p with ⟨-, hcc, -⟩ | ⟨-, -, -, hcc, -⟩ |
              ⟨-, a', cf, hph, -, -, hcl, σ, -, hcn, -⟩ | ⟨y, q, -, -, -, hcc, -⟩ |
                ⟨y, -, -, -, hcc, -⟩
            pick_goal 3
            · rw [hcn, hcl, gRule_eq] at hp1
              refine exp_exit (flipX σ (cf p).1) _ (flipO σ (gviewF cf p)) hx ?_
              have hp1' : (bRule (flipX σ (cf p).1) (colAt r t p) (flipO σ (gviewF cf p))).1 =
                  cPivot ∨ (bRule (flipX σ (cf p).1) (colAt r t p) (flipO σ (gviewF cf p))).1 =
                  cPrefree ∨ (bRule (flipX σ (cf p).1) (colAt r t p) (flipO σ (gviewF cf p))).1 =
                  cFree := hp1
              rcases hp1' with h | h | h <;> rw [h] <;> decide
            all_goals
              rw [← hcc] at hx
              rcases hp1 with h | h | h <;> rw [h] at hx <;> exact absurd hx (by decide)
          · rcases dg_piv_cases _ hp hx with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        have hca' := hcol a hP.1 hPF.1
        have hcb' := hcol b hP.2.1 hPF.2
        have hA2 : e * (r.posAt t a 0 - cx0) = 2 * R0 := by
          obtain ⟨-, -, -, -, hEd, hPv⟩ := hpp a b e (Or.inl ⟨rfl, rfl, rfl⟩)
          rcases hca' with h | h | h
          · rcases hPv (Or.inl h) with ⟨-, hq⟩ | ⟨h2, -⟩
            · exfalso
              rcases hcb' with h' | (h' | h') | h' <;> rw [h'] at hq <;> exact absurd hq (by decide)
            · exact h2
          · rcases hPv (Or.inr h) with ⟨-, hq⟩ | ⟨h2, -⟩
            · exfalso
              rcases hcb' with h' | (h' | h') | h' <;> rw [h'] at hq <;> exact absurd hq (by decide)
            · exact h2
          · exact hEd h
        have hB2 : -e * (r.posAt t b 0 - cx0) = 2 * R0 := by
          obtain ⟨-, -, -, -, hEd, hPv⟩ := hpp b a (-e) (Or.inr ⟨rfl, rfl, rfl⟩)
          rcases hcb' with h | h | h
          · rcases hPv (Or.inl h) with ⟨-, hq⟩ | ⟨h2, -⟩
            · exfalso
              rcases hca' with h' | (h' | h') | h' <;> rw [h'] at hq <;> exact absurd hq (by decide)
            · exact h2
          · rcases hPv (Or.inr h) with ⟨-, hq⟩ | ⟨h2, -⟩
            · exfalso
              rcases hca' with h' | (h' | h') | h' <;> rw [h'] at hq <;> exact absurd hq (by decide)
            · exact h2
          · exact hEd h
        have hcx0 : cxAt r a b t = cx0 := by
          unfold cxAt
          rcases he with rfl | rfl <;> linarith
        have hrad0 : radAt r a b t = 2 * R0 := by
          unfold radAt
          rcases he with rfl | rfl
          · rw [show r.posAt t a 0 - r.posAt t b 0 = 4 * R0 by linarith,
              abs_of_pos (by linarith)]
            ring
          · rw [show r.posAt t a 0 - r.posAt t b 0 = -(4 * R0) by linarith,
              abs_of_neg (by linarith)]
            ring
        rw [hcx0, hrad0]
        linarith
    · exact Or.inr ⟨(hD2 l (Or.inr (Or.inl h))).1, Or.inl ((hD3 l h).2.2.2 hnm).2⟩

/-- **#3797 piece**: the clauses of the intermediate, aligning and dodging robots `DodgePart` is kept by one step from a weak ready cut. -/
theorem arr_dodge (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1))
    (hpiv : PivPart r x y t₀ (t + 1))
    (hrest : RestPart r x y t₀ (t + 1)) (hX : ExpNoDodge r x y (t + 1)) :
    DodgePart r x y t₀ (t + 1) := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  have _hinv := hinv
  have _hrest := hrest
  have h8 : ∀ s, t₀ ≤ s → s ≤ t + 1 → (∃ l, colAt r s l ∈ dodgeFam) → DgPF r x y s := by
    intro s h0 hs hex
    rcases Nat.lt_or_eq_of_le hs with h | rfl
    · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 (by omega)
      exact hD.2.2.2.2.2.2.2 hex
    · obtain ⟨l, hl⟩ := hex
      exact dg_pf_of hpiv fun hx => (hX hx l).1 hl
  have W : DgW inst r d x y t₀ t := ⟨hadm, hH, hWin, hent, h8⟩
  have hR := dg_rad W t ht le_rfl
  obtain ⟨-, -, -, -, hD, -⟩ := hH t ht le_rfl
  obtain ⟨-, hD2, hD3, -, hD5, hD6, hD7, -⟩ := hD
  have hM : ∀ s, t₀ ≤ s → s ≤ t + 1 → DgMv r x y t₀ s := by
    intro s h0
    induction s, h0 using Nat.le_induction with
    | base =>
      intro _ l hl
      exfalso
      rcases readyW_cols (hH t₀ le_rfl ht).1 l with e | e | e <;> rw [e] at hl <;>
        exact absurd hl (by decide)
    | succ s h0 ih =>
      intro hs
      exact dg_mv_step W s h0 (by omega) (ih (by omega))
  have hsame : ∀ l, colAt r (t + 1) l ∈ dodgeFam →
      cxAt r x y (t + 1) = cxAt r x y t ∧ radAt r x y (t + 1) = radAt r x y t :=
    fun l hl => dg_same W t (h8 (t + 1) (by omega) le_rfl ⟨l, hl⟩)
  refine ⟨fun l hl => dg_clause1 W ht hpiv l hl, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_,
    fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun h => h8 (t + 1) (by omega) le_rfl h⟩
  · -- clause 2: the aligning robots are more than `5` below `L_p`
    have hdf : colAt r (t + 1) l ∈ dodgeFam := by rcases hl with h | h | h <;> rw [h] <;> decide
    rcases dg_step W t ht le_rfl l hdf with ⟨hcc, hp, hm1, -⟩ | ⟨hcc, y', hy, hseg, hm1, -⟩ |
      ⟨hnm, hp, y', hm1, -, hout⟩
    · obtain ⟨q1, q2⟩ := hD2 l (hcc ▸ hl)
      exact ⟨by rw [hp]; exact q1, fun z hz => q2 z (hm1 z hz)⟩
    · obtain ⟨q1, q2⟩ := hD2 l (hcc ▸ hl)
      have q3 := q2 y' hy
      have h1 := dg_seg_lt 0 1 (lpY r x t₀ - 5) (by linarith) (by linarith) hseg
      exact ⟨by linarith, fun z hz => by rw [hm1 z hz]; exact q3⟩
    · rw [hp]
      rcases hout with ⟨hcc, hyx⟩ | ⟨hn, -⟩ | ⟨-, h1, h2⟩ | ⟨ho, -, h1, -⟩ | ⟨hn, -⟩ | ⟨-, hn, -⟩ |
        ⟨-, hn, -⟩
      · obtain ⟨q1, -⟩ := hD2 l (hcc ▸ hl)
        exact ⟨q1, fun z hz => by rw [hm1 z hz, hyx]; exact q1⟩
      · exfalso
        rcases hl with h | h | h <;> exact absurd (h.symm.trans hn) (by decide)
      · exact ⟨by linarith, fun z hz => by rw [hm1 z hz, h2]; linarith⟩
      · obtain ⟨q1, -⟩ := hD2 l (ho.elim Or.inl fun h => Or.inr (Or.inr h))
        exact ⟨q1, fun z hz => by rw [hm1 z hz, h1]; exact q1⟩
      all_goals
        exfalso
        rcases hl with h | h | h <;> exact absurd (h.symm.trans hn) (by decide)
  · -- clause 3: `align2`
    have hdf : colAt r (t + 1) l ∈ dodgeFam := by rw [hl]; decide
    obtain ⟨hcx, hrad⟩ := hsame l hdf
    rw [hcx, hrad]
    rcases dg_step W t ht le_rfl l hdf with ⟨hcc, hp, hm1, hm2⟩ | ⟨hcc, y', hy, hseg, hm1, hm2⟩ |
      ⟨hnm, hp, y', hm1, hmv, hout⟩
    · obtain ⟨q1, q2, q3, q4⟩ := hD3 l (hcc.symm.trans hl)
      exact ⟨fun z hz => q1 z (hm1 z hz), fun hn => by rw [hp]; exact q2 (hm2 hn),
        fun z hz => q3 z (hm1 z hz), fun hn => by rw [hp]; exact q4 (hm2 hn)⟩
    · obtain ⟨q1, -, q3, -⟩ := hD3 l (hcc.symm.trans hl)
      exact ⟨fun z hz => by rw [hm1 z hz]; exact q1 y' hy, fun hn => by rw [hm2 hn]; exact q1 y' hy,
        fun z hz => by rw [hm1 z hz]; exact q3 y' hy, fun hn => by rw [hm2 hn]; exact q3 y' hy⟩
    · have key : 2 * |y' 0 - cxAt r x y t| ≤ radAt r x y t ∧
          (radAt r x y t ≤ 8 * |y' 0 - cxAt r x y t| ∧
            8 * |y' 0 - cxAt r x y t| ≤ 5 * radAt r x y t) := by
        rcases hout with ⟨hcc, hyx⟩ | ⟨hn, -⟩ | ⟨hn | hn, -⟩ | ⟨-, -, -, h1⟩ | ⟨hn, -⟩ |
          ⟨-, hn, -⟩ | ⟨-, hn, -⟩
        · rw [hyx]
          obtain ⟨-, q2, -, q4⟩ := hD3 l (hcc.symm.trans hl)
          exact ⟨q2 hnm, q4 hnm⟩
        · exact absurd (hl.symm.trans hn) (by decide)
        · exact absurd (hl.symm.trans hn) (by decide)
        · exact absurd (hl.symm.trans hn) (by decide)
        · exact h1
        all_goals exact absurd (hl.symm.trans hn) (by decide)
      refine ⟨fun z hz => ?_, fun hn => absurd hmv (hn y'), fun z hz => ?_,
        fun hn => absurd hmv (hn y')⟩
      · rw [hm1 z hz]; exact key.1
      · rw [hm1 z hz]; exact key.2
  · -- clause 4: `move1`
    obtain ⟨e, A, V, he, hAW, q1, q2⟩ := hM (t + 1) (by omega) le_rfl l hl
    exact ⟨dg_low he hAW q1, fun z hz => dg_low he hAW (q2 z hz)⟩
  · -- clause 5: `move2`
    have hdf : colAt r (t + 1) l ∈ dodgeFam := by rw [hl]; decide
    obtain ⟨hcx, hrad⟩ := hsame l hdf
    rw [hcx]
    rcases dg_step W t ht le_rfl l hdf with ⟨hcc, hp, hm1, hm2⟩ | ⟨hcc, y', hy, hseg, hm1, hm2⟩ |
      ⟨hnm, hp, y', hm1, hmv, hout⟩
    · obtain ⟨e, he, q1, q2, q3⟩ := hD5 l (hcc.symm.trans hl)
      exact ⟨e, he, by rw [hp]; exact q1, fun z hz => q2 z (hm1 z hz),
        fun hn => by rw [hp]; exact q3 (hm2 hn)⟩
    · obtain ⟨e, he, q1, q2, -⟩ := hD5 l (hcc.symm.trans hl)
      have hy2 := q2 y' hy
      have hee := sq_sigma he
      have hy0 : y' 0 = cxAt r x y t + 3 * e := by rw [hy2, dg_v0]
      have hye : 0 < e * (y' 0 - cxAt r x y t) := by
        have h3 : e * (y' 0 - cxAt r x y t) = 3 := by
          rw [hy0]; linear_combination 3 * hee
        rw [h3]; norm_num
      have h1 := dg_seg_lt (-e) 0 (-e * cxAt r x y t) (by linarith) (by linarith) hseg
      exact ⟨e, he, by linarith, fun z hz => by rw [hm1 z hz]; exact hy2,
        fun hn => by rw [hm2 hn]; exact hy2⟩
    · rw [hp]
      rcases hout with ⟨hcc, hyx⟩ | ⟨hn, -⟩ | ⟨hn | hn, -⟩ | ⟨-, hn, -⟩ | ⟨-, e, he, h1, h2⟩ |
        ⟨-, hn, -⟩ | ⟨-, hn, -⟩
      · obtain ⟨e, he, q1, -, q3⟩ := hD5 l (hcc.symm.trans hl)
        exact ⟨e, he, q1, fun z hz => by rw [hm1 z hz, hyx]; exact q3 hnm, fun _ => q3 hnm⟩
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact ⟨e, he, h1, fun z hz => by rw [hm1 z hz]; exact h2, fun hn => absurd hmv (hn y')⟩
      all_goals exact absurd (hl.symm.trans hn) (by decide)
  · -- clause 6: `move3`
    have hdf : colAt r (t + 1) l ∈ dodgeFam := by rw [hl]; decide
    obtain ⟨hcx, hrad⟩ := hsame l hdf
    rw [hcx, hrad]
    rcases dg_step W t ht le_rfl l hdf with ⟨hcc, hp, hm1, hm2⟩ | ⟨hcc, y', hy, hseg, hm1, hm2⟩ |
      ⟨hnm, hp, y', hm1, hmv, hout⟩
    · obtain ⟨q1, q2, q3⟩ := hD6 l (hcc.symm.trans hl)
      exact ⟨by rw [hp]; exact q1, by rw [hp]; exact q2, fun z hz => q3 z (hm1 z hz)⟩
    · obtain ⟨q1, q2, q3⟩ := hD6 l (hcc.symm.trans hl)
      obtain ⟨q4, q5⟩ := q3 y' hy
      exact ⟨dg_seg_ge q1 q4 hseg, Metric.mem_ball.1 ((convex_ball _ _).segment_subset
        (Metric.mem_ball.2 q2) (Metric.mem_ball.2 q5) hseg),
        fun z hz => by rw [hm1 z hz]; exact ⟨q4, q5⟩⟩
    · rw [hp]
      rcases hout with ⟨hcc, hyx⟩ | ⟨hn, -⟩ | ⟨hn | hn, -⟩ | ⟨-, hn, -⟩ | ⟨hn, -⟩ |
        ⟨ho, -, h1, h2⟩ | ⟨-, hn, -⟩
      · obtain ⟨q1, q2, -⟩ := hD6 l (hcc.symm.trans hl)
        exact ⟨q1, q2, fun z hz => by rw [hm1 z hz, hyx]; exact ⟨q1, q2⟩⟩
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact absurd (hl.symm.trans hn) (by decide)
      · obtain ⟨e, he, -, -, q3⟩ := hD5 l ho
        have hx2 := q3 hnm
        have hee := sq_sigma he
        have hd : dist (r.posAt t l) !₂[cxAt r x y t, lpY r x t₀] ^ 2 = 10 := by
          rw [hx2, pc_dist_sq, dg_v0, dg_v1, dg_v0, dg_v1]
          linear_combination 9 * hee
        refine ⟨by rw [hx2, dg_v1]; linarith, ?_, fun z hz => by rw [hm1 z hz]; exact ⟨h1, h2⟩⟩
        by_contra hh
        have hh' := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ radAt r x y t) (not_lt.1 hh) 2
        rw [hd] at hh'
        nlinarith only [hh', hR]
      · exact absurd (hl.symm.trans hn) (by decide)
  · -- clause 7: `move4`
    have hdf : colAt r (t + 1) l ∈ dodgeFam := by rw [hl]; decide
    obtain ⟨hcx, hrad⟩ := hsame l hdf
    rw [hcx, hrad]
    rcases dg_step W t ht le_rfl l hdf with ⟨hcc, hp, hm1, hm2⟩ | ⟨hcc, y', hy, hseg, hm1, hm2⟩ |
      ⟨hnm, hp, y', hm1, hmv, hout⟩
    · obtain ⟨q1, q2, q3, q4⟩ := hD7 l (hcc.symm.trans hl)
      exact ⟨by rw [hp]; exact q1, by rw [hp]; exact q2, fun z hz => q3 z (hm1 z hz),
        fun hn => by rw [hp]; exact q4 (hm2 hn)⟩
    · obtain ⟨q1, q2, q3, -⟩ := hD7 l (hcc.symm.trans hl)
      obtain ⟨q4, q5⟩ := q3 y' hy
      exact ⟨dg_seg_ge q1 q4 hseg, Metric.mem_closedBall.1
        ((convex_closedBall _ _).segment_subset (Metric.mem_closedBall.2 q2)
          (Metric.mem_closedBall.2 q5.le) hseg),
        fun z hz => by rw [hm1 z hz]; exact ⟨q4, q5⟩, fun hn => by rw [hm2 hn]; exact q5⟩
    · rw [hp]
      rcases hout with ⟨hcc, hyx⟩ | ⟨hn, -⟩ | ⟨hn | hn, -⟩ | ⟨-, hn, -⟩ | ⟨hn, -⟩ |
        ⟨-, hn, -⟩ | ⟨ho, -, h1, h2⟩
      · obtain ⟨q1, q2, -, q4⟩ := hD7 l (hcc.symm.trans hl)
        exact ⟨q1, q2, fun z hz => by rw [hm1 z hz, hyx]; exact ⟨q1, q4 hnm⟩, fun _ => q4 hnm⟩
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact absurd (hl.symm.trans hn) (by decide)
      · exact absurd (hl.symm.trans hn) (by decide)
      · obtain ⟨q1, q2, -⟩ := hD6 l ho
        exact ⟨q1, q2.le, fun z hz => by rw [hm1 z hz]; exact ⟨h1, h2⟩,
          fun hn => absurd hmv (hn y')⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrDodge
