module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Shared.DupExSegLin
public import MobilityMatters.Survey.MutualVisibility.Shared.FlDy

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertLookS1Vertex (piece of #3814)

**To prove** `look_arr_s1_vertex`: on every admitted run of case S1, an idle *Look* of a robot showing `vertex`,
given the prefix certificate (`Inv` and `PhaseQ (G inst r Y a b)` up to `t`), keeps its new
reservation separated from every other one ([Bhagat2024Fat] §3.6, Lemma 3.11).

| source | Lean name | status |
|---|---|---|
| target of a `vertex` robot in global coordinates: stays, or moves horizontally to the doubled circle of two seen `expansion` pivots | `vx_gtgt` | PROVED |
| a held `vertex` snapshot whose rule moves the robot freezes both pivots at `expansion` | `vx_held` | PROVED |
| a moving `emove` robot targets a point of its own side of the centre line | `vx_emove` | PROVED |
| [Bhagat2024Fat] §3.6, Lemma 3.11 (case S1, arranged phase) | `look_arr_s1_vertex` | PROVED (from the prefix certificate `Inv` + `PhaseQ`, whose `Win` clause `VertexRows` is supplied by #3721/#3797) |

Proof (hub task #3940). Before the first ready time the S1 clause `G` gives no robot the colour
`vertex`. After it (`PostQ`), `vertexRule` keeps the robot in place, and then `Inv` at `t` is enough,
or it has seen two pivots showing `expansion`. These are the pivots `x`, `y` (`Entrants`), at
distance `R = radAt ≥ 7` from the centre `c = cxAt` (`ExpPart`), and the robot is on the circle of
radius `R`, at a height `h ∈ [3, R - 1]` above `L_p` (`VertexHigh`, `VertexLow`). It moves away from
the centre line at its own height, and stays at least `3` from that line (`vx_side`). The pivots'
reservations are on `L_p`; `off`/`mid` robots are more than `5` below `L_p` and do not move; no robot
dodges or aligns (`ExpNoDodge`). A `vertex`/`emove` robot of the same side is at least `3` higher or
lower (`VertexRows`) and moves horizontally only; one of the other side keeps its whole reservation
on that side (`vx_res`), also when it holds a stale snapshot (`vx_held`) or is moving (`vx_emove`).
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Vertex

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! ## Plane helpers -/

theorem vx_v0 (x y : ℝ) : (!₂[x, y] : P) 0 = x := by simp

theorem vx_v1 (x y : ℝ) : (!₂[x, y] : P) 1 = y := by simp

theorem vx_abs_y (a b : P) : |a 1 - b 1| ≤ dist a b := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.FlDy.fl_dy a b

/-- An affine lower bound at both ends of a segment holds along it. -/
theorem vx_seg_lin {p q z : P} (hz : z ∈ segment ℝ p q) (α β c : ℝ)
    (hp : c ≤ α * p 0 + β * p 1) (hq : c ≤ α * q 0 + β * q 1) : c ≤ α * z 0 + β * z 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupExSegLin.seg_lin hz α β c hp hq

/-- A point of a segment whose ends are strictly on one side of the line `x = c` is on the side of
the second end. -/
theorem vx_seg_side {p q z : P} (hz : z ∈ segment ℝ p q) (c : ℝ)
    (h : 0 < (p 0 - c) * (q 0 - c)) : 0 < (z 0 - c) * (q 0 - c) := by
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := pc_segment_parameter p q z hz
  have e0 : (p + s • (q - p)) 0 = p 0 + s * (q 0 - p 0) := by simp
  rw [e0]
  have hB : 0 < (q 0 - c) * (q 0 - c) := mul_self_pos.2 (right_ne_zero_of_mul h.ne')
  have e : (p 0 + s * (q 0 - p 0) - c) * (q 0 - c) =
      (1 - s) * ((p 0 - c) * (q 0 - c)) + s * ((q 0 - c) * (q 0 - c)) := by ring
  rw [e]
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · rw [← h0]; linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs1) h.le) (mul_pos h0 hB)

theorem vx_sgn_flip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (a : ℝ) : sgn (σ * a) = σ * sgn a := by
  unfold sgn
  rcases hσ with rfl | rfl
  · simp
  · split_ifs <;> linarith

/-- The values `pxMin`, `pxMax`, `pY` of a view with two pivot entries. -/
theorem vx_pivs_vals (O : Finset (P × Col)) (pa pb : P) (ca cb : Col)
    (h : pivs O = {(pa, ca), (pb, cb)}) :
    pxMin O = min (pa 0) (pb 0) ∧ pxMax O = max (pa 0) (pb 0) ∧ pY O = max (pa 1) (pb 1) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupExSegLin.pivs_vals O pa pb ca cb h

/-- **The two ends of the move to the doubled circle**: a point on the circle of centre `(c, L)` and
radius `R ≥ 7`, at a height in `[L, L + R - 1]`, and its target are at least `3` from the centre
line, on the same side. -/
theorem vx_side (p : P) (c L R : ℝ) (hR : 7 ≤ R) (hd : dist p !₂[c, L] = R)
    (hl : L ≤ p 1) (hh : p 1 + 1 ≤ L + R) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 3 ≤ s * (p 0 - c) ∧
      3 ≤ s * (c + sgn (p 0 - c) * Real.sqrt ((2 * R) ^ 2 - (p 1 - L) ^ 2) - c) := by
  have e := pc_dist_sq p !₂[c, L]
  rw [hd, vx_v0, vx_v1] at e
  have h1 : 0 ≤ p 1 - L := by linarith
  have h2 : 0 ≤ R - 1 - (p 1 - L) := by linarith
  have hsq : 9 < (p 0 - c) ^ 2 := by nlinarith [mul_nonneg h1 h2, mul_nonneg h2 h2]
  have hRR : 49 ≤ R ^ 2 := by nlinarith
  have hs : 3 ≤ Real.sqrt ((2 * R) ^ 2 - (p 1 - L) ^ 2) :=
    (Real.le_sqrt' (by norm_num)).2 (by nlinarith [sq_nonneg (p 0 - c)])
  rcases lt_or_ge (p 0) c with h | h
  · have h3 : 3 ≤ -1 * (p 0 - c) := by nlinarith
    have hsg : sgn (p 0 - c) = -1 := by unfold sgn; split_ifs <;> linarith
    refine ⟨-1, Or.inr rfl, h3, ?_⟩
    rw [hsg]; linarith
  · have h3 : 3 ≤ 1 * (p 0 - c) := by nlinarith
    have hsg : sgn (p 0 - c) = 1 := by unfold sgn; split_ifs <;> linarith
    refine ⟨1, Or.inl rfl, h3, ?_⟩
    rw [hsg]; linarith

theorem vx_side_pos {s u v : ℝ} (hs : s = 1 ∨ s = -1) (hu : 3 ≤ s * u) (hv : 3 ≤ s * v) :
    0 < u * v := by
  rcases hs with rfl | rfl
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- No circle of radius `2 R0` about a pre-expansion centre goes through a point above `L_p` of the
circle drawn on the two pivots when one of them is between `R0` and `2 R0`. -/
theorem vx_real (a m R0 h : ℝ) (hR : 7 ≤ R0) (h0 : 0 < h) (hm0 : 0 ≤ m) (hm : 2 * m ≤ R0)
    (h1 : (a - m) ^ 2 + h ^ 2 = (m + R0) ^ 2) (h2 : a ^ 2 + h ^ 2 = (2 * R0) ^ 2) : False := by
  have ha : a < 2 * R0 := by
    by_contra! hc
    nlinarith [mul_pos h0 h0]
  have hk : m * (2 * a + 2 * R0) = 3 * R0 ^ 2 := by linear_combination h2 - h1
  have hRp : 0 < R0 ^ 2 := by positivity
  have hmp : 0 < m := by
    rcases eq_or_lt_of_le hm0 with h' | h'
    · rw [← h', zero_mul] at hk; linarith
    · exact h'
  have h3 := mul_lt_mul_of_pos_left (show 2 * a + 2 * R0 < 6 * R0 by linarith) hmp
  have h4 := mul_le_mul_of_nonneg_right hm (show 0 ≤ 3 * R0 by linarith)
  nlinarith

/-! ## Rule-level facts -/

theorem vx_bvert (p : P) (O : Finset (P × Col)) : bRule p cVertex O = vertexRule p O := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]

theorem vx_bemove (p : P) (O : Finset (P × Col)) : bRule p cEmove O = (cVertex, p) := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]

theorem vx_bexp (p : P) (O : Finset (P × Col)) : bRule p cExpansion O = expRule p O := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]

/-- The outputs of an `expansion` pivot. -/
theorem vx_exp_out (σ : ℝ) (p : P) (O : Finset (P × Col)) :
    (gRule σ p cExpansion O).1 = cExpansion ∨ (gRule σ p cExpansion O).1 = cPemove := by
  unfold gRule
  dsimp only
  rw [vx_bexp]
  unfold expRule
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A `vertex` output keeps the robot in place (rule level). -/
theorem vx_rule_tgt (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cVertex) : (bRule p col O).2 = p := by
  fin_cases col
  all_goals
    simp (config := {decide := true}) only [bRule, cOff, cHmove,
      cPivot, cExpanded, cVertex, cAlign1, cAlign2,
      ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | (exact absurd h (by decide))
    | (split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold offRule interRule selectRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold prefreeRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold freeRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold expRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold vertexRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold mvRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))

/-- The same in global coordinates. -/
theorem vx_grule_tgt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (h : (gRule σ p col O).1 = cVertex) : (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [vx_rule_tgt _ _ _ h]
  exact Bridge.fb_flip_flip hσ p

/-- Only a `vertex` robot turns `emove`. -/
theorem vx_emove_src (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cEmove) : col = cVertex := by
  by_contra hne
  have hcls : ∀ c : Col, c ≠ cVertex → (c = cOff ∨ c = cMid) ∨ c = cCand ∨ c = cVmove ∨
      c = cHmove ∨ c = cAmove ∨ c = cPivot ∨ c = cPrefree ∨ c = cFree ∨ c = cExpansion ∨
      c = cPemove ∨ c = cExpanded ∨ c = cEmove ∨ c = cAlign1 ∨ c = cAlign2 ∨ c = cAlign1o ∨
      (c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cMv4) := by decide
  rcases hcls col hne with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | (rfl | rfl | rfl | rfl)
  all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h
  all_goals first
    | (exact absurd h (by decide))
    | (unfold offRule interRule selectRule markCol at h
       split_ifs at h <;> (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h
       split_ifs at h <;> (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h
       split_ifs at h <;> (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h
       split_ifs at h <;> (dsimp only at h; exact absurd h (by decide)))
    | (unfold prefreeRule at h
       split_ifs at h <;> (dsimp only at h; exact absurd h (by decide)))
    | (unfold freeRule at h
       split_ifs at h <;> (dsimp only at h; exact absurd h (by decide)))
    | (unfold expRule at h
       split_ifs at h <;> (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h
       split_ifs at h <;> (dsimp only at h; exact absurd h (by decide)))
    | (unfold mvRule at h
       split_ifs at h <;> (dsimp only at h; exact absurd h (by decide)))
    | (split_ifs at h <;> (dsimp only at h; exact absurd h (by decide)))

/-- **The target of a `vertex` robot** (global coordinates): if the pivot entries of the snapshot are
those of `x` and `y`, both at height `L`, the robot stays, or both show `expansion`, the robot is not
on the doubled circle, and it moves at its own height to the doubled circle on its side. -/
theorem vx_gtgt {k : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (cf : Fin k → P × Col)
    (l x y : Fin k) (L : ℝ) (hO : ∀ m, (cf m).2 ∈ pivFam → m = x ∨ m = y)
    (hx : (cf x).1 1 = L) (hy : (cf y).1 1 = L) :
    (gRule σ p cVertex (gviewF cf l)).2 = p ∨
    ((cf x).2 = cExpansion ∧ (cf y).2 = cExpansion ∧
      dist p !₂[((cf x).1 0 + (cf y).1 0) / 2, L] ≠ |(cf x).1 0 - (cf y).1 0| ∧
      (gRule σ p cVertex (gviewF cf l)).2 =
        !₂[((cf x).1 0 + (cf y).1 0) / 2 + sgn (p 0 - ((cf x).1 0 + (cf y).1 0) / 2) *
          Real.sqrt (((cf x).1 0 - (cf y).1 0) ^ 2 - (p 1 - L) ^ 2), p 1]) := by
  have hss := sq_sigma hσ
  have e : (gRule σ p cVertex (gviewF cf l)).2 =
      flipX σ (vertexRule (flipX σ p) (flipO σ (gviewF cf l))).2 := by
    unfold gRule
    dsimp only
    rw [vx_bvert]
    rfl
  have hsub : pivs (flipO σ (gviewF cf l)) ⊆
      {(flipX σ (cf x).1, (cf x).2), (flipX σ (cf y).1, (cf y).2)} := by
    intro w hw
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hv
    rcases hO m h2 with h | h <;> rw [h] <;> simp
  rw [e]
  generalize flipO σ (gviewF cf l) = O at hsub ⊢
  unfold vertexRule
  split_ifs with hT
  · right
    obtain ⟨hT, hcol, hd⟩ := hT
    have hpv : pivs O = {(flipX σ (cf x).1, (cf x).2), (flipX σ (cf y).1, (cf y).2)} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hT.1]; exact Finset.card_le_two)
    obtain ⟨hmin, hmax, hpY⟩ := vx_pivs_vals _ _ _ _ _ hpv
    have hmx : (flipX σ (cf x).1, (cf x).2) ∈ pivs O := by rw [hpv]; simp
    have hmy : (flipX σ (cf y).1, (cf y).2) ∈ pivs O := by rw [hpv]; simp
    have hcx : cx O = σ * (((cf x).1 0 + (cf y).1 0) / 2) := by
      unfold cx
      rw [hmin, hmax, min_add_max, flip_apply0, flip_apply0]
      ring
    have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hr2 : 2 * rad O = |(cf x).1 0 - (cf y).1 0| := by
      unfold rad
      rw [hmin, hmax, flip_apply0, flip_apply0, max_sub_min_eq_abs', ← mul_sub, abs_mul, hσa]
      ring
    have hr4 : 4 * rad O ^ 2 = ((cf x).1 0 - (cf y).1 0) ^ 2 := by
      calc 4 * rad O ^ 2 = (2 * rad O) ^ 2 := by ring
        _ = _ := by rw [hr2, sq_abs]
    have hpYv : pY O = L := by rw [hpY, flip_apply1, flip_apply1, hx, hy, max_self]
    refine ⟨hcol (flipX σ (cf x).1, (cf x).2) hmx, hcol (flipX σ (cf y).1, (cf y).2) hmy, ?_, ?_⟩
    · intro h
      apply hd
      have ef : (!₂[σ * (((cf x).1 0 + (cf y).1 0) / 2), L] : P) =
          flipX σ !₂[((cf x).1 0 + (cf y).1 0) / 2, L] :=
        point_ext (by simp [flip_apply0]) (by simp [flip_apply1])
      rw [hcx, hpYv, hr2, ef, flip_dist hσ]
      exact h
    · have hsg : sgn (σ * p 0 - σ * (((cf x).1 0 + (cf y).1 0) / 2)) =
          σ * sgn (p 0 - ((cf x).1 0 + (cf y).1 0) / 2) := by
        rw [← mul_sub, vx_sgn_flip hσ]
      dsimp only
      apply point_ext
      · rw [flip_apply0, vx_v0, vx_v0, flip_apply0, flip_apply1, hcx, hpYv, hr4, hsg]
        linear_combination (((cf x).1 0 + (cf y).1 0) / 2 +
          sgn (p 0 - ((cf x).1 0 + (cf y).1 0) / 2) *
            Real.sqrt (((cf x).1 0 - (cf y).1 0) ^ 2 - (p 1 - L) ^ 2)) * hss
      · rw [flip_apply1, vx_v1, vx_v1, flip_apply1]
  · left
    exact Bridge.fb_flip_flip hσ p

/-! ## Steps of the run -/

theorem vx_conf {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (m : Fin k) (h : (r.state (t + 1)).conf m = (r.state t).conf m) :
    r.posAt (t + 1) m = r.posAt t m ∧ colAt r (t + 1) m = colAt r t m := by
  constructor
  · show ((r.state (t + 1)).conf m).1.1 = ((r.state t).conf m).1.1
    rw [h]
  · show ((r.state (t + 1)).conf m).1.2 = ((r.state t).conf m).1.2
    rw [h]

/-- A *Look* changes no position and no colour. -/
theorem vx_look {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i : Fin k) (hev : r.ev t = .look i) (m : Fin k) :
    r.posAt (t + 1) m = r.posAt t m ∧ colAt r (t + 1) m = colAt r t m := by
  rcases si_cases (r.state t) (r.adv t) (r.ev t) m (r.state (t + 1)) rfl with
    ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · exact vx_conf r t m h
  · exact vx_conf r t m h
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

/-- **Pending target of a `vertex` robot**: its position. -/
theorem vx_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t l (y : P), colAt r t l = cVertex → (r.state t).phase l = .moving y →
      y = r.posAt t l := by
  intro t
  induction t with
  | zero =>
    intro l y _ h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro l y hc hph
    have hcol : colAt r (t + 1) l ≠ colAt r t l → r.ev t = .compute l := fun hne =>
      (EntryLook.el_col (r.state t) (r.adv t) (r.ev t) l hne).1
    rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, -, -, hp1⟩ | ⟨he, a, cf, hph0, hc1, hp1⟩ | ⟨y', q, he, hph0, hon, hc1, hp1⟩ |
        ⟨y', -, -, -, hp1⟩
    · obtain ⟨hpos, hcc⟩ := vx_conf r t l hc1
      rw [hpos]
      exact ih l y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · obtain ⟨hcf, σ, hσ, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm t l a cf he hph0
      have hpos : r.posAt (t + 1) l = r.posAt t l := hc1
      have hc' : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cVertex := by
        rw [← hcn]; exact hc
      rw [hpn] at hph
      cases hph
      rw [vx_grule_tgt hσ _ _ _ hc', hcf, hpos]
    · have hcc : colAt r (t + 1) l = colAt r t l := by
        by_contra hne
        rw [hcol hne] at he
        cases he
      rw [hp1] at hph
      cases hph
      have hy := ih l y (hcc ▸ hc) hph0
      have hq : q ∈ segment ℝ (r.posAt t l) y := hon
      rw [← hy, segment_same] at hq
      have hpos : r.posAt (t + 1) l = q := hc1
      rw [hpos, Set.mem_singleton_iff.1 hq]
    · rw [hp1] at hph; cases hph

/-- **One step of an `expansion` pivot**: it does not move, and it keeps its colour or computes
`pivot moving`. -/
theorem vx_piv_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (m : Fin k)
    (hc : colAt r t m = cExpansion) :
    r.posAt (t + 1) m = r.posAt t m ∧
      (colAt r (t + 1) m = cExpansion ∨
        (colAt r (t + 1) m = cPemove ∧ r.ev t = .compute m)) := by
  constructor
  · rcases si_cases (r.state t) (r.adv t) (r.ev t) m (r.state (t + 1)) rfl with
      ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, a, cf, -, h, -⟩ | ⟨y, q, -, hph0, hon, h, -⟩ | ⟨y, -, hph0, h, -⟩
    · exact (vx_conf r t m h).1
    · exact (vx_conf r t m h).1
    · exact h
    · have hy := exp_pending inst r d hadm t m y hc hph0
      have hq : q ∈ segment ℝ (r.posAt t m) y := hon
      rw [hy, segment_same] at hq
      exact h.trans (Set.mem_singleton_iff.1 hq)
    · exact h.trans (exp_pending inst r d hadm t m y hc hph0)
  · by_cases hne : colAt r (t + 1) m = colAt r t m
    · exact Or.inl (hne.trans hc)
    · obtain ⟨he, a, cf, hph⟩ := EntryLook.el_col (r.state t) (r.adv t) (r.ev t) m hne
      obtain ⟨-, σ, hσ, hcn, -⟩ := Bridge.compute_gRule inst r d hadm t m a cf he hph
      have hcm := (tgt_looked inst r d hadm t m a cf hph).2.1
      rw [hcm, hc] at hcn
      have hcn' : colAt r (t + 1) m = _ := hcn
      rcases vx_exp_out σ (cf m).1 (gviewF cf m) with h | h
      · exact Or.inl (hcn'.trans h)
      · exact Or.inr ⟨hcn'.trans h, he⟩

/-! ## The expansion clause with both pivots at `expansion` -/

/-- With both pivots at `expansion`, the centre and the radius of `ExpPart` are `cxAt`, `radAt`. -/
theorem vx_exp {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ u : ℕ} (hE : ExpPart r x y t₀ u) (hx : colAt r u x = cExpansion)
    (hy : colAt r u y = cExpansion) :
    7 ≤ radAt r x y u ∧
    (∀ l, colAt r u l = cVertex → dist (r.posAt u l) !₂[cxAt r x y u, lpY r x t₀] = radAt r x y u ∨
      dist (r.posAt u l) !₂[cxAt r x y u, lpY r x t₀] = 2 * radAt r x y u) ∧
    ∀ l, colAt r u l = cEmove → ∀ z : P, (r.state u).phase l = .moving z →
      z 1 = r.posAt u l 1 := by
  obtain ⟨cx0, R0, e, hR, he, hpv, hc2, -, hem, -⟩ := hE (Or.inl (by rw [hx]; decide))
  have h1 := ((hpv x y e (Or.inl ⟨rfl, rfl, rfl⟩)).2.2.1 hx).1
  have h2 := ((hpv y x (-e) (Or.inr ⟨rfl, rfl, rfl⟩)).2.2.1 hy).1
  have hc : cxAt r x y u = cx0 := by
    unfold cxAt
    rcases he with rfl | rfl <;> linarith
  have hr : radAt r x y u = R0 := by
    unfold radAt
    rcases he with rfl | rfl
    · rw [show r.posAt u x 0 - r.posAt u y 0 = 2 * R0 by linarith, abs_of_pos (by linarith)]
      ring
    · rw [show r.posAt u x 0 - r.posAt u y 0 = -(2 * R0) by linarith, abs_neg,
        abs_of_pos (by linarith)]
      ring
  refine ⟨by rw [hr]; exact hR, by rw [hc, hr]; exact hc2, fun l hl z hz => ?_⟩
  exact ((hem l hl).2.2.2.2.1 z hz).1

/-- Both pivots show `expansion` while an `emove` robot exists. -/
theorem vx_emove_cols {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {x y : Fin k} {t₀ u : ℕ} (hE : ExpPart r x y t₀ u) (hEm : EmoveExp r x y u) (l : Fin k)
    (hl : colAt r u l = cEmove) : colAt r u x = cExpansion ∧ colAt r u y = cExpansion := by
  obtain ⟨cx0, R0, e, -, -, -, -, -, hem, -⟩ := hE (hEm l hl)
  exact ⟨(hem l hl).1, (hem l hl).2.1⟩

/-- **A pivot cannot leave `expansion` while a `vertex` robot is still on the small circle**: with one
pivot at `pivot moving` every `vertex` robot is on the doubled circle (`ExpPart`, clause 3), which
meets the circle on the two unmoved pivots on `L_p` only. -/
theorem vx_no_pemove {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {x y : Fin k} {t₀ u : ℕ} {l p q : Fin k} (hE : ExpPart r x y t₀ u)
    (hpq : (p = x ∧ q = y) ∨ (p = y ∧ q = x))
    (hp : colAt r u p = cPemove) (hq : colAt r u q = cExpansion) (hl : colAt r u l = cVertex)
    (hh : lpY r x t₀ < r.posAt u l 1)
    (hd : dist (r.posAt u l) !₂[cxAt r x y u, lpY r x t₀] = radAt r x y u) : False := by
  have hexp : colAt r u x ∈ expFam ∨ colAt r u y ∈ expFam := by
    rcases hpq with ⟨h, -⟩ | ⟨h, -⟩
    · left; rw [← h, hp]; decide
    · right; rw [← h, hp]; decide
  obtain ⟨cx0, R0, e, hR, he, hpv, -, hc3, -, -⟩ := hE hexp
  have hv : dist (r.posAt u l) !₂[cx0, lpY r x t₀] = 2 * R0 := by
    refine (hc3 ?_).1 l hl
    rcases hpq with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inr (Or.inr (Or.inl (h ▸ hp)))
    · exact Or.inr (Or.inr (Or.inr (h ▸ hp)))
  obtain ⟨ep, hep, h1, h1', h2, h3, h4⟩ : ∃ ep : ℝ, (ep = 1 ∨ ep = -1) ∧
      R0 ≤ ep * (r.posAt u p 0 - cx0) ∧ ep * (r.posAt u p 0 - cx0) ≤ 2 * R0 ∧
      -ep * (r.posAt u q 0 - cx0) = R0 ∧
      cxAt r x y u = (r.posAt u p 0 + r.posAt u q 0) / 2 ∧
      radAt r x y u = |r.posAt u p 0 - r.posAt u q 0| / 2 := by
    rcases hpq with ⟨h, h'⟩ | ⟨h, h'⟩
    · have hA := hpv p q e (Or.inl ⟨h, h', rfl⟩)
      have hB := hpv q p (-e) (Or.inr ⟨h', h, rfl⟩)
      exact ⟨e, he, hA.1, hA.2.1, (hB.2.2.1 hq).1, by rw [h, h']; rfl, by rw [h, h']; rfl⟩
    · have hA := hpv p q (-e) (Or.inr ⟨h, h', rfl⟩)
      have hB := hpv q p e (Or.inl ⟨h', h, rfl⟩)
      refine ⟨-e, by rcases he with rfl | rfl <;> norm_num, hA.1, hA.2.1, ?_, ?_, ?_⟩
      · rw [neg_neg]; exact (hB.2.2.1 hq).1
      · rw [h, h']; unfold cxAt; ring
      · rw [h, h']; unfold radAt; rw [abs_sub_comm]
  have e1 := pc_dist_sq (r.posAt u l) !₂[cxAt r x y u, lpY r x t₀]
  have e2 := pc_dist_sq (r.posAt u l) !₂[cx0, lpY r x t₀]
  rw [hd, vx_v0, vx_v1, h3, h4, div_pow, sq_abs] at e1
  rw [hv, vx_v0, vx_v1] at e2
  rcases hep with rfl | rfl
  · have hQ : r.posAt u q 0 = cx0 - R0 := by linarith
    rw [hQ] at e1
    exact vx_real (r.posAt u l 0 - cx0) ((r.posAt u p 0 - cx0 - R0) / 2) R0
      (r.posAt u l 1 - lpY r x t₀) hR (by linarith) (by linarith) (by linarith)
      (by linear_combination -e1) (by linear_combination -e2)
  · have hQ : r.posAt u q 0 = cx0 + R0 := by linarith
    rw [hQ] at e1
    exact vx_real (-(r.posAt u l 0 - cx0)) ((-(r.posAt u p 0 - cx0) - R0) / 2) R0
      (r.posAt u l 1 - lpY r x t₀) hR (by linarith) (by linarith) (by linarith)
      (by linear_combination -e1) (by linear_combination -e2)

/-! ## Held snapshots of `vertex` robots -/

/-- What a snapshot `cf` held by the `vertex` robot `l` at `u` says about the pivots `x`, `y`: they are
its only pivot entries, on `L_p`, and if its rule moves `l` (both at `expansion`, `l` not on the
doubled circle) then both pivots still show `expansion` at their places of the snapshot and `l` is on
the circle of the pivots. -/
def VHeld {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ u : ℕ) (l : Fin k) (cf : Fin k → P × Col) : Prop :=
  (∀ m, (cf m).2 ∈ pivFam → m = x ∨ m = y) ∧ (cf x).1 1 = lpY r x t₀ ∧ (cf y).1 1 = lpY r x t₀ ∧
  ((cf x).2 = cExpansion → (cf y).2 = cExpansion →
    dist (r.posAt u l) !₂[((cf x).1 0 + (cf y).1 0) / 2, lpY r x t₀] ≠
      |(cf x).1 0 - (cf y).1 0| →
    colAt r u x = cExpansion ∧ colAt r u y = cExpansion ∧
      (cf x).1 = r.posAt u x ∧ (cf y).1 = r.posAt u y ∧
      dist (r.posAt u l) !₂[cxAt r x y u, lpY r x t₀] = radAt r x y u)

/-- The current configuration is such a snapshot. -/
theorem vx_fresh {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ u : ℕ} (hA : ArrInv r x y t₀ u) (hpf : ∀ m, colAt r u m ∈ pivFam → m = x ∨ m = y)
    (l : Fin k) (hl : colAt r u l = cVertex) (cf : Fin k → P × Col)
    (hcf : cf = fun j => (r.posAt u j, colAt r u j)) : VHeld r x y t₀ u l cf := by
  subst hcf
  obtain ⟨-, hP, -, -, hE, -, -⟩ := hA
  refine ⟨hpf, hP.2.2.1, hP.2.2.2.1, fun hx hy hd => ⟨hx, hy, rfl, rfl, ?_⟩⟩
  rcases (vx_exp hE hx hy).2.1 l hl with h | h
  · exact h
  · exact absurd (h.trans (by unfold radAt; ring)) hd

/-- **The target under such a snapshot.** -/
theorem vx_tgt {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ u : ℕ} {l : Fin k} {cf : Fin k → P × Col} (h : VHeld r x y t₀ u l cf) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    (gRule σ (r.posAt u l) cVertex (gviewF cf l)).2 = r.posAt u l ∨
    (colAt r u x = cExpansion ∧ colAt r u y = cExpansion ∧
      dist (r.posAt u l) !₂[cxAt r x y u, lpY r x t₀] = radAt r x y u ∧
      (gRule σ (r.posAt u l) cVertex (gviewF cf l)).2 =
        !₂[cxAt r x y u + sgn (r.posAt u l 0 - cxAt r x y u) *
          Real.sqrt ((2 * radAt r x y u) ^ 2 - (r.posAt u l 1 - lpY r x t₀) ^ 2),
          r.posAt u l 1]) := by
  obtain ⟨hO, hx, hy, hk⟩ := h
  rcases vx_gtgt hσ (r.posAt u l) cf l x y _ hO hx hy with h | ⟨h1, h2, h3, h4⟩
  · exact Or.inl h
  · right
    obtain ⟨c1, c2, e1, e2, hd⟩ := hk h1 h2 h3
    refine ⟨c1, c2, hd, ?_⟩
    have hr : (2 * radAt r x y u) ^ 2 = (r.posAt u x 0 - r.posAt u y 0) ^ 2 := by
      unfold radAt
      rw [← sq_abs (r.posAt u x 0 - r.posAt u y 0)]
      ring
    rw [e1, e2, ← hr] at h4
    exact h4

/-- **Held `vertex` snapshots** in the arranged phase satisfy `VHeld`: while the robot has not
computed, a pivot cannot leave `expansion` (`vx_no_pemove`). -/
theorem vx_held {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s)
    (hpf : ∀ s ≤ t, ∀ m, colAt r s m ∈ pivFam → m = x ∨ m = y) :
    ∀ u, t₀ ≤ u → u ≤ t → ∀ l (a : PlaneAdv k) (cf : Fin k → P × Col),
      colAt r u l = cVertex → (r.state u).phase l = .looked a cf → VHeld r x y t₀ u l cf := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    intro hut l a cf hc _
    exfalso
    rcases readyW_cols (hH t₀ le_rfl hut).1 l with e | e | e <;> rw [hc] at e <;>
      exact absurd e (by decide)
  | succ u hu ih =>
    intro hut l a cf hc hph
    have hxy : x ≠ y := (hH u hu (by omega)).1.1.1
    rcases si_cases (r.state u) (r.adv u) (r.ev u) l (r.state (u + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨hev, -, hc1, hp1⟩ | ⟨-, a', cf', -, -, hp1⟩ | ⟨y', q, -, -, -, -, hp1⟩ |
        ⟨y', -, -, -, hp1⟩
    · obtain ⟨hp, hcc⟩ := vx_conf r u l hc1
      obtain ⟨hO, hx, hy, hk⟩ := ih (by omega) l a cf (hcc.symm.trans hc) (hp1.symm.trans hph)
      refine ⟨hO, hx, hy, fun h1 h2 h3 => ?_⟩
      rw [hp] at h3
      obtain ⟨c1, c2, e1, e2, hd⟩ := hk h1 h2 h3
      obtain ⟨px, hx'⟩ := vx_piv_step inst r d hadm u x c1
      obtain ⟨py, hy'⟩ := vx_piv_step inst r d hadm u y c2
      have hcx : cxAt r x y (u + 1) = cxAt r x y u := by unfold cxAt; rw [px, py]
      have hrd : radAt r x y (u + 1) = radAt r x y u := by unfold radAt; rw [px, py]
      have hVH := (hW (u + 1) (by omega) hut).2.2.2.2.2.2.2.2.2.2.2.2.2
      have hh : lpY r x t₀ < r.posAt (u + 1) l 1 := by
        have := (hVH.1 l (by rw [hc]; decide)).1
        linarith
      have hE : ExpPart r x y t₀ (u + 1) := (hH (u + 1) (by omega) hut).2.2.2.2.2.1
      have hd' : dist (r.posAt (u + 1) l) !₂[cxAt r x y (u + 1), lpY r x t₀] =
          radAt r x y (u + 1) := by rw [hp, hcx, hrd]; exact hd
      have cx1 : colAt r (u + 1) x = cExpansion := by
        rcases hx' with h | ⟨h, hev⟩
        · exact h
        · exfalso
          have hy1 : colAt r (u + 1) y = cExpansion := by
            rcases hy' with h' | ⟨-, hev'⟩
            · exact h'
            · rw [hev] at hev'
              injection hev' with h'
              exact absurd h' hxy
          exact vx_no_pemove hE (Or.inl ⟨rfl, rfl⟩) h hy1 hc hh hd'
      have cy1 : colAt r (u + 1) y = cExpansion := by
        rcases hy' with h | ⟨h, -⟩
        · exact h
        · exact (vx_no_pemove hE (Or.inr ⟨rfl, rfl⟩) h cx1 hc hh hd').elim
      exact ⟨cx1, cy1, e1.trans px.symm, e2.trans py.symm, hd'⟩
    · have hcf : cf = fun j => (r.posAt u j, colAt r u j) := by
        rw [hph] at hp1
        cases hp1
        rfl
      have hL := vx_look r u l hev
      obtain ⟨hO, hx, hy, hk⟩ := vx_fresh (hH u hu (by omega)).2 (hpf u (by omega)) l
        ((hL l).2.symm.trans hc) cf hcf
      refine ⟨hO, hx, hy, fun h1 h2 h3 => ?_⟩
      rw [(hL l).1] at h3
      obtain ⟨c1, c2, e1, e2, hd⟩ := hk h1 h2 h3
      refine ⟨(hL x).2.trans c1, (hL y).2.trans c2, e1.trans (hL x).1.symm,
        e2.trans (hL y).1.symm, ?_⟩
      have hcx : cxAt r x y (u + 1) = cxAt r x y u := by unfold cxAt; rw [(hL x).1, (hL y).1]
      have hrd : radAt r x y (u + 1) = radAt r x y u := by unfold radAt; rw [(hL x).1, (hL y).1]
      rw [(hL l).1, hcx, hrd]
      exact hd
    · rw [hp1] at hph; cases hph
    · rw [hp1] at hph; cases hph
    · rw [hp1] at hph; cases hph

/-- The moving branch of a held `vertex` snapshot: the robot and its target are at least `3` from the
centre line, on one side. -/
theorem vx_tgt_side {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {x y : Fin k} {t₀ u : ℕ} {l : Fin k} (hA : ArrInvW r x y t₀ u) (hW : Win r x y t₀ u)
    (hl : colAt r u l = cVertex) (c1 : colAt r u x = cExpansion) (c2 : colAt r u y = cExpansion)
    (hd : dist (r.posAt u l) !₂[cxAt r x y u, lpY r x t₀] = radAt r x y u) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 3 ≤ s * (r.posAt u l 0 - cxAt r x y u) ∧
      3 ≤ s * (cxAt r x y u + sgn (r.posAt u l 0 - cxAt r x y u) *
        Real.sqrt ((2 * radAt r x y u) ^ 2 - (r.posAt u l 1 - lpY r x t₀) ^ 2) -
          cxAt r x y u) := by
  have hE : ExpPart r x y t₀ u := hA.2.2.2.2.2.1
  have hVH := hW.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hVL := hW.2.2.2.2.2.2.2.1
  have h1 := (hVH.1 l (by rw [hl]; decide)).1
  have h2 := (hVL l (by rw [hl]; decide)).1
  exact vx_side _ _ _ _ (vx_exp hE c1 c2).1 hd (by linarith) h2

/-- **A moving `emove` robot** stands on its target or is on the same side of the centre line. -/
theorem vx_emove {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s)
    (hpf : ∀ s ≤ t, ∀ m, colAt r s m ∈ pivFam → m = x ∨ m = y) :
    ∀ u, t₀ ≤ u → u ≤ t → ∀ l (z : P), colAt r u l = cEmove → (r.state u).phase l = .moving z →
      z = r.posAt u l ∨ 0 < (r.posAt u l 0 - cxAt r x y u) * (z 0 - cxAt r x y u) := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    intro hut l z hc _
    exfalso
    rcases readyW_cols (hH t₀ le_rfl hut).1 l with e | e | e <;> rw [hc] at e <;>
      exact absurd e (by decide)
  | succ u hu ih =>
    intro hut l z hc hph
    have hut' : u ≤ t := by omega
    have hE : ExpPart r x y t₀ u := (hH u hu hut').2.2.2.2.2.1
    have hEm : EmoveExp r x y u := (hW u hu hut').1
    have hcxs : colAt r u x = cExpansion → colAt r u y = cExpansion →
        cxAt r x y (u + 1) = cxAt r x y u := by
      intro c1 c2
      unfold cxAt
      rw [(vx_piv_step inst r d hadm u x c1).1, (vx_piv_step inst r d hadm u y c2).1]
    have hcol : colAt r (u + 1) l ≠ colAt r u l → r.ev u = .compute l := fun hne =>
      (EntryLook.el_col (r.state u) (r.adv u) (r.ev u) l hne).1
    rcases si_cases (r.state u) (r.adv u) (r.ev u) l (r.state (u + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, -, -, hp1⟩ | ⟨he, a, cf, hph0, hc1, hp1⟩ | ⟨y', q, he, hph0, hon, hc1, hp1⟩ |
        ⟨y', -, -, -, hp1⟩
    · obtain ⟨hp, hcc⟩ := vx_conf r u l hc1
      have hcu := hcc.symm.trans hc
      obtain ⟨c1, c2⟩ := vx_emove_cols hE hEm l hcu
      rw [hp, hcxs c1 c2]
      exact ih hut' l z hcu (hp1.symm.trans hph)
    · rw [hp1] at hph; cases hph
    · obtain ⟨hcf, σ, hσ, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm u l a cf he hph0
      have hcl := (tgt_looked inst r d hadm u l a cf hph0).2.1
      have hpos : r.posAt (u + 1) l = r.posAt u l := hc1
      have hcn' : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cEmove := by
        rw [← hcn]; exact hc
      have hcv : (cf l).2 = cVertex := vx_emove_src _ _ _ hcn'
      have hcu : colAt r u l = cVertex := hcl.symm.trans hcv
      rw [hpn] at hph
      cases hph
      rw [hcv, hcf, hpos]
      have hVh := vx_held inst r d hadm x y t₀ t hH hW hpf u hu hut' l a cf hcu hph0
      rcases vx_tgt hVh hσ with h | ⟨c1, c2, hd, h⟩
      · exact Or.inl h
      · right
        obtain ⟨s, hs, h3, h4⟩ := vx_tgt_side (hH u hu hut') (hW u hu hut') hcu c1 c2 hd
        rw [h, vx_v0, hcxs c1 c2]
        exact vx_side_pos hs h3 h4
    · have hcc : colAt r (u + 1) l = colAt r u l := by
        by_contra hne
        rw [hcol hne] at he
        cases he
      have hcu := hcc.symm.trans hc
      obtain ⟨c1, c2⟩ := vx_emove_cols hE hEm l hcu
      rw [hp1] at hph
      cases hph
      have hq : q ∈ segment ℝ (r.posAt u l) z := hon
      have hpos : r.posAt (u + 1) l = q := hc1
      rw [hpos, hcxs c1 c2]
      rcases ih hut' l z hcu hph0 with h | h
      · left
        rw [← h, segment_same] at hq
        exact (Set.mem_singleton_iff.1 hq).symm
      · exact Or.inr (vx_seg_side hq _ h)
    · rw [hp1] at hph; cases hph

/-- **The reservation of a `vertex`/`emove` robot** (with any held snapshot): horizontal, and on the
robot's side of the centre line. -/
theorem vx_res {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s)
    (hpf : ∀ s ≤ t, ∀ m, colAt r s m ∈ pivFam → m = x ∨ m = y) (l : Fin k)
    (hl : colAt r t l = cVertex ∨ colAt r t l = cEmove) :
    ∀ z ∈ res r t l, z 1 = r.posAt t l 1 ∧
      (z = r.posAt t l ∨ 0 < (r.posAt t l 0 - cxAt r x y t) * (z 0 - cxAt r x y t)) := by
  have hE : ExpPart r x y t₀ t := (hH t ht le_rfl).2.2.2.2.2.1
  have hT : tgt r t l = r.posAt t l ∨ (tgt r t l 1 = r.posAt t l 1 ∧
      0 < (r.posAt t l 0 - cxAt r x y t) * (tgt r t l 0 - cxAt r x y t)) := by
    cases hph : (r.state t).phase l with
    | idle => left; simp [tgt, hph]
    | moving z =>
      have hz : tgt r t l = z := by unfold tgt; rw [hph]
      rw [hz]
      rcases hl with hl | hl
      · exact Or.inl (vx_pending inst r d hadm t l z hl hph)
      · obtain ⟨c1, c2⟩ := vx_emove_cols hE (hW t ht le_rfl).1 l hl
        rcases vx_emove inst r d hadm x y t₀ t hH hW hpf t ht le_rfl l z hl hph with h | h
        · exact Or.inl h
        · exact Or.inr ⟨(vx_exp hE c1 c2).2.2 l hl z hph, h⟩
    | looked a cf =>
      obtain ⟨hp1, hc1, σ, hσ, htg⟩ := tgt_looked inst r d hadm t l a cf hph
      rw [hp1, hc1] at htg
      rcases hl with hl | hl
      · rw [hl] at htg
        rcases vx_tgt (vx_held inst r d hadm x y t₀ t hH hW hpf t ht le_rfl l a cf hl hph) hσ with
          h | ⟨c1, c2, hd, h⟩
        · exact Or.inl (htg.trans h)
        · right
          obtain ⟨s, hs, h3, h4⟩ := vx_tgt_side (hH t ht le_rfl) (hW t ht le_rfl) hl c1 c2 hd
          rw [htg, h, vx_v0, vx_v1]
          exact ⟨rfl, vx_side_pos hs h3 h4⟩
      · left
        rw [htg, hl]
        unfold gRule
        dsimp only
        rw [vx_bemove]
        exact Bridge.fb_flip_flip hσ _
  intro z hz
  have hz' : z ∈ segment ℝ (r.posAt t l) (tgt r t l) := hz
  rcases hT with h | ⟨h1, h2⟩
  · rw [h, segment_same] at hz'
    have := Set.mem_singleton_iff.1 hz'
    exact ⟨by rw [this], Or.inl this⟩
  · refine ⟨le_antisymm ?_ ?_, Or.inr ?_⟩
    · have := vx_seg_lin hz' 0 (-1) (-(r.posAt t l 1)) (by linarith) (by linarith)
      linarith
    · have := vx_seg_lin hz' 0 1 (r.posAt t l 1) (by linarith) (by linarith)
      linarith
    · rw [segment_symm] at hz'
      have := vx_seg_side hz' (cxAt r x y t) (by rw [mul_comm]; exact h2)
      rw [mul_comm]; exact this

/-- The outputs of an `off`/`mid` robot. -/
theorem vx_off_out (p : P) (col : Col) (O : Finset (P × Col)) (hcol : col = cOff ∨ col = cMid) :
    (bRule p col O).1 ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupExSegLin.off_out p col O hcol

/-- ***Look*s of a `vertex` robot** (its horizontal move to the doubled circle) are safe given the prefix certificate.** -/
theorem look_arr_s1_vertex :
    LookSafeS1 (fun c => c = cVertex) := by
  intro k inst hk hinj hfat r d hadm Y a b hS t i hcert hev hidle hcol0 j hj
  have hcol : colAt r t i = cVertex := hcol0
  have hjl : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    intro h
    have h1 := h.1
    rw [hev] at h1
    cases h1
    exact hj rfl
  have hpi : r.posAt (t + 1) i = r.posAt t i := (vx_look r t i hev i).1
  have hpj : r.posAt (t + 1) j = r.posAt t j := (vx_look r t i hev j).1
  have hresj := (si_res_step r t j hjl).1
  obtain ⟨hinv, hent, hcase⟩ := hcert t le_rfl
  rcases hcase with ⟨hG, -⟩ | hpost
  · -- before the first ready time no robot shows `vertex`
    exfalso
    by_cases hab : i = a ∨ i = b
    · rcases ((hG i).2 hab) with ⟨hc | hc, -⟩ | ⟨hc, -⟩ | ⟨hc | hc | hc, -⟩ <;>
        (rw [hcol] at hc; exact absurd hc (by decide))
    · push Not at hab
      rcases ((hG i).1 hab.1 hab.2).1 with hc | hc <;>
        (rw [hcol] at hc; exact absurd hc (by decide))
  obtain ⟨x, y, t₀, hxy, ht0, ⟨-, hwin⟩, harr⟩ := hpost
  have hpf : ∀ s ≤ t, ∀ m, colAt r s m ∈ pivFam → m = x ∨ m = y := by
    intro s hs m hm
    by_contra hc
    push Not at hc
    apply hent s hs m _ (Finset.mem_union_right _ hm)
    rw [← hxy]
    simp [hc.1, hc.2]
  have hW := hwin t ht0 le_rfl
  have hAW := harr t ht0 le_rfl
  obtain ⟨-, -, hPiv, hRest, hDodge, hExp, -, -⟩ := id hAW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hHeld, hND, ⟨-, -, -, -, hVR⟩, hVH⟩ := id hW
  -- the new target of `i`
  have htgt : tgt r (t + 1) i = r.posAt t i ∨
      (colAt r t x = cExpansion ∧ colAt r t y = cExpansion ∧
        dist (r.posAt t i) !₂[cxAt r x y t, lpY r x t₀] = radAt r x y t ∧
        tgt r (t + 1) i = !₂[cxAt r x y t + sgn (r.posAt t i 0 - cxAt r x y t) *
          Real.sqrt ((2 * radAt r x y t) ^ 2 - (r.posAt t i 1 - lpY r x t₀) ^ 2),
          r.posAt t i 1]) := by
    rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
      ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · left
      rw [(si_tgt_congr r t i hc hp).2]
      simp [tgt, hidle]
    · obtain ⟨hp1, hc1, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) i _ _ hp
      rw [hp1, hc1, hpi, (vx_look r t i hev i).2, hcol] at htg
      have hV := vx_fresh hAW.2 (hpf t le_rfl) i hcol (r.state t).seen rfl
      rw [htg]
      exact vx_tgt hV hσ
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  rcases htgt with hst | ⟨c1, c2, hd, hmv⟩
  · -- the robot stays: the invariant at `t`
    intro p hp q hq
    have hp' : p = r.posAt t i := by
      have hp2 : p ∈ segment ℝ (r.posAt (t + 1) i) (tgt r (t + 1) i) := hp
      rw [hpi, hst, segment_same] at hp2
      exact Set.mem_singleton_iff.1 hp2
    rw [hpi, hpj]
    exact hinv i j hj.symm p (by rw [hp']; exact left_mem_segment ℝ _ _) q (hresj hq)
  -- the robot moves away from the centre line at its own height
  obtain ⟨s, hs, h3, h4⟩ := vx_tgt_side hAW hW hcol c1 c2 hd
  have hexp : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam := by
    left; rw [c1]; decide
  have hhi : lpY r x t₀ + 3 ≤ r.posAt t i 1 := (hVH.1 i (by rw [hcol]; decide)).1
  have hTi : ∀ u ∈ res r (t + 1) i, u 1 = r.posAt t i 1 ∧ 3 ≤ s * (u 0 - cxAt r x y t) := by
    intro u hu
    have hu' : u ∈ segment ℝ (r.posAt (t + 1) i) (tgt r (t + 1) i) := hu
    rw [hpi] at hu'
    have hm0 : 3 ≤ s * (tgt r (t + 1) i 0 - cxAt r x y t) := by rw [hmv, vx_v0]; exact h4
    have hm1 : tgt r (t + 1) i 1 = r.posAt t i 1 := by rw [hmv, vx_v1]
    have g1 := vx_seg_lin hu' 0 1 (r.posAt t i 1) (by linarith) (by linarith)
    have g2 := vx_seg_lin hu' 0 (-1) (-(r.posAt t i 1)) (by linarith) (by linarith)
    have g3 := vx_seg_lin hu' s 0 (3 + s * cxAt r x y t) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  intro u hu z hz
  have hz' := hresj hz
  obtain ⟨hu1, hu0⟩ := hTi u hu
  have hd2 : 2 < dist u z := by
    have hy := vx_abs_y u z
    have hy1 := le_abs_self (u 1 - z 1)
    have hy2 := neg_abs_le (u 1 - z 1)
    have hzs : z ∈ segment ℝ (r.posAt t j) (tgt r t j) := hz'
    by_cases hjp : j = x ∨ j = y
    · -- a pivot: its reservation is on `L_p`
      have hL : r.posAt t j 1 = lpY r x t₀ ∧ tgt r t j 1 = lpY r x t₀ := by
        rcases hjp with h | h
        · rw [h]; exact ⟨hPiv.2.2.1, hPiv.2.2.2.2.2.2.1⟩
        · rw [h]; exact ⟨hPiv.2.2.2.1, hPiv.2.2.2.2.2.2.2⟩
      have g := vx_seg_lin hzs 0 (-1) (-(lpY r x t₀)) (by linarith [hL.1]) (by linarith [hL.2])
      linarith
    push Not at hjp
    have hcls2 : ∀ c : Col, c ∈ restFam → c ∉ dodgeFam →
        (c = cOff ∨ c = cMid) ∨ (c = cVertex ∨ c = cEmove) := by decide
    rcases hcls2 _ (hRest.1 j hjp.1 hjp.2) (hND hexp j).1 with hom | hve
    · -- an `off`/`mid` robot stays more than `5` below `L_p`
      have hlow : r.posAt t j 1 + 5 < (lpY r x t₀) := by
        rcases hDodge.1 j hom with h' | ⟨h', -⟩ <;> linarith
      have htj : tgt r t j = r.posAt t j := by
        cases hph : (r.state t).phase j with
        | idle => simp [tgt, hph]
        | moving y' =>
          have : tgt r t j = y' := by unfold tgt; rw [hph]
          rw [this]; exact offmid_pending inst r d hadm t j y' hom hph
        | looked a' cf =>
          obtain ⟨hp1, hc1, σ', hσ', ht⟩ := tgt_looked inst r d hadm t j a' cf hph
          have g1 := hHeld j a' cf hph hom σ' hσ'
          have g2 := (hND hexp j).2 a' cf hph hom σ' hσ'
          have g3 : (gRule σ' (cf j).1 (cf j).2 (gviewF cf j)).1 ∈
              ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam :=
            vx_off_out _ _ _ (by rw [hc1]; exact hom)
          have hcls : ∀ c : Col, c ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam →
              c ∉ candFam ∪ pivFam → c ∉ ({cAlign1, cMv1, cAlign1o} : Finset Col) →
              c = cOff ∨ c = cMid := by decide
          rw [ht, offmid_grule_tgt hσ' _ _ _ (hcls _ g3 g1 g2), hp1]
      rw [htj, segment_same, Set.mem_singleton_iff] at hzs
      rw [hzs] at hy hy1 ⊢
      linarith
    · -- a `vertex`/`emove` robot
      have hmem : colAt r t j ∈ ({cVertex, cEmove} : Finset Col) := by
        rcases hve with h' | h' <;> rw [h'] <;> decide
      obtain ⟨hz1, hz0⟩ := vx_res inst r d hadm x y t₀ t ht0 harr hwin hpf j hve z hz'
      by_cases hsd : 0 < (r.posAt t i 0 - cxAt r x y t) * (r.posAt t j 0 - cxAt r x y t)
      · -- same side: `VertexRows`
        have g := hVR.1 i j hj.symm (by rw [hcol]; decide) hmem hsd
        rw [← hu1, ← hz1] at g
        linarith
      · -- other side: the whole reservation of `j` is there
        have g0 : s * (r.posAt t j 0 - cxAt r x y t) ≤ 0 := by
          by_contra! hc
          apply hsd
          rcases hs with rfl | rfl
          · exact mul_pos (by linarith) (by linarith)
          · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have g1 : s * (z 0 - cxAt r x y t) ≤ 0 := by
          rcases hz0 with h | h
          · rw [h]; exact g0
          · by_contra! hc
            rcases hs with rfl | rfl
            · have : (r.posAt t j 0 - cxAt r x y t) * (z 0 - cxAt r x y t) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
              linarith
            · have : (r.posAt t j 0 - cxAt r x y t) * (z 0 - cxAt r x y t) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
              linarith
        have hx := pc_abs_x u z
        have hx1 := le_abs_self (u 0 - z 0)
        have hx2 := neg_abs_le (u 0 - z 0)
        rcases hs with rfl | rfl <;> linarith
  exact ⟨hd2.le, Or.inr hd2⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Vertex
