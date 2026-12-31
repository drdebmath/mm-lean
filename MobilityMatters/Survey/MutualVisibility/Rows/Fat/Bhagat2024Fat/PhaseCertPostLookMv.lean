module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrDodge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Exp
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Vertex

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertPostLookMv (piece of #3821)

**Post-ready Look of an dodging robot (`move1`–`move3`: moves to `h2`, `h3`, `u_k`) is safe**, case-free: the hypotheses are only `Inv` on the
prefix, `Entrants` and the arranged clause `PostQ` at the *Look* (ArrInvW + Win on the window), so
that case S1 (#3798) and case S2 (#3821) share it.

| source | Lean name | status |
|---|---|---|
| (geometry) the ways `h2 → h3` and `h3 → u_k` are clear of the arc, of the low robots and of the other side | `pm_clear2`, `pm_clear3` | PROVED |
| (geometry) the top `vertex` robot of the own side is in sight from `h2` and from `h3` | `pm_sight2`, `pm_sight3`, `pm_see` | PROVED |
| (run level) reservations of the other robots while a robot dodges on side `e` | `pm_resv` | PROVED |
| (run level) the top of side `e` is constant while a robot dodges there; `topY` of its view is that top | `pm_top_step`, `pm_view` | PROVED |
| (run level) an idle `move3` robot stands at `h3` of the current top | `pm_h3` | PROVED |
| [Bhagat2024Fat] §3.3–3.8 (after the first ready time) | `post_look_mv` | PROVED (from `Inv`, `Entrants` and `PostQ` at the *Look*) |

Proof.  `move1`: the way to `h2` is the clause `DodgePath`.  `move2`: the robot stands at `h2`
(`DodgePart`).  `move3`: at one time the clauses place an idle `move3` robot only somewhere in the
half disc of its side (#3938); its place `h3` is recovered by induction over the window `[t₀, t]` of
`PostQ`, because the top of its side does not change while it dodges (`DodgeExcl`: no `move4` robot
on its side; `EmoveExp`: no `emove` robot).
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertPostLookMv

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! ## Geometry -/

theorem pm_dx {e : ℝ} (he : e = 1 ∨ e = -1) (u z : P) : e * (u 0 - z 0) ≤ dist u z := by
  have h := pc_abs_x u z
  have h1 := le_abs_self (u 0 - z 0)
  have h2 := neg_abs_le (u 0 - z 0)
  rcases he with rfl | rfl <;> linarith

theorem pm_dy (u z : P) : u 1 - z 1 ≤ dist u z :=
  (le_abs_self _).trans (PhaseCertLookS1Vertex.vx_abs_y u z)

theorem pm_sgn_eq {e e' a : ℝ} (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) (h : 0 < e * a)
    (h' : 0 < e' * a) : e' = e := by
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> first | rfl | (exfalso; linarith)

theorem pm_sgn_neg {e e' a : ℝ} (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) (h : ¬ 0 < e * a)
    (h' : 0 < e' * a) : e' = -e := by
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
    first | (exfalso; exact h h') | norm_num

/-- The half width of `S(t)` at height `τ ≤ R - 4`. -/
theorem pm_sqrt {R τ : ℝ} (hR : 7 ≤ R) (h0 : 0 ≤ τ) (h1 : τ ≤ R - 4) :
    63 / 10 ≤ Real.sqrt (R ^ 2 - τ ^ 2) := by
  have h2 : τ ^ 2 ≤ (R - 4) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : 40 ≤ R ^ 2 - τ ^ 2 := by nlinarith only [h2, hR]
  have hs := Real.sq_sqrt (show 0 ≤ R ^ 2 - τ ^ 2 by linarith)
  have hn := Real.sqrt_nonneg (R ^ 2 - τ ^ 2)
  by_contra! hc
  nlinarith only [mul_nonneg hn (sub_nonneg.2 hc.le), hs, h3, hc]

/-- The half width three higher. -/
theorem pm_sqrt4 {R τ : ℝ} (hR : 7 ≤ R) (h0 : 0 ≤ τ) (h1 : τ ≤ R - 4) :
    36 / 10 ≤ Real.sqrt (R ^ 2 - (τ + 3) ^ 2) ∧
      Real.sqrt (R ^ 2 - (τ + 3) ^ 2) ≤ Real.sqrt (R ^ 2 - τ ^ 2) := by
  have h2 : (τ + 3) ^ 2 ≤ (R - 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 : 13 ≤ R ^ 2 - (τ + 3) ^ 2 := by nlinarith only [h2, hR]
  have hs := Real.sq_sqrt (show 0 ≤ R ^ 2 - (τ + 3) ^ 2 by linarith)
  have hn := Real.sqrt_nonneg (R ^ 2 - (τ + 3) ^ 2)
  constructor
  · by_contra! hc
    nlinarith only [mul_nonneg hn (sub_nonneg.2 hc.le), hs, h3, hc]
  · exact Real.sqrt_le_sqrt (by nlinarith only [h0])

/-- A point of `S(t)` on side `e` at height at most `τ` is at least the half width at `τ` away
from the centre line. -/
theorem pm_arc {e c Y R τ : ℝ} (he : e = 1 ∨ e = -1) {q : P} (hq0 : 0 < e * (q 0 - c))
    (hq : (q 0 - c) ^ 2 + (q 1 - Y) ^ 2 = R ^ 2) (h1 : Y ≤ q 1) (h2 : q 1 ≤ Y + τ) :
    Real.sqrt (R ^ 2 - τ ^ 2) ≤ e * (q 0 - c) := by
  have hee := sq_sigma he
  have h3 : (q 1 - Y) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine Real.sqrt_le_iff.2 ⟨hq0.le, ?_⟩
  have h4 : (e * (q 0 - c)) ^ 2 = (q 0 - c) ^ 2 := by
    linear_combination (q 0 - c) ^ 2 * hee
  rw [h4]
  linarith

/-- The points the others may reserve: more than `2` below `L_p`, not on side `e`, or on the arc of
side `e` at height at most `B`. -/
abbrev PmOther (e c Y R B : ℝ) (q : P) : Prop :=
  q 1 + 2 < Y ∨ e * (q 0 - c) ≤ 0 ∨
    (0 < e * (q 0 - c) ∧ (q 0 - c) ^ 2 + (q 1 - Y) ^ 2 = R ^ 2 ∧ Y ≤ q 1 ∧ q 1 ≤ B)

/-- The point `h2` of side `e`. -/
abbrev Pm2 (c Y e : ℝ) (z : P) : Prop := e * (z 0 - c) = 3 ∧ z 1 = Y + 1

/-- The point `h3` of side `e` for the top height `T`: at height `max T (Y + 1)` (deviation (xiv)
of `Program`). -/
abbrev Pm3 (c R Y e T : ℝ) (z : P) : Prop :=
  e * (z 0 - c) = Real.sqrt (R ^ 2 - (max T (Y + 1) - Y) ^ 2) / 2 ∧ z 1 = max T (Y + 1)

/-- The point `u_k` of side `e` for the top height `T`. -/
abbrev Pm4 (c R Y e T : ℝ) (z : P) : Prop :=
  e * (z 0 - c) = Real.sqrt (R ^ 2 - (T + 3 - Y) ^ 2) ∧ z 1 = T + 3

open PhaseCertArrDodge PhaseCertLookS1Vertex in
/-- **The way `h2 → h3` is clear.** -/
theorem pm_clear2 {e c Y R T : ℝ} (he : e = 1 ∨ e = -1) (hR : 7 ≤ R) (hT0 : Y ≤ T)
    (hT1 : T ≤ Y + R - 4) {p p' z q : P} (hp : Pm2 c Y e p) (hp' : Pm3 c R Y e T p')
    (hz : z ∈ segment ℝ p p') (hq : PmOther e c Y R T q) : 2 < dist z q := by
  obtain ⟨a0, a1⟩ := hp'
  have hTm := le_max_left T (Y + 1)
  replace hT1 : max T (Y + 1) ≤ Y + R - 4 := max_le hT1 (by linarith)
  replace hT0 := hT0.trans hTm
  replace hq : PmOther e c Y R (max T (Y + 1)) q :=
    hq.imp_right fun h => h.imp_right fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hTm⟩
  generalize max T (Y + 1) = T at *
  have hS := pm_sqrt hR (sub_nonneg.2 hT0) (by linarith : T - Y ≤ R - 4)
  obtain ⟨hp0, hp1⟩ := hp
  have z1 := vx_seg_lin hz 0 1 Y (by linarith) (by linarith)
  have z0 := vx_seg_lin hz e 0 (3 + e * c) (by linarith) (by linarith)
  have z2 := vx_seg_lin hz (-e) 0 (-(Real.sqrt (R ^ 2 - (T - Y) ^ 2) / 2) - e * c)
    (by linarith) (by linarith)
  rcases hq with h | h | ⟨h1, h2, h3, h4⟩
  · have := pm_dy z q; linarith
  · have := pm_dx he z q; linarith
  · have hA := pm_arc he h1 h2 h3 (by linarith : q 1 ≤ Y + (T - Y))
    have := pm_dx he q z
    rw [dist_comm]
    linarith

open PhaseCertArrDodge PhaseCertLookS1Vertex in
/-- **The way `h3 → u_k` is clear.** -/
theorem pm_clear3 {e c Y R T : ℝ} (he : e = 1 ∨ e = -1) (hR : 7 ≤ R) (hT0 : Y ≤ T)
    (hT1 : T ≤ Y + R - 4) {p p' z q : P} (hp : Pm3 c R Y e T p) (hp' : Pm4 c R Y e T p')
    (hz : z ∈ segment ℝ p p') (hq : PmOther e c Y R T q) : 2 < dist z q := by
  have hTm := le_max_left T (Y + 1)
  have hTm1 : max T (Y + 1) ≤ Y + R - 4 := max_le hT1 (by linarith)
  have hS := pm_sqrt hR (sub_nonneg.2 (hT0.trans hTm)) (by linarith : max T (Y + 1) - Y ≤ R - 4)
  have hS6 : Real.sqrt (R ^ 2 - (max T (Y + 1) - Y) ^ 2) ≤ Real.sqrt (R ^ 2 - (T - Y) ^ 2) := by
    have := pow_le_pow_left₀ (sub_nonneg.2 hT0) (sub_le_sub_right hTm Y) 2
    exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨a0, a1⟩ := hp
  generalize max T (Y + 1) = T' at *
  obtain ⟨hS4, hS5⟩ := pm_sqrt4 hR (sub_nonneg.2 hT0) (by linarith : T - Y ≤ R - 4)
  obtain ⟨b0, b1⟩ := hp'
  rw [show T + 3 - Y = T - Y + 3 by ring] at b0
  have z1 := vx_seg_lin hz 0 1 Y (by linarith) (by linarith)
  have z0 := vx_seg_lin hz e 0 (3 + e * c) (by linarith) (by linarith)
  rcases hq with h | h | ⟨h1, h2, h3, h4⟩
  · have := pm_dy z q; linarith
  · have := pm_dx he z q; linarith
  · have hA := pm_arc he h1 h2 h3 (by linarith : q 1 ≤ Y + (T - Y))
    obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := pc_segment_parameter p p' z hz
    have e0 : (p + u • (p' - p)) 0 = p 0 + u * (p' 0 - p 0) := by simp
    have e1 : (p + u • (p' - p)) 1 = p 1 + u * (p' 1 - p 1) := by simp
    have hX : (1 - u) * (63 / 20) ≤ e * (q 0 - c) - e * ((p + u • (p' - p)) 0 - c) := by
      rw [e0]
      have k1 := mul_nonneg hu0 (sub_nonneg.2 hS5)
      have k2 := mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hS)
      have k4 := mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hS6)
      have k3 : e * (p 0 + u * (p' 0 - p 0) - c) =
          (1 - u) * (e * (p 0 - c)) + u * (e * (p' 0 - c)) := by ring
      rw [k3, a0, b0]
      nlinarith only [k1, k2, k4, hA]
    have hV : 3 * u ≤ (p + u • (p' - p)) 1 - q 1 := by
      rw [e1, a1, b1]
      nlinarith only [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hTm), h4]
    by_contra hc
    have h5 := pow_le_pow_left₀ dist_nonneg (not_lt.1 hc) 2
    rw [pc_dist_sq] at h5
    have h6 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hu1) (by norm_num)) hX 2
    have h7 := pow_le_pow_left₀ (by linarith) hV 2
    have h8 : (e * (q 0 - c) - e * ((p + u • (p' - p)) 0 - c)) ^ 2 =
        ((p + u • (p' - p)) 0 - q 0) ^ 2 := by
      rcases he with rfl | rfl <;> ring
    rw [h8] at h6
    nlinarith only [h5, h6, h7, sq_nonneg (u - 13 / 25), hu0, hu1]

open PhaseCertArrDodge PhaseCertLookS1Vertex in
/-- **The line of sight from `h2` to the top `vertex` robot** `v` of the own side. -/
theorem pm_sight2 {e c Y R T : ℝ} (he : e = 1 ∨ e = -1) (hR : 7 ≤ R) (hT0 : Y + 3 ≤ T)
    (hT1 : T ≤ Y + R - 4) {p v z q : P} (hp : Pm2 c Y e p) (hv0 : 0 < e * (v 0 - c))
    (hv : (v 0 - c) ^ 2 + (v 1 - Y) ^ 2 = R ^ 2) (hv1 : v 1 = T) (hz : z ∈ segment ℝ p v)
    (hq : PmOther e c Y R (T - 3) q) : 1 < dist z q := by
  have hee := sq_sigma he
  have hS := pm_sqrt hR (by linarith : 0 ≤ T - Y) (by linarith : T - Y ≤ R - 4)
  have hSv := pm_arc he hv0 hv (by linarith) (by linarith : v 1 ≤ Y + (T - Y))
  obtain ⟨hp0, hp1⟩ := hp
  have z1 := vx_seg_lin hz 0 1 (Y + 1) (by linarith) (by linarith)
  have z0 := vx_seg_lin hz e 0 (3 + e * c) (by linarith) (by linarith)
  rcases hq with h | h | ⟨h1, h2, h3, h4⟩
  · have := pm_dy z q; linarith
  · have := pm_dx he z q; linarith
  · have ha : (e * (q 0 - c)) ^ 2 + (q 1 - Y) ^ 2 = R ^ 2 := by
      linear_combination h2 + (q 0 - c) ^ 2 * hee
    have hb : (e * (v 0 - c)) ^ 2 + (T - Y) ^ 2 = R ^ 2 := by
      rw [← hv1]
      linear_combination hv + (v 0 - c) ^ 2 * hee
    have hk := mul_nonneg (by linarith : 0 ≤ (T - Y) - (q 1 - Y) - 3)
      (by linarith : 0 ≤ (T - Y) + (q 1 - Y))
    have hab : e * (v 0 - c) ≤ e * (q 0 - c) := by
      by_contra! hc
      have := mul_self_lt_mul_self h1.le hc
      nlinarith only [this, hk, ha, hb, h3, h4]
    have d1 := pm_dx he q z
    have d2 := pm_dy z q
    rw [dist_comm] at d1
    by_cases hcase : 9 / 2 ≤ e * (q 0 - c) - (q 1 - Y)
    · have := vx_seg_lin hz (-e) 1 (5 / 2 - e * (q 0 - c) - e * c + q 1)
        (by linarith) (by linarith)
      linarith
    · have hcase' := not_le.1 hcase
      have hgap : 1 < e * (q 0 - c) - e * (v 0 - c) := by
        by_contra! hc
        have k1 := mul_nonneg (sub_nonneg.2 hc)
          (by linarith : 0 ≤ e * (q 0 - c) + e * (v 0 - c))
        nlinarith only [k1, hk, ha, hb, hcase', hab, h3, h4]
      have := dg_seg_lt e 0 (e * (q 0 - c) - 1 + e * c) (by linarith) (by linarith) hz
      linarith

open PhaseCertArrDodge PhaseCertLookS1Vertex in
/-- **The line of sight from `h3` to the top `vertex` robot** of the own side: horizontal. -/
theorem pm_sight3 {e c Y R T : ℝ} (he : e = 1 ∨ e = -1) (hR : 7 ≤ R) (hT0 : Y + 3 ≤ T)
    (hT1 : T ≤ Y + R - 4) {p v z q : P} (hp : Pm3 c R Y e T p) (hv0 : 0 < e * (v 0 - c))
    (hv : (v 0 - c) ^ 2 + (v 1 - Y) ^ 2 = R ^ 2) (hv1 : v 1 = T) (hz : z ∈ segment ℝ p v)
    (hq : PmOther e c Y R (T - 3) q) : 1 < dist z q := by
  have hS := pm_sqrt hR (by linarith : 0 ≤ T - Y) (by linarith : T - Y ≤ R - 4)
  have hSv := pm_arc he hv0 hv (by linarith) (by linarith : v 1 ≤ Y + (T - Y))
  obtain ⟨a0, a1⟩ := hp
  rw [max_eq_left (by linarith)] at a0 a1
  have z1 := vx_seg_lin hz 0 1 T (by linarith) (by linarith)
  have z0 := vx_seg_lin hz e 0 (3 + e * c) (by linarith) (by linarith)
  rcases hq with h | h | ⟨h1, h2, h3, h4⟩
  · have := pm_dy z q; linarith
  · have := pm_dx he z q; linarith
  · have := pm_dy z q; linarith

/-- Boundary sight along the centre segment. -/
theorem pm_sees {k : ℕ} (c : Fin k → P) (i j : Fin k) (hsep : 2 ≤ dist (c i) (c j))
    (h : ∀ l, l ≠ i → l ≠ j → ∀ z ∈ segment ℝ (c i) (c j), 1 < dist z (c l)) :
    SeesFatBoundary c i j := by
  refine seesFatBoundary_of_openSegment hsep fun l h1 h2 => ?_
  apply Set.eq_empty_iff_forall_notMem.2
  rintro z ⟨hz, hb⟩
  exact absurd (Metric.mem_closedBall.1 hb)
    (not_le.2 (h l h1 h2 z (openSegment_subset_segment ℝ _ _ hz)))

/-! ## Rule level -/

theorem pm_al2 (p : P) (O : Finset (P × Col)) : bRule p cAlign2 O = (cOff, p) := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]

theorem pm_mv4 (p : P) (O : Finset (P × Col)) : bRule p cMv4 O = (cVertex, p) := by
  simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false]

theorem pm_vertex_out (p : P) (O : Finset (P × Col)) :
    (bRule p cVertex O).1 = cVertex ∨ (bRule p cVertex O).1 = cEmove := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  unfold vertexRule
  split_ifs
  · right; rfl
  · left; rfl

open PhaseCertArrDodge PhaseCertLookS1Vertex in
/-- Sources of `vertex`. -/
theorem pm_vertex_src (p : P) (col : Col) (O : Finset (P × Col)) (h : (bRule p col O).1 = cVertex) :
    col = cVertex ∨ col = cEmove ∨ col = cMv4 := by
  by_contra hne
  have hcls : ∀ c : Col, ¬ (c = cVertex ∨ c = cEmove ∨ c = cMv4) → (c = cOff ∨ c = cMid) ∨
      (c = cAlign1 ∨ c = cAlign1o) ∨ c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cCand ∨ c = cVmove ∨
      c = cHmove ∨ c = cAmove ∨ c = cPivot ∨ c = cPrefree ∨ c = cFree ∨ c = cExpansion ∨
      c = cPemove ∨ c = cExpanded ∨ c = cAlign2 := by decide
  rcases hcls col hne with hom | hal | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · have := vx_off_out p col O hom
    rw [h] at this
    exact absurd this (by decide)
  · rcases dg_al1 p col hal O with ⟨-, hb⟩ | hb <;> rw [hb] at h <;> dsimp only at h <;>
      rcases hal with e | e <;> subst e <;> exact absurd h (by decide)
  · rcases dg_mv1 p O with ⟨-, hb⟩ | hb <;> rw [hb] at h <;> dsimp only at h <;>
      exact absurd h (by decide)
  · rcases dg_mv2 p O with ⟨-, hb⟩ | hb <;> rw [hb] at h <;> dsimp only at h <;>
      exact absurd h (by decide)
  · rcases dg_mv3 p O with ⟨-, hb⟩ | hb <;> rw [hb] at h <;> dsimp only at h <;>
      exact absurd h (by decide)
  all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h
  all_goals first
    | (exact absurd h (by decide))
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

open PhaseCertArrDodge PhaseCertLookS1Vertex in
/-- Sources of `move3`. -/
theorem pm_mv3_src (p : P) (col : Col) (O : Finset (P × Col)) (h : (bRule p col O).1 = cMv3) :
    col = cMv2 ∨ col = cMv3 := by
  rcases dg_src p col O (by rw [h]; decide) with hc | hc | hc | hc | hc | hc
  · have := vx_off_out p col O (Or.inl hc)
    rw [h] at this
    exact absurd this (by decide)
  · have := vx_off_out p col O (Or.inr hc)
    rw [h] at this
    exact absurd this (by decide)
  · rcases dg_al1 p col hc O with ⟨-, hb⟩ | hb <;> rw [hb] at h <;> dsimp only at h <;>
      rcases hc with e | e <;> subst e <;> exact absurd h (by decide)
  · subst hc
    rcases dg_mv1 p O with ⟨-, hb⟩ | hb <;> rw [hb] at h <;> dsimp only at h <;>
      exact absurd h (by decide)
  · exact Or.inl hc
  · exact Or.inr hc

/-- A target on the own side, in a flipped frame. -/
theorem pm_ok {σ e c κ y : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) (hκ : 0 ≤ κ)
    (hy : y = σ * c + σ * e * κ) : 0 ≤ e * (σ * y - c) := by
  have hss := sq_sigma hσ
  have hee := sq_sigma he
  have : e * (σ * y - c) = κ := by
    rw [hy]
    linear_combination (e * c + e * e * κ) * hss + κ * hee
  rw [this]
  exact hκ

open PhaseCertArrDodge in
/-- **The rule of a `move2` robot** of side `e` whose view has the top `T`: it stays, or moves to
`h3`. -/
theorem pm_rule2 {σ e c R Y T : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) {p : P}
    {O : Finset (P × Col)} (hs : 0 < e * (p 0 - c))
    (hv : TwoPiv O → pY O = Y ∧ cx O = σ * c ∧ rad O = R ∧ topY O (σ * e) = T) :
    ((bRule (flipX σ p) cMv2 O).1 = cMv2 ∧ flipX σ (bRule (flipX σ p) cMv2 O).2 = p) ∨
      Pm3 c R Y e T (flipX σ (bRule (flipX σ p) cMv2 O).2) := by
  have hss := sq_sigma hσ
  have hee := sq_sigma he
  rcases dg_mv2 (flipX σ p) O with ⟨hT, hb⟩ | hb
  · right
    obtain ⟨h1, h2, h3, h4⟩ := hv hT
    have hsg : sgn (flipX σ p 0 - cx O) = σ * e := by
      rw [flip_apply0, h2]; exact dg_sgn hσ he hs
    rw [hb, hsg]
    constructor
    · show e * (flipX σ !₂[_, _] 0 - c) = _
      rw [flip_apply0, dg_v0]
      unfold h3Y arcX
      rw [h4, h1, h2, h3]
      linear_combination
        (e * c + e * e * Real.sqrt (R ^ 2 - (max T (Y + 1) - Y) ^ 2) / 2) * hss +
        Real.sqrt (R ^ 2 - (max T (Y + 1) - Y) ^ 2) / 2 * hee
    · show flipX σ !₂[_, _] 1 = _
      rw [flip_apply1, dg_v1]
      unfold h3Y
      rw [h4, h1]
  · left
    rw [hb]
    exact ⟨rfl, Bridge.fb_flip_flip hσ p⟩

open PhaseCertArrDodge in
/-- **The rule of a `move3` robot** of side `e` whose view has the top `T`: it stays, or moves to
`u_k`. -/
theorem pm_rule3 {σ e c R Y T : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) {p : P}
    {O : Finset (P × Col)} (hs : 0 < e * (p 0 - c))
    (hv : TwoPiv O → pY O = Y ∧ cx O = σ * c ∧ rad O = R ∧ topY O (σ * e) = T) :
    flipX σ (bRule (flipX σ p) cMv3 O).2 = p ∨
      Pm4 c R Y e T (flipX σ (bRule (flipX σ p) cMv3 O).2) := by
  have hss := sq_sigma hσ
  have hee := sq_sigma he
  rcases dg_mv3 (flipX σ p) O with ⟨hT, hb⟩ | hb
  · right
    obtain ⟨h1, h2, h3, h4⟩ := hv hT
    have hsg : sgn (flipX σ p 0 - cx O) = σ * e := by
      rw [flip_apply0, h2]; exact dg_sgn hσ he hs
    rw [hb, hsg]
    constructor
    · show e * (flipX σ !₂[_, _] 0 - c) = _
      rw [flip_apply0, dg_v0, h4]
      unfold arcX
      rw [h1, h2, h3]
      linear_combination (e * c + e * e * Real.sqrt (R ^ 2 - (T + 3 - Y) ^ 2)) * hss +
        Real.sqrt (R ^ 2 - (T + 3 - Y) ^ 2) * hee
    · show flipX σ !₂[_, _] 1 = _
      rw [flip_apply1, dg_v1, h4]
  · left
    rw [hb]
    exact Bridge.fb_flip_flip hσ p

/-! ## Reservations of the other robots -/

theorem pm_mv_dodge : ∀ c : Col, c ∈ mvFam → c ∈ dodgeFam := by decide

open PhaseCertArrDodge in
theorem pm_pf {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (hs : s ≤ t) (m : Fin k) (h : colAt r s m ∈ pivFam) : m = x ∨ m = y := by
  by_contra hc
  push Not at hc
  exact W.ent s (by omega) m (by simp [hc.1, hc.2]) (Finset.mem_union_right _ h)

open PhaseCertArrDodge in
/-- The target of a robot by its phase. -/
theorem pm_tgt {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (l : Fin k) :
    tgt r s l = r.posAt s l ∨ (∃ z, (r.state s).phase l = .moving z ∧ tgt r s l = z) ∨
      ∃ (a : PlaneAdv k) (cf : Fin k → P × Col) (σ : ℝ), (r.state s).phase l = .looked a cf ∧
        (σ = 1 ∨ σ = -1) ∧ (cf l).1 = r.posAt s l ∧ (cf l).2 = colAt r s l ∧
        tgt r s l = flipX σ (bRule (flipX σ (r.posAt s l)) (colAt r s l)
          (flipO σ (gviewF cf l))).2 := by
  cases hph : (r.state s).phase l with
  | idle => left; simp [tgt, hph]
  | moving z =>
    right; left
    refine ⟨z, ?_, ?_⟩
    · rfl
    · unfold tgt; rw [hph]
  | looked a cf =>
    right; right
    obtain ⟨h1, h2, σ, hσ, h⟩ := tgt_looked inst r d W.adm s l a cf hph
    refine ⟨a, cf, σ, ?_, hσ, h1, h2, ?_⟩
    · rfl
    · rw [h, h1, h2]; rfl

open PhaseCertArrDodge in
/-- **A held snapshot of a dodging robot aims at its own side.** -/
theorem pm_own {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (l : Fin k) (a : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state s).phase l = .looked a cf) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ)
    (he : e = 1 ∨ e = -1) (hpe : 0 < e * (r.posAt s l 0 - cxAt r x y s))
    (hc : colAt r s l = cMv1 ∨ colAt r s l = cMv2 ∨ colAt r s l = cMv3) :
    0 ≤ e * (flipX σ (bRule (flipX σ (r.posAt s l)) (colAt r s l)
      (flipO σ (gviewF cf l))).2 0 - cxAt r x y s) := by
  obtain ⟨m, h1, h2, hcf, -, -, hpa, hpb⟩ := dg_dsnap W s h0 hs l a cf hph
    (by rcases hc with h | h | h <;> rw [h] <;> decide)
  have hO : gviewF cf l = viewAt r m l := by rw [hcf]; rfl
  rw [hO]
  obtain ⟨hcs, -⟩ := dg_cx r x y hpa hpb
  have hview : TwoPiv (flipO σ (viewAt r m l)) →
      cx (flipO σ (viewAt r m l)) = σ * cxAt r x y s := fun hT => by
    rw [hcs]; exact (dg_view W m h1 (by omega) l hσ hT).2.1
  generalize flipO σ (viewAt r m l) = O at hview ⊢
  have hsg : TwoPiv O → sgn (flipX σ (r.posAt s l) 0 - cx O) = σ * e := fun hT => by
    rw [flip_apply0, hview hT]; exact dg_sgn hσ he hpe
  have stay : 0 ≤ e * (flipX σ (flipX σ (r.posAt s l)) 0 - cxAt r x y s) := by
    rw [Bridge.fb_flip_flip hσ]; exact hpe.le
  rcases hc with h | h | h <;> rw [h]
  · rcases dg_mv1 (flipX σ (r.posAt s l)) O with ⟨hT, hb⟩ | hb
    · rw [hb, hsg hT]
      show 0 ≤ e * (flipX σ !₂[_, _] 0 - _)
      rw [flip_apply0, dg_v0]
      refine pm_ok (κ := 3) hσ he (by norm_num) ?_
      rw [hview hT]; ring
    · rw [hb]; exact stay
  · rcases dg_mv2 (flipX σ (r.posAt s l)) O with ⟨hT, hb⟩ | hb
    · rw [hb, hsg hT]
      show 0 ≤ e * (flipX σ !₂[_, _] 0 - _)
      rw [flip_apply0, dg_v0]
      unfold arcX
      refine pm_ok (κ := Real.sqrt (rad O ^ 2 - (h3Y O (σ * e) - pY O) ^ 2) / 2) hσ he
        (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) ?_
      rw [hview hT]; ring
    · rw [hb]; exact stay
  · rcases dg_mv3 (flipX σ (r.posAt s l)) O with ⟨hT, hb⟩ | hb
    · rw [hb, hsg hT]
      show 0 ≤ e * (flipX σ !₂[_, _] 0 - _)
      rw [flip_apply0, dg_v0]
      unfold arcX
      refine pm_ok (κ := Real.sqrt (rad O ^ 2 - (topY O (σ * e) + 3 - pY O) ^ 2)) hσ he
        (Real.sqrt_nonneg _) ?_
      rw [hview hT]
    · rw [hb]; exact stay

open PhaseCertArrDodge PhaseCertLookS1Vertex in
/-- **The reservations of the others while the robot `i` dodges on side `e`**: more than `2` below
`L_p`, or on the other side of the centre line, or a resting pivot or `vertex` robot of the arc of
side `e`. -/
theorem pm_resv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (i : Fin k) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hi : colAt r s i ∈ mvFam) (hie : 0 < e * (r.posAt s i 0 - cxAt r x y s)) (l : Fin k)
    (hl : l ≠ i) (q : P) (hq : q ∈ res r s l) :
    q 1 + 2 < lpY r x t₀ ∨ e * (q 0 - cxAt r x y s) ≤ 0 ∨
      (q = r.posAt s l ∧ 0 < e * (r.posAt s l 0 - cxAt r x y s) ∧
        (r.posAt s l 0 - cxAt r x y s) ^ 2 + (r.posAt s l 1 - lpY r x t₀) ^ 2 =
          radAt r x y s ^ 2 ∧
        lpY r x t₀ ≤ r.posAt s l 1 ∧ (r.posAt s l 1 = lpY r x t₀ ∨ colAt r s l = cVertex)) := by
  have hPF := W.h8 s h0 (by omega) ⟨i, pm_mv_dodge _ hi⟩
  have hnE := dg_pf_not hPF
  obtain ⟨-, -, hP, hRe, hD, -⟩ := W.arr s h0 hs
  obtain ⟨hEm, -, -, hDE, -, -, -, -, -, -, hHeld, -, ⟨-, -, hMS, -, -⟩, hVH⟩ := W.win s h0 hs
  have hq' : q ∈ segment ℝ (r.posAt s l) (tgt r s l) := hq
  have low : r.posAt s l 1 + 2 < lpY r x t₀ → tgt r s l 1 + 2 < lpY r x t₀ →
      q 1 + 2 < lpY r x t₀ := fun h1 h2 => by
    have := dg_seg_lt 0 1 (lpY r x t₀ - 2) (by linarith) (by linarith) hq'
    linarith
  have side : e * (r.posAt s l 0 - cxAt r x y s) ≤ 0 → e * (tgt r s l 0 - cxAt r x y s) ≤ 0 →
      e * (q 0 - cxAt r x y s) ≤ 0 := fun h1 h2 => by
    have := vx_seg_lin hq' (-e) 0 (-(e * cxAt r x y s)) (by linarith) (by linarith)
    linarith
  have still : tgt r s l = r.posAt s l → q = r.posAt s l := fun h => by
    rw [h, segment_same] at hq'
    exact Set.mem_singleton_iff.1 hq'
  by_cases hxy : l = x ∨ l = y
  · -- a pivot at rest
    right
    have hcl : colAt r s l = cPivot ∨ colAt r s l = cPrefree ∨ colAt r s l = cFree := by
      rcases hxy with h | h <;> rw [h]
      exacts [hPF.1, hPF.2]
    have htg : tgt r s l = r.posAt s l := by
      cases hph : (r.state s).phase l with
      | idle => simp [tgt, hph]
      | moving z =>
        have h1 : tgt r s l = z := by unfold tgt; rw [hph]
        rw [h1]
        exact dg_fix_pending inst r d W.adm s l z
          (by rcases hcl with h | h | h <;> rw [h] <;> decide) hph
      | looked a cf =>
        exact PhaseCertLookS1Exp.ex_tgt_looked inst r d W.adm s l a cf hph
          (hcl.elim Or.inl fun h => Or.inr (Or.inl h))
    have hqp := still htg
    have hy : r.posAt s l 1 = lpY r x t₀ := by
      rcases hxy with h | h <;> rw [h]
      exacts [hP.2.2.1, hP.2.2.2.1]
    have hci : (r.posAt s l 0 - cxAt r x y s) ^ 2 + (r.posAt s l 1 - lpY r x t₀) ^ 2 =
        radAt r x y s ^ 2 := by
      rw [hy]
      unfold cxAt radAt
      rw [div_pow, sq_abs]
      rcases hxy with h | h <;> rw [h] <;> ring
    by_cases hX : 0 < e * (r.posAt s l 0 - cxAt r x y s)
    · exact Or.inr ⟨hqp, hX, hci, hy.ge, Or.inl hy⟩
    · left; rw [hqp]; exact not_lt.1 hX
  push Not at hxy
  have hcls : ∀ c : Col, c ∈ restFam → (c = cOff ∨ c = cMid) ∨ (c = cAlign1 ∨ c = cAlign1o) ∨
      c = cAlign2 ∨ c = cMv1 ∨ (c = cMv2 ∨ c = cMv3 ∨ c = cMv4) ∨ c = cVertex ∨ c = cEmove := by decide
  have hmvs : colAt r s l ∈ mvFam → e * (r.posAt s l 0 - cxAt r x y s) ≤ 0 := fun h => by
    obtain ⟨e1, he1, h1, h2, -⟩ := hDE i hi
    rw [pm_sgn_eq he he1 hie h1] at h2
    exact not_lt.1 (h2 l hl h)
  rcases hcls _ (hRe.1 l hxy.1 hxy.2) with hom | h | h | h | h | h | h
  · -- `off`/`mid`
    left
    have hp1 : r.posAt s l 1 + 2 < lpY r x t₀ := by
      rcases hD.1 l hom with h' | ⟨h', -⟩ <;> linarith
    refine low hp1 ?_
    rcases pm_tgt W s l with ht | ⟨z, hz, ht⟩ | ⟨a, cf, σ, hph, hσ, hc1, hc2, ht⟩
    · rw [ht]; exact hp1
    · rw [ht, offmid_pending inst r d W.adm s l z hom hz]; exact hp1
    · have hout := vx_off_out (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l)) hom
      by_cases hnc : (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).1 ∈
          dodgeFam
      · have hD' := dg_comp_off W s h0 hs l a cf hph hc1 hc2 σ hσ hom hnc
        rw [← ht] at hD'
        rcases hD' with ⟨-, h1⟩ | ⟨-, e1, A, V, -, hAV, -, h1⟩ | ⟨-, h1, h2⟩ | ⟨-, -, h1, -⟩ |
          ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1]; exact hp1
        · obtain ⟨-, h2, -⟩ := h1
          rcases hAV with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith
        · linarith
        · linarith
        · rw [h1] at hout; exact absurd hout (by decide)
        · rcases hom with h2 | h2 <;> rw [h2] at h1 <;> exact absurd h1 (by decide)
        · rcases hom with h2 | h2 <;> rw [h2] at h1 <;> exact absurd h1 (by decide)
      · have g1 := hHeld l a cf hph hom σ hσ
        rw [hc1, hc2] at g1
        have hcls' : ∀ c : Col,
            c ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam →
            c ∉ candFam ∪ pivFam → c ∉ dodgeFam → c = cOff ∨ c = cMid := by decide
        have g3 : flipX σ (bRule (flipX σ (r.posAt s l)) (colAt r s l)
            (flipO σ (gviewF cf l))).2 = r.posAt s l :=
          offmid_grule_tgt hσ (r.posAt s l) (colAt r s l) (gviewF cf l) (hcls' _ hout g1 hnc)
        rw [ht, g3]; exact hp1
  · -- `align1`
    left
    have hp := hD.2.1 l (h.elim Or.inl fun h => Or.inr (Or.inr h))
    refine low (by linarith [hp.1]) ?_
    rcases pm_tgt W s l with ht | ⟨z, hz, ht⟩ | ⟨a, cf, σ, hph, hσ, hc1, hc2, ht⟩
    · rw [ht]; linarith [hp.1]
    · rw [ht]; linarith [hp.2 z hz]
    · rw [ht]
      rcases dg_al1 (flipX σ (r.posAt s l)) _ h (flipO σ (gviewF cf l)) with ⟨-, hb⟩ | hb
      · rw [hb]
        show flipX σ !₂[_, flipX σ (r.posAt s l) 1] 1 + 2 < _
        rw [flip_apply1, dg_v1, flip_apply1]
        linarith [hp.1]
      · rw [hb]
        show flipX σ (flipX σ (r.posAt s l)) 1 + 2 < _
        rw [flip_apply1, flip_apply1]
        linarith [hp.1]
  · -- `align2`
    left
    have hp := hD.2.1 l (Or.inr (Or.inl h))
    refine low (by linarith [hp.1]) ?_
    rcases pm_tgt W s l with ht | ⟨z, hz, ht⟩ | ⟨a, cf, σ, hph, hσ, hc1, hc2, ht⟩
    · rw [ht]; linarith [hp.1]
    · rw [ht]; linarith [hp.2 z hz]
    · rw [ht, h, pm_al2]
      show flipX σ (flipX σ (r.posAt s l)) 1 + 2 < _
      rw [flip_apply1, flip_apply1]
      linarith [hp.1]
  · -- `move1`
    have hp := hD.2.2.2.1 l h
    have hlow : ∀ z : P, DodgeLow r x y t₀ s z → z 1 + 2 < lpY r x t₀ := by
      rintro z ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩ <;> linarith
    rcases pm_tgt W s l with ht | ⟨z, hz, ht⟩ | ⟨a, cf, σ, hph, hσ, hc1, hc2, ht⟩
    · left
      exact low (hlow _ hp.1) (by rw [ht]; exact hlow _ hp.1)
    · left
      exact low (hlow _ hp.1) (by rw [ht]; exact hlow _ (hp.2 z hz))
    · right; left
      have hX := hmvs (by rw [h]; decide)
      have hne : r.posAt s l 0 ≠ cxAt r x y s := by
        intro h'
        have h1 := hp.1.1
        rw [h', sub_self, abs_zero] at h1
        exact lt_irrefl _ h1
      obtain ⟨e', he', hpe⟩ := dg_side hne
      have h1 := pm_own W s h0 hs l a cf hph σ hσ e' he' hpe (Or.inl h)
      rw [← ht, pm_sgn_neg he he' (not_lt.2 hX) hpe] at h1
      exact side hX (by linarith)
  · -- `move2`, `move3`, `move4`
    right; left
    have hmem : colAt r s l ∈ mvFam ∧ colAt r s l ∈ ({cMv2, cMv3, cMv4} : Finset Col) := by
      rcases h with h | h | h <;> rw [h] <;> decide
    have hX := hmvs hmem.1
    obtain ⟨e', he', hpe, hmo⟩ := hMS l hmem.2
    have hee := pm_sgn_neg he he' (not_lt.2 hX) hpe
    refine side hX ?_
    rcases pm_tgt W s l with ht | ⟨z, hz, ht⟩ | ⟨a, cf, σ, hph, hσ, hc1, hc2, ht⟩
    · rw [ht]; exact hX
    · have h1 := hmo z hz
      rw [hee] at h1
      rw [ht]; linarith
    · rcases h with h | h | h
      · have h1 := pm_own W s h0 hs l a cf hph σ hσ e' he' hpe (Or.inr (Or.inl h))
        rw [← ht, hee] at h1
        linarith
      · have h1 := pm_own W s h0 hs l a cf hph σ hσ e' he' hpe (Or.inr (Or.inr h))
        rw [← ht, hee] at h1
        linarith
      · rw [ht, h, pm_mv4]
        show e * (flipX σ (flipX σ (r.posAt s l)) 0 - _) ≤ 0
        rw [Bridge.fb_flip_flip hσ]
        exact hX
  · -- `vertex`
    right
    have htg : tgt r s l = r.posAt s l := by
      rcases pm_tgt W s l with ht | ⟨z, hz, ht⟩ | ⟨a, cf, σ, hph, hσ, hc1, hc2, ht⟩
      · exact ht
      · rw [ht]; exact vx_pending inst r d W.adm s l z h hz
      · rw [h] at ht
        rcases vx_tgt (vx_held inst r d W.adm x y t₀ t W.arr W.win (fun u hu m hm => pm_pf W u hu m hm)
          s h0 hs l a cf h hph) hσ with h1 | ⟨c1, -⟩
        · exact ht.trans h1
        · exact absurd (Or.inl (by rw [c1]; decide)) hnE
    have hqp := still htg
    have hci := pc_dist_sq (r.posAt s l) !₂[cxAt r x y s, lpY r x t₀]
    rw [hRe.2.2.2 hPF.1 hPF.2 l h, dg_v0, dg_v1] at hci
    have hh := (hVH.1 l (by rw [h]; decide)).1
    by_cases hX : 0 < e * (r.posAt s l 0 - cxAt r x y s)
    · exact Or.inr ⟨hqp, hX, hci.symm, by linarith, Or.inr h⟩
    · left; rw [hqp]; exact not_lt.1 hX
  · exact absurd (hEm l h) hnE

/-! ## The top of a side -/

/-- `T` is the height of the top `vertex` robot of side `e`, or `L_p` when there is none. -/
def PmTop {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ s : ℕ) (e T : ℝ) : Prop :=
  lpY r x t₀ ≤ T ∧
  (∀ v, colAt r s v = cVertex → 0 < e * (r.posAt s v 0 - cxAt r x y s) → r.posAt s v 1 ≤ T) ∧
  (T = lpY r x t₀ ∨ ∃ v, colAt r s v = cVertex ∧ 0 < e * (r.posAt s v 0 - cxAt r x y s) ∧
    r.posAt s v 1 = T)

open PhaseCertArrDodge in
theorem pm_top_exists {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (e : ℝ) : ∃ T, PmTop r x y t₀ s e T := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hVH⟩ := W.win s h0 hs
  rcases (Finset.univ.filter (fun v : Fin k => colAt r s v = cVertex ∧
    0 < e * (r.posAt s v 0 - cxAt r x y s))).eq_empty_or_nonempty with h | h
  · refine ⟨lpY r x t₀, le_rfl, fun v h1 h2 => ?_, Or.inl rfl⟩
    exfalso
    have hm : v ∈ Finset.univ.filter (fun v : Fin k => colAt r s v = cVertex ∧
        0 < e * (r.posAt s v 0 - cxAt r x y s)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ v, h1, h2⟩
    rw [h] at hm
    simp at hm
  · obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ (fun v => r.posAt s v 1) h
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hv
    have h3 := (hVH.1 v (by rw [h1]; decide)).1
    exact ⟨r.posAt s v 1, by linarith,
      fun w g1 g2 => hmax w (Finset.mem_filter.2 ⟨Finset.mem_univ w, g1, g2⟩),
      Or.inr ⟨v, h1, h2, rfl⟩⟩

open PhaseCertArrDodge in
/-- The free margin above the top while a robot dodges on that side. -/
theorem pm_top_le {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (i : Fin k) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hi : colAt r s i ∈ mvFam) (hie : 0 < e * (r.posAt s i 0 - cxAt r x y s)) (T : ℝ)
    (hT : PmTop r x y t₀ s e T) : T ≤ lpY r x t₀ + radAt r x y s - 4 := by
  have hR := dg_rad W s h0 hs
  obtain ⟨-, -, -, hDE, -⟩ := W.win s h0 hs
  obtain ⟨e1, he1, h1, -, h2⟩ := hDE i hi
  rw [pm_sgn_eq he he1 hie h1] at h2
  rcases hT.2.2 with h | ⟨v, g1, g2, g3⟩
  · linarith
  · have := h2 v g1 g2
    linarith

open PhaseCertArrDodge in
/-- The reservations of the others, in the form of the geometry lemmas. -/
theorem pm_class {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (i : Fin k) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hi : colAt r s i ∈ mvFam) (hie : 0 < e * (r.posAt s i 0 - cxAt r x y s)) (T : ℝ)
    (hT : PmTop r x y t₀ s e T) (l : Fin k) (hl : l ≠ i) (q : P) (hq : q ∈ res r s l) :
    PmOther e (cxAt r x y s) (lpY r x t₀) (radAt r x y s) T q := by
  rcases pm_resv W s h0 hs i e he hi hie l hl q hq with h | h | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rw [h1]
    refine Or.inr (Or.inr ⟨h2, h3, h4, ?_⟩)
    rcases h5 with h | h
    · rw [h]; exact hT.1
    · exact hT.2.1 l h h2

open PhaseCertArrDodge PhaseCertLookS1Vertex in
/-- **The top `vertex` robot of its side is in sight of a robot at `h2` or at `h3`.** -/
theorem pm_see {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (i : Fin k) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hi : colAt r s i ∈ mvFam) (hie : 0 < e * (r.posAt s i 0 - cxAt r x y s)) (T : ℝ)
    (hT : PmTop r x y t₀ s e T)
    (hpos : Pm2 (cxAt r x y s) (lpY r x t₀) e (r.posAt s i) ∨
      Pm3 (cxAt r x y s) (radAt r x y s) (lpY r x t₀) e T (r.posAt s i))
    (v : Fin k) (hv : colAt r s v = cVertex) (hve : 0 < e * (r.posAt s v 0 - cxAt r x y s))
    (hvT : r.posAt s v 1 = T) : SeesFatBoundary (r.posAt s) i v := by
  have hee := sq_sigma he
  have hR := dg_rad W s h0 hs
  have hT1 := pm_top_le W s h0 hs i e he hi hie T hT
  have hPF := W.h8 s h0 (by omega) ⟨i, pm_mv_dodge _ hi⟩
  obtain ⟨-, -, -, hRe, -⟩ := W.arr s h0 hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨-, -, -, -, hVR⟩, hVH⟩ := W.win s h0 hs
  have hT3 : lpY r x t₀ + 3 ≤ T := by
    rw [← hvT]; exact (hVH.1 v (by rw [hv]; decide)).1
  have hci := pc_dist_sq (r.posAt s v) !₂[cxAt r x y s, lpY r x t₀]
  rw [hRe.2.2.2 hPF.1 hPF.2 v hv, dg_v0, dg_v1] at hci
  have hci' := hci.symm
  have hother : ∀ l, l ≠ i → l ≠ v →
      PmOther e (cxAt r x y s) (lpY r x t₀) (radAt r x y s) (T - 3) (r.posAt s l) := by
    intro l hl hlv
    rcases pm_resv W s h0 hs i e he hi hie l hl (r.posAt s l) (left_mem_segment ℝ _ _) with
      h | h | ⟨-, h2, h3, h4, h5⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨h2, h3, h4, ?_⟩)
      rcases h5 with h | h
      · rw [h]; linarith
      · have hle := hT.2.1 l h h2
        have hprod : 0 < (r.posAt s l 0 - cxAt r x y s) * (r.posAt s v 0 - cxAt r x y s) := by
          have h6 := mul_pos h2 hve
          have h7 : e * (r.posAt s l 0 - cxAt r x y s) * (e * (r.posAt s v 0 - cxAt r x y s)) =
              (r.posAt s l 0 - cxAt r x y s) * (r.posAt s v 0 - cxAt r x y s) := by
            linear_combination
              (r.posAt s l 0 - cxAt r x y s) * (r.posAt s v 0 - cxAt r x y s) * hee
          rw [h7] at h6
          exact h6
        have h8 := hVR.1 l v hlv (by rw [h]; decide) (by rw [hv]; decide) hprod
        rcases le_abs.1 h8 with h9 | h9 <;> linarith
  have hS := pm_sqrt hR (by linarith : 0 ≤ T - lpY r x t₀)
    (by linarith : T - lpY r x t₀ ≤ radAt r x y s - 4)
  have hSv := pm_arc he hve hci' (by linarith)
    (by linarith : r.posAt s v 1 ≤ lpY r x t₀ + (T - lpY r x t₀))
  have hsep : 2 ≤ dist (r.posAt s i) (r.posAt s v) := by
    have := pm_dx he (r.posAt s v) (r.posAt s i)
    rw [dist_comm]
    rcases hpos with ⟨h, -⟩ | ⟨h, -⟩
    · linarith
    · rw [max_eq_left (by linarith)] at h
      linarith
  refine pm_sees _ i v hsep fun l hl hlv z hz => ?_
  rcases hpos with h | h
  · exact pm_sight2 he hR hT3 hT1 h hve hci' hvT hz (hother l hl hlv)
  · exact pm_sight3 he hR hT3 hT1 h hve hci' hvT hz (hother l hl hlv)

open PhaseCertArrDodge in
/-- **`topY` of the view of a robot at `h2` or `h3`** is the top of its side. -/
theorem pm_view {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (i : Fin k) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hi : colAt r s i ∈ mvFam) (hie : 0 < e * (r.posAt s i 0 - cxAt r x y s)) (T : ℝ)
    (hT : PmTop r x y t₀ s e T)
    (hpos : Pm2 (cxAt r x y s) (lpY r x t₀) e (r.posAt s i) ∨
      Pm3 (cxAt r x y s) (radAt r x y s) (lpY r x t₀) e T (r.posAt s i))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hTP : TwoPiv (flipO σ (viewAt r s i))) :
    pY (flipO σ (viewAt r s i)) = lpY r x t₀ ∧ cx (flipO σ (viewAt r s i)) = σ * cxAt r x y s ∧
      rad (flipO σ (viewAt r s i)) = radAt r x y s ∧
      topY (flipO σ (viewAt r s i)) (σ * e) = T := by
  obtain ⟨hpY, hcx, hrad⟩ := dg_view W s h0 hs i hσ hTP
  refine ⟨hpY, hcx, hrad, ?_⟩
  have hss := sq_sigma hσ
  have hid : ∀ a : ℝ, σ * e * (σ * a - σ * cxAt r x y s) = e * (a - cxAt r x y s) := by
    intro a
    linear_combination (e * a - e * cxAt r x y s) * hss
  have hb := dg_topY (flipO σ (viewAt r s i)) (σ * e) T (by rw [hpY]; exact hT.1) (fun w hw => by
    obtain ⟨g1, g2, g3, -⟩ := Finset.mem_filter.1 hw
    obtain ⟨j, rfl⟩ := dg_view_cases g1
    have g3' : 0 < σ * e * (flipX σ (r.posAt s j) 0 - cx (flipO σ (viewAt r s i))) := g3
    rw [flip_apply0, hcx, hid] at g3'
    show flipX σ (r.posAt s j) 1 ≤ T
    rw [flip_apply1]
    exact hT.2.1 j g2 g3')
  apply le_antisymm hb.2
  rcases hT.2.2 with h | ⟨v, h1, h2, h3⟩
  · have := hb.1
    rw [hpY] at this
    exact h.le.trans this
  · have hsee := pm_see W s h0 hs i e he hi hie T hT hpos v h1 h2 h3
    have hvi : v ≠ i := by
      rintro rfl
      rw [h1] at hi
      exact absurd hi (by decide)
    have hmem : (flipX σ (r.posAt s v), colAt r s v) ∈ arcS (flipO σ (viewAt r s i)) (σ * e) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem
        (fun w : P × Col => (flipX σ w.1, w.2))
        ((Bridge.fb_mem_gviewF _ _ _).2 ⟨v, Or.inr ⟨hvi, hsee⟩, rfl⟩), h1, ?_, ?_⟩
      · show 0 < σ * e * (flipX σ (r.posAt s v) 0 - cx (flipO σ (viewAt r s i)))
        rw [flip_apply0, hcx, hid]
        exact h2
      · show pY (flipO σ (viewAt r s i)) ≤ flipX σ (r.posAt s v) 1
        rw [hpY, flip_apply1, h3]
        exact hT.1
    have hn : (arcS (flipO σ (viewAt r s i)) (σ * e)).Nonempty := ⟨_, hmem⟩
    unfold topY
    rw [dite_eq_left hn]
    have h4 := Finset.le_sup' (fun w : P × Col => w.1 1) hmem
    have h5 : T = flipX σ (r.posAt s v) 1 := by rw [flip_apply1, h3]
    exact le_max_of_le_right (h5.le.trans h4)

open PhaseCertArrDodge PhaseCertLookS1Vertex in
/-- **The top of a side does not change while a robot dodges there.** -/
theorem pm_top_step {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s + 1 ≤ t) (i : Fin k) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hi : colAt r s i ∈ mvFam) (hi' : colAt r (s + 1) i ∈ mvFam)
    (hie : 0 < e * (r.posAt s i 0 - cxAt r x y s)) (T : ℝ)
    (hT : PmTop r x y t₀ s e T) : PmTop r x y t₀ (s + 1) e T := by
  have hPF' := W.h8 (s + 1) (by omega) (by omega) ⟨i, pm_mv_dodge _ hi'⟩
  have hPF := W.h8 s h0 (by omega) ⟨i, pm_mv_dodge _ hi⟩
  obtain ⟨hcx, -⟩ := dg_same W s hPF'
  obtain ⟨hEm, -, -, hDE, -⟩ := W.win s h0 (by omega)
  obtain ⟨hEm', -⟩ := W.win (s + 1) (by omega) hs
  have back : ∀ v, colAt r (s + 1) v = cVertex →
      0 < e * (r.posAt (s + 1) v 0 - cxAt r x y (s + 1)) →
      colAt r s v = cVertex ∧ r.posAt (s + 1) v = r.posAt s v := by
    intro v hv hX
    have hp := dg_still inst r d W.adm s v (by rw [hv]; decide)
    refine ⟨?_, hp⟩
    rcases dg_rstep inst r d W.adm s v with ⟨-, hc, -⟩ | ⟨-, -, -, hc, -⟩ |
      ⟨-, a, cf, -, -, hc1, hc2, σ, hσ, hcn, -⟩ | ⟨z, q, -, -, -, hc, -⟩ | ⟨z, -, -, -, hc, -⟩
    · exact hc.symm.trans hv
    · exact hc.symm.trans hv
    · have h1 := pm_vertex_src (flipX σ (cf v).1) (cf v).2 (flipO σ (gviewF cf v))
        (hcn.symm.trans hv)
      rw [hc2] at h1
      rcases h1 with h1 | h1 | h1
      · exact h1
      · exact absurd (hEm v h1) (dg_pf_not hPF)
      · exfalso
        obtain ⟨e1, he1, g1, g2, -⟩ := hDE i hi
        rw [pm_sgn_eq he he1 hie g1] at g2
        refine g2 v ?_ (by rw [h1]; decide) ?_
        · rintro rfl
          rw [hv] at hi'
          exact absurd hi' (by decide)
        · rw [← hp, ← hcx]; exact hX
    · exact hc.symm.trans hv
    · exact hc.symm.trans hv
  have forw : ∀ v, colAt r s v = cVertex →
      colAt r (s + 1) v = cVertex ∧ r.posAt (s + 1) v = r.posAt s v := by
    intro v hv
    have hc' : colAt r (s + 1) v = cVertex := by
      rcases dg_rstep inst r d W.adm s v with ⟨-, hc, -⟩ | ⟨-, -, -, hc, -⟩ |
        ⟨-, a, cf, -, -, hc1, hc2, σ, hσ, hcn, -⟩ | ⟨z, q, -, -, -, hc, -⟩ | ⟨z, -, -, -, hc, -⟩
      · exact hc.trans hv
      · exact hc.trans hv
      · rw [hc2, hv] at hcn
        rcases pm_vertex_out (flipX σ (cf v).1) (flipO σ (gviewF cf v)) with h1 | h1
        · exact hcn.trans h1
        · exact absurd (hEm' v (hcn.trans h1)) (dg_pf_not hPF')
      · exact hc.trans hv
      · exact hc.trans hv
    exact ⟨hc', dg_still inst r d W.adm s v (by rw [hc']; decide)⟩
  obtain ⟨t1, t2, t3⟩ := hT
  refine ⟨t1, fun v g1 g2 => ?_, ?_⟩
  · obtain ⟨k1, k2⟩ := back v g1 g2
    rw [k2, hcx] at g2
    rw [k2]
    exact t2 v k1 g2
  · rcases t3 with h | ⟨v, g1, g2, g3⟩
    · exact Or.inl h
    · obtain ⟨k1, k2⟩ := forw v g1
      exact Or.inr ⟨v, k1, by rw [k2, hcx]; exact g2, by rw [k2]; exact g3⟩

open PhaseCertArrDodge in
theorem pm_top_many {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (i : Fin k)
    (e : ℝ) (he : e = 1 ∨ e = -1) (m : ℕ) (h0 : t₀ ≤ m) (T : ℝ) (hT : PmTop r x y t₀ m e T)
    (s : ℕ) (hms : m ≤ s) : s ≤ t →
    (∀ u, m ≤ u → u ≤ s → colAt r u i ∈ mvFam ∧ 0 < e * (r.posAt u i 0 - cxAt r x y u)) →
      PmTop r x y t₀ s e T := by
  induction s, hms using Nat.le_induction with
  | base => exact fun _ _ => hT
  | succ s hs ih =>
    intro hst h
    obtain ⟨h1, h2⟩ := h s hs (by omega)
    exact pm_top_step W s (by omega) hst i e he h1 (h (s + 1) (by omega) le_rfl).1 h2 T
      (ih (by omega) fun u hu hus => h u hu (by omega))

/-! ## Where the dodging robots stand -/

open PhaseCertArrDodge in
/-- An idle `move2` robot stands at `h2` of its side. -/
theorem pm_h2 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (i : Fin k) (hc : colAt r s i = cMv2)
    (hid : (r.state s).phase i = .idle) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hie : 0 < e * (r.posAt s i 0 - cxAt r x y s)) :
    Pm2 (cxAt r x y s) (lpY r x t₀) e (r.posAt s i) := by
  have hee := sq_sigma he
  obtain ⟨-, -, -, -, hD, -⟩ := W.arr s h0 hs
  obtain ⟨e1, he1, g1, -, g3⟩ := hD.2.2.2.2.1 i hc
  have g := g3 (fun z hz => by rw [hid] at hz; cases hz)
  rw [pm_sgn_eq he he1 hie g1] at g
  have g0 : r.posAt s i 0 = cxAt r x y s + 3 * e := by rw [g]; exact dg_v0 _ _
  have g1' : r.posAt s i 1 = lpY r x t₀ + 1 := by rw [g]; exact dg_v1 _ _
  refine ⟨?_, g1'⟩
  rw [g0]
  linear_combination 3 * hee

open PhaseCertArrDodge in
/-- The *Look* behind a snapshot held by an aligning or dodging robot. -/
theorem pm_snap {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (l : Fin k) (a : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state s).phase l = .looked a cf) (hc : colAt r s l ∈ dodgeFam) :
    ∃ m, t₀ ≤ m ∧ m < s ∧ (r.state m).phase l = .idle ∧ cf = (r.state m).seen ∧
      ∀ u, m ≤ u → u ≤ s → colAt r u l = colAt r s l ∧ r.posAt u l = r.posAt s l ∧
        cxAt r x y u = cxAt r x y s ∧ radAt r x y u = radAt r x y s := by
  obtain ⟨hRW, -, -, -, -, -, hSn, -⟩ := W.arr s h0 hs
  rcases hSn l a cf hph with ⟨m, h1, h2, hev, hid, hcf, hnc⟩ | ⟨h0', hnc⟩
  · have hsince := dg_since inst r d W.adm l m hev hid s hnc
    obtain ⟨-, hpl, hcl⟩ := hsince s h2 le_rfl
    have hsta : ∀ u, m ≤ u → u ≤ s → cxAt r x y u = cxAt r x y m ∧
        radAt r x y u = radAt r x y m := by
      intro u hu hus
      obtain ⟨g1, g2⟩ := dg_static inst r d W.adm x y m u hu fun v hv hv' => by
        obtain ⟨-, -, g3⟩ := hsince v hv (by omega)
        exact W.h8 v (by omega) (by omega) ⟨l, by rw [g3, ← hcl]; exact hc⟩
      exact dg_cx r x y g1 g2
    obtain ⟨s1, s2⟩ := hsta s h2.le le_rfl
    refine ⟨m, h1, h2, hid, hcf, fun u hu hus => ?_⟩
    obtain ⟨u1, u2⟩ := hsta u hu hus
    rcases hu.eq_or_lt with rfl | hu'
    · exact ⟨hcl.symm, hpl.symm, s1.symm, s2.symm⟩
    · obtain ⟨-, g2, g3⟩ := hsince u hu' hus
      exact ⟨g3.trans hcl.symm, g2.trans hpl.symm, u1.trans s1.symm, u2.trans s2.symm⟩
  · exfalso
    obtain ⟨-, -, g3⟩ := dg_persist inst r d W.adm l a cf t₀ h0' s h0 hnc
    rw [g3] at hc
    rcases readyW_cols hRW l with e | e | e <;> rw [e] at hc <;> exact absurd hc (by decide)

open PhaseCertArrDodge in
/-- **A `move3` robot moves to, or stands at, `h3` of the current top of its side** (window
induction). -/
theorem pm_h3 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) : s ≤ t → ∀ (i : Fin k) (e : ℝ), (e = 1 ∨ e = -1) → colAt r s i = cMv3 →
      0 < e * (r.posAt s i 0 - cxAt r x y s) → ∃ T, PmTop r x y t₀ s e T ∧
        (∀ z : P, (r.state s).phase i = .moving z →
          Pm3 (cxAt r x y s) (radAt r x y s) (lpY r x t₀) e T z) ∧
        ((∀ z : P, (r.state s).phase i ≠ .moving z) →
          Pm3 (cxAt r x y s) (radAt r x y s) (lpY r x t₀) e T (r.posAt s i)) := by
  induction s, h0 using Nat.le_induction with
  | base =>
    intro hs i e _ hc _
    exfalso
    rcases readyW_cols (W.arr t₀ le_rfl hs).1 i with h | h | h <;> rw [hc] at h <;>
      exact absurd h (by decide)
  | succ s h0 ih =>
    intro hs i e he hc hX
    obtain ⟨hcx, hrd⟩ := dg_same W s (W.h8 (s + 1) (by omega) (by omega) ⟨i, by rw [hc]; decide⟩)
    rw [hcx] at hX ⊢
    rw [hrd]
    have hstep : colAt r s i ∈ mvFam → 0 < e * (r.posAt s i 0 - cxAt r x y s) → ∀ T,
        PmTop r x y t₀ s e T → PmTop r x y t₀ (s + 1) e T := fun h1 h2 T h3 =>
      pm_top_step W s h0 hs i e he h1 (by rw [hc]; decide) h2 T h3
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨-, -, hMS, -, -⟩, -⟩ := W.win s h0 (by omega)
    rcases dg_rstep inst r d W.adm s i with ⟨hp, hcc, hph⟩ | ⟨-, hid, hp, hcc, hph⟩ |
      ⟨-, a, cf, hph, hp, hc1, hc2, σ, hσ, hcn, hpn⟩ | ⟨z, q, -, hph, hon, hcc, hph'⟩ |
      ⟨z, -, hph, hp, hcc, hph'⟩
    · have hcs := hcc.symm.trans hc
      rw [hp] at hX ⊢
      rw [hph]
      obtain ⟨T, h1, h2, h3⟩ := ih (by omega) i e he hcs hX
      exact ⟨T, hstep (by rw [hcs]; decide) hX T h1, h2, h3⟩
    · have hcs := hcc.symm.trans hc
      rw [hp] at hX ⊢
      rw [hph]
      obtain ⟨T, h1, -, h3⟩ := ih (by omega) i e he hcs hX
      exact ⟨T, hstep (by rw [hcs]; decide) hX T h1, fun z hz => by (cases hz),
        fun _ => h3 fun z hz => by rw [hid] at hz; cases hz⟩
    · rw [hp] at hX ⊢
      rw [hpn]
      have hcol := hcn.symm.trans hc
      rw [hc1, hc2] at hcol ⊢
      have hcol' : (bRule (flipX σ (r.posAt s i)) (colAt r s i)
        (flipO σ (gviewF cf i))).1 = cMv3 := hcol
      rcases pm_mv3_src _ _ _ hcol' with h2 | h2
      · -- from `move2`: the top seen from `h2` at the *Look* `m`
        obtain ⟨m, m0, ms, hid, hcf, hcon⟩ := pm_snap W s h0 (by omega) i a cf hph
          (by rw [h2]; decide)
        obtain ⟨n1, n2, n3, n4⟩ := hcon m le_rfl ms.le
        have hcm : colAt r m i = cMv2 := n1.trans h2
        have hXm : 0 < e * (r.posAt m i 0 - cxAt r x y m) := by rw [n2, n3]; exact hX
        have hst := pm_h2 W m m0 (by omega) i hcm hid e he hXm
        obtain ⟨T, hT⟩ := pm_top_exists W m m0 (by omega) e
        have hO : gviewF cf i = viewAt r m i := by rw [hcf]; rfl
        have hr := pm_rule2 (p := r.posAt s i) (O := flipO σ (viewAt r m i))
          (c := cxAt r x y s) (R := radAt r x y s) (Y := lpY r x t₀) (T := T) hσ he hX
          (fun h => by
            rw [← n3, ← n4]
            exact pm_view W m m0 (by omega) i e he (by rw [hcm]; decide) hXm T hT (Or.inl hst)
              σ hσ h)
        rw [h2, hO] at hcol' ⊢
        rcases hr with ⟨g, -⟩ | g
        · rw [hcol'] at g
          exact absurd g (by decide)
        · refine ⟨T, hstep (by rw [h2]; decide) hX T (pm_top_many W i e he m m0 T hT s ms.le
            (by omega) fun u hu hus => ?_), fun z hz => ?_, fun hn => absurd rfl (hn _)⟩
          · obtain ⟨u1, u2, u3, -⟩ := hcon u hu hus
            rw [u1, u2, u3, h2]
            exact ⟨by decide, hX⟩
          · cases hz
            exact g
      · -- a `move3` robot that does not see two pivots stays
        obtain ⟨T, t1, -, t3⟩ := ih (by omega) i e he h2 hX
        have hpos := t3 fun z hz => by rw [hph] at hz; cases hz
        rw [h2] at hcol' ⊢
        rcases dg_mv3 (flipX σ (r.posAt s i)) (flipO σ (gviewF cf i)) with ⟨-, hb⟩ | hb
        · rw [hb] at hcol'
          dsimp only at hcol'
          exact absurd hcol' (by decide)
        · refine ⟨T, hstep (by rw [h2]; decide) hX T t1, fun z hz => ?_,
            fun hn => absurd rfl (hn _)⟩
          cases hz
          have hg : (gRule σ (r.posAt s i) cMv3 (gviewF cf i)).2 = r.posAt s i := by
            rw [gRule_eq, hb]
            exact Bridge.fb_flip_flip hσ _
          rw [hg]
          exact hpos
    · have hcs := hcc.symm.trans hc
      obtain ⟨e1, he1, g1, g2⟩ := hMS i (by rw [hcs]; decide)
      have g3 := g2 z hph
      have g4 := dg_seg_lt (-e1) 0 (-(e1 * cxAt r x y s)) (by linarith) (by linarith) hon
      have g5 := pm_sgn_eq he he1 hX (by linarith)
      rw [g5] at g1
      obtain ⟨T, t1, t2, -⟩ := ih (by omega) i e he hcs g1
      rw [hph']
      refine ⟨T, hstep (by rw [hcs]; decide) g1 T t1, fun z' hz' => ?_,
        fun hn => absurd rfl (hn _)⟩
      cases hz'
      exact t2 _ hph
    · have hcs := hcc.symm.trans hc
      obtain ⟨e1, he1, g1, g2⟩ := hMS i (by rw [hcs]; decide)
      rw [hp] at hX ⊢
      have g5 := pm_sgn_eq he he1 hX (g2 z hph)
      rw [g5] at g1
      obtain ⟨T, t1, t2, -⟩ := ih (by omega) i e he hcs g1
      rw [hph']
      exact ⟨T, hstep (by rw [hcs]; decide) g1 T t1, fun z' hz' => by (cases hz'),
        fun _ => t2 z hph⟩

/-! ## The *Look* -/

open PhaseCertArrDodge PhaseCertLookS1Vertex in
/-- **A post-ready *Look* of a dodging robot `j`** keeps its reservation separated from that of
`l`, from the arranged window of the pivots `x`, `y`. -/
theorem pm_sep {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (ht0 : t₀ ≤ t)
    (hinv : Inv r t) (j : Fin k) (hev : r.ev t = .look j)
    (hidle : (r.state t).phase j = .idle)
    (hcol : colAt r t j = cMv1 ∨ colAt r t j = cMv2 ∨ colAt r t j = cMv3) (l : Fin k)
    (hl : l ≠ j) : SepAt r (t + 1) j l := by
  have hlj : ¬ (r.ev t = .look l ∧ (r.state t).phase l = .idle) := by
    intro h
    have h1 := h.1
    rw [hev] at h1
    cases h1
    exact hl rfl
  have hresl := (si_res_step r t l hlj).1
  have hpl : r.posAt (t + 1) l = r.posAt t l := (vx_look r t j hev l).1
  obtain ⟨hph, hp, hc⟩ := dg_since inst r d W.adm j t hev hidle (t + 1)
    (fun v h1 h2 => absurd h1 (by omega)) (t + 1) (by omega) le_rfl
  obtain ⟨c1, c2, σ, hσ, htg⟩ := tgt_looked inst r d W.adm (t + 1) j _ _ hph
  rw [c1, c2, hp, hc] at htg
  have htg' : tgt r (t + 1) j = flipX σ (bRule (flipX σ (r.posAt t j)) (colAt r t j)
    (flipO σ (viewAt r t j))).2 := htg
  have hss := sq_sigma hσ
  -- the robot stays
  have stay : tgt r (t + 1) j = r.posAt t j → SepAt r (t + 1) j l := by
    intro hst p hp1 q hq
    have hp' : p = r.posAt t j := by
      have hp2 : p ∈ segment ℝ (r.posAt (t + 1) j) (tgt r (t + 1) j) := hp1
      rw [hp, hst, segment_same] at hp2
      exact Set.mem_singleton_iff.1 hp2
    rw [hp, hpl]
    exact hinv j l hl.symm p (by rw [hp']; exact left_mem_segment ℝ _ _) q (hresl hq)
  have hR := dg_rad W t ht0 le_rfl
  obtain ⟨-, -, -, -, hD, -⟩ := W.arr t ht0 le_rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨-, -, hMS, hDP, -⟩, -⟩ := W.win t ht0 le_rfl
  rcases hcol with h | h | h
  · -- `move1`: the clause `DodgePath`
    rw [h] at htg'
    have hne : r.posAt t j 0 ≠ cxAt r x y t := by
      intro h'
      have h1 := (hD.2.2.2.1 j h).1.1
      rw [h', sub_self, abs_zero] at h1
      exact lt_irrefl _ h1
    obtain ⟨e, he, hX⟩ := dg_side hne
    rcases dg_mv1 (flipX σ (r.posAt t j)) (flipO σ (viewAt r t j)) with ⟨hT, hb⟩ | hb
    · obtain ⟨hpY, hcx, -⟩ := dg_view W t ht0 le_rfl j hσ hT
      have hsg : sgn (flipX σ (r.posAt t j) 0 - cx (flipO σ (viewAt r t j))) = σ * e := by
        rw [flip_apply0, hcx]; exact dg_sgn hσ he hX
      have htm : tgt r (t + 1) j = !₂[cxAt r x y t + 3 * e, lpY r x t₀ + 1] := by
        rw [htg', hb, hsg]
        apply dg_ext
        · show flipX σ !₂[_, _] 0 = _
          rw [flip_apply0, dg_v0, dg_v0, hcx]
          linear_combination (cxAt r x y t + 3 * e) * hss
        · show flipX σ !₂[_, _] 1 = _
          rw [flip_apply1, dg_v1, dg_v1, hpY]
      intro p hp1 q hq
      have hp2 : p ∈ segment ℝ (r.posAt (t + 1) j) (tgt r (t + 1) j) := hp1
      rw [hp, htm] at hp2
      rw [hp, hpl]
      exact hDP j h hidle e he hX l hl p hp2 q (hresl hq)
    · exact stay (by rw [htg', hb]; exact Bridge.fb_flip_flip hσ _)
  · -- `move2`: from `h2` to `h3`
    rw [h] at htg'
    have hmv : colAt r t j ∈ mvFam := by rw [h]; decide
    obtain ⟨e, he, hX, -⟩ := hMS j (by rw [h]; decide)
    have hst := pm_h2 W t ht0 le_rfl j h hidle e he hX
    obtain ⟨T, hT⟩ := pm_top_exists W t ht0 le_rfl e
    have hT1 := pm_top_le W t ht0 le_rfl j e he hmv hX T hT
    rcases pm_rule2 (R := radAt r x y t) (Y := lpY r x t₀) (T := T) hσ he hX
      (pm_view W t ht0 le_rfl j e he hmv hX T hT (Or.inl hst) σ hσ) with ⟨-, g⟩ | g
    · exact stay (htg'.trans g)
    · rw [← htg'] at g
      intro p hp1 q hq
      have hp2 : p ∈ segment ℝ (r.posAt (t + 1) j) (tgt r (t + 1) j) := hp1
      rw [hp] at hp2
      have hd := pm_clear2 he hR hT.1 hT1 hst g hp2
        (pm_class W t ht0 le_rfl j e he hmv hX T hT l hl q (hresl hq))
      exact ⟨hd.le, Or.inr hd⟩
  · -- `move3`: from `h3` to `u_k`
    rw [h] at htg'
    have hmv : colAt r t j ∈ mvFam := by rw [h]; decide
    obtain ⟨e, he, hX, -⟩ := hMS j (by rw [h]; decide)
    obtain ⟨T, hT, -, hst'⟩ := pm_h3 W t ht0 le_rfl j e he h hX
    have hst := hst' fun z hz => by rw [hidle] at hz; cases hz
    have hT1 := pm_top_le W t ht0 le_rfl j e he hmv hX T hT
    rcases pm_rule3 (R := radAt r x y t) (Y := lpY r x t₀) (T := T) hσ he hX
      (pm_view W t ht0 le_rfl j e he hmv hX T hT (Or.inr hst) σ hσ) with g | g
    · exact stay (htg'.trans g)
    · rw [← htg'] at g
      intro p hp1 q hq
      have hp2 : p ∈ segment ℝ (r.posAt (t + 1) j) (tgt r (t + 1) j) := hp1
      rw [hp] at hp2
      have hd := pm_clear3 he hR hT.1 hT1 hst g hp2
        (pm_class W t ht0 le_rfl j e he hmv hX T hT l hl q (hresl hq))
      exact ⟨hd.le, Or.inr hd⟩

open PhaseCertArrDodge PhaseCertLookS1Vertex in
/-- The window data at an idle *Look*: no colour changes. -/
theorem pm_window {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} (hadm : RunAdmitted bhagatProg inst r d) {a b x y : Fin k} {t₀ t : ℕ}
    (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht0 : t₀ ≤ t) (hent : Entrants r {a, b} t)
    (hwin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s)
    (harr : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s) (j : Fin k) (hev : r.ev t = .look j) :
    DgW inst r d x y t₀ t := by
  have hL := fun l => (vx_look r t j hev l).2
  have h8 : ∀ s, t₀ ≤ s → s ≤ t → (∃ l, colAt r s l ∈ dodgeFam) → DgPF r x y s := by
    intro s h0 hs hex
    obtain ⟨-, -, -, -, hD, -⟩ := harr s h0 hs
    exact hD.2.2.2.2.2.2.2 hex
  refine ⟨hadm, harr, hwin, ?_, ?_⟩
  · rw [hxy]
    intro s hs l hl
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      rw [hL l]
      exact hent t le_rfl l hl
    · exact hent s h l hl
  · intro s h0 hs hex
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      obtain ⟨l, hl⟩ := hex
      rw [hL l] at hl
      have := h8 t ht0 le_rfl ⟨l, hl⟩
      rw [DgPF, hL x, hL y]
      exact this
    · exact h8 s h0 h hex

/-- post-ready Look of an dodging robot (`move1`–`move3`: moves to `h2`, `h3`, `u_k`), case-free. -/
theorem post_look_mv
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t : ℕ) (j : Fin k)
    (hinv : ∀ s ≤ t, Inv r s) (hent : Entrants r {a, b} t) (hpost : PostQ r a b t)
    (hev : r.ev t = .look j) (hidle : (r.state t).phase j = .idle)
    (hcol : (colAt r t j = cMv1 ∨ colAt r t j = cMv2 ∨ colAt r t j = cMv3)) :
    ∀ l, l ≠ j → SepAt r (t + 1) j l := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  intro l hl
  obtain ⟨x, y, t₀, hxy, ht0, ⟨-, hwin⟩, harr⟩ := hpost
  exact pm_sep (pm_window hadm hxy ht0 hent hwin harr j hev) ht0 (hinv t le_rfl) j hev hidle hcol
    l hl

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertPostLookMv
