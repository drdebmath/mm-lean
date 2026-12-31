module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Final
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrExp

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertArrStepWinSight (piece of #3797)

[Bhagat2024Fat] §3.5, Lemma 3.1 (robots on a semicircle with spacing 3 see each other; `semicircle_sees`, #3399). **To prove** `win_sight`: `ExpSight` at t+1 in its decision form (16 Dec sixth ruling; the old form "sees every vertex/emove robot" is false, witnesses ownscratch/lane2/witness_3997.lean and ownscratch/lane1/witness_3721_expsight.lean): at an idle Look of an expansion pivot p, (A) if the other pivot shows pivot/free/expansion and every arc robot p sees is a vertex on S* (2*radAt from (cxAt, y_p)), then every arc robot is; (B) if every arc robot is a vertex on a circle of radius 2R about (c, y_p), with p at R from c and the other pivot between R and 2R on the other side, then p sees every arc robot (fat visibility `SeesFatBoundary`; chords from p to S* are steep, VertexRows/Spacing, pivots and off robots do not block upward chords) and `Spacing` at t+1 (two arc robots at distance >= 3; FreeS at the placing Look, the doubling keeps spacing). Use VertexRows/VertexHigh/VertexLow, ExpPart (arcs at R0 or 2R0), Spacing at t. Do not assume visibility from separation.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.5 | `win_sight` | PROVED (from the stub hypotheses of `WinStepObl`) |
| [Bhagat2024Fat] §3.5 (decision form of `ExpSight`, (A) and (B)) | `ws_expSight` | PROVED (from the stub hypotheses) |
| plane geometry: a pivot at radius `R0` sees an arc robot at radius `ρ ∈ [R0, 2R0]` when every other arc robot is at least as far from the centre, the other pivot is on `L_p` beyond `R0` and the rest is below `L_p` | `ws_sees` (with `ws_end`, `ws_q`) | PROVED |
| `VertexHigh` positions at `t + 1` during an expansion | `ws_high` | PROVED |
| `Spacing` at `t + 1` (Lemma 3.1 spacing; the outward `emove` move is `PhaseCertArrExp.X3`, rebuilt by `ws_aux`) | `ws_spacing` (with `ws_far0`, `ws_far`, `ws_rad`, `ws_aux`) | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepWinSight

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! ## Plane geometry -/

theorem ws_end {ρ i I V n : ℝ} (_hρ : 7 ≤ ρ) (hi : i * ρ = 1) (hi0 : 0 < i) (hi7 : i ≤ 1 / 7)
    (hV : ρ ^ 2 ≤ V) (hI : 2 * I ≤ ρ ^ 2 + V - 4) (hn : n ≤ 1) (hn0 : 0 ≤ n)
    (hsq : n ^ 2 = (ρ - 1) ^ 2 - 2 * ((1 - i) * I) + V) : False := by
  have h1 : n ^ 2 ≤ 1 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hI (by linarith : (0:ℝ) ≤ 1 - i)
  have h3 := mul_le_mul_of_nonneg_left hV hi0.le
  have h4 : i * ρ ^ 2 = ρ := by rw [sq, ← mul_assoc, hi, one_mul]
  nlinarith

theorem ws_q {θ R0 ρ A E h Z : ℝ} (hR0 : 7 ≤ R0) (hρ2 : ρ ≤ 2 * R0) (hθ0 : 0 ≤ θ)
    (hA : 6 / 7 ≤ A) (hAρ : A * ρ = ρ - 1) (hZ : Z = (1 - θ) * (R0 - 1) + θ * (A * E))
    (hZ1 : Z ≤ -R0 + 1) (hE : -ρ ≤ E) (hh : 3 ≤ h) (hθh : θ * (A * h) ≤ 1) : False := by
  have h1 := mul_le_mul_of_nonneg_left hE (by linarith : (0:ℝ) ≤ A)
  have h2 : -(ρ - 1) ≤ A * E := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hθ0
  have h4 : 18 / 7 ≤ A * h := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 hθ0
  have h6 : θ ≤ 7 / 18 := by nlinarith
  have h7 : θ * (ρ - 1) ≤ θ * (2 * R0 - 1) := mul_le_mul_of_nonneg_left (by linarith) hθ0
  have h8 := mul_le_mul_of_nonneg_right h6 (by linarith : (0:ℝ) ≤ 3 * R0 - 2)
  nlinarith

theorem ws_sees {k : ℕ} (c : Fin k → P) (p m : Fin k) (O : P) (R0 ρ e : ℝ) (hR0 : 7 ≤ R0)
    (he : e = 1 ∨ e = -1) (hp0 : c p 0 - O 0 = e * R0) (hp1 : c p 1 = O 1)
    (hm : dist (c m) O = ρ) (hρ1 : R0 ≤ ρ) (hρ2 : ρ ≤ 2 * R0) (hmy : O 1 + 3 ≤ c m 1)
    (hoth : ∀ b, b ≠ p → b ≠ m →
      (ρ ≤ dist (c b) O ∧ 2 ≤ dist (c b) (c m) ∧ 2 ≤ dist (c b) (c p)) ∨
      (c b 1 = O 1 ∧ R0 ≤ -e * (c b 0 - O 0)) ∨ c b 1 + 2 < O 1) :
    SeesFatBoundary c p m := by
  have hR0p : 0 < R0 := by linarith
  have hρp : 0 < ρ := by linarith
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hpd : dist (c p) O = R0 := by
    have h := pc_dist_sq (c p) O
    rw [hp0, hp1, sub_self] at h
    have h0 := dist_nonneg (x := c p) (y := O)
    have h2 : dist (c p) O ^ 2 = R0 ^ 2 := by rw [h]; nlinarith [hee]
    nlinarith [sq_nonneg (dist (c p) O - R0), sq_nonneg (dist (c p) O + R0)]
  have hi1 : 0 < ρ⁻¹ := inv_pos.2 hρp
  have hi2 : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρp.ne'
  have hi3 : ρ⁻¹ ≤ 1 / 7 := by nlinarith
  have hj2 : R0⁻¹ * R0 = 1 := inv_mul_cancel₀ hR0p.ne'
  have hj1 : 0 < R0⁻¹ := inv_pos.2 hR0p
  have hj3 : R0⁻¹ ≤ 1 / 7 := by nlinarith
  have hsP : c p + R0⁻¹ • (O - c p) ∈ Metric.sphere (c p) 1 := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hj1.le, ← dist_eq_norm, dist_comm O (c p), hpd, hj2]
  have hsM : c m + ρ⁻¹ • (O - c m) ∈ Metric.sphere (c m) 1 := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hi1.le, ← dist_eq_norm, dist_comm O (c m), hm, hi2]
  refine ⟨_, hsP, _, hsM, ?_⟩
  intro b hbp hbm
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz, hzb⟩
  rw [segment_eq_image] at hz
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
  rw [Metric.mem_closedBall] at hzb
  beta_reduce at hzb
  set z : P := (1 - θ) • (c p + R0⁻¹ • (O - c p)) + θ • (c m + ρ⁻¹ • (O - c m)) with hzdef
  have hz0 : z 0 - O 0 = (1 - θ) * ((1 - R0⁻¹) * (c p 0 - O 0)) +
      θ * ((1 - ρ⁻¹) * (c m 0 - O 0)) := by
    rw [hzdef]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hz1 : z 1 - O 1 = θ * ((1 - ρ⁻¹) * (c m 1 - O 1)) := by
    rw [hzdef]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hp1]
    ring
  have hA0 : 6 / 7 ≤ 1 - ρ⁻¹ := by linarith
  have hzv := pc_vertical hzb
  have hzx := pc_abs_x z (c b)
  rcases hoth b hbp hbm with ⟨hB, hbm2, hbp2⟩ | ⟨hb1, hb0⟩ | hlow
  · -- an arc robot at least as far from `O`
    set a : P := c p - O
    set w : P := c m - O
    set v : P := c b - O
    have ha : ‖a‖ = R0 := by rw [← dist_eq_norm]; exact hpd
    have hw : ‖w‖ = ρ := by rw [← dist_eq_norm]; exact hm
    have hv : ρ ≤ ‖v‖ := by rw [← dist_eq_norm]; exact hB
    have hwv : 2 ≤ ‖w - v‖ := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, dist_comm]; exact hbm2
    have hav : 2 ≤ ‖a - v‖ := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, dist_comm]; exact hbp2
    have hid : z - c b = ((1 - θ) • ((1 - R0⁻¹) • a) + θ • ((1 - ρ⁻¹) • w)) - v := by
      rw [hzdef]; module
    rw [dist_eq_norm, hid] at hzb
    have hU : ‖(1 - θ) • ((1 - R0⁻¹) • a) + θ • ((1 - ρ⁻¹) • w)‖ ≤
        (1 - θ) * (R0 - 1) + θ * (ρ - 1) := by
      calc _ ≤ ‖(1 - θ) • ((1 - R0⁻¹) • a)‖ + ‖θ • ((1 - ρ⁻¹) • w)‖ := norm_add_le _ _
        _ = (1 - θ) * ((1 - R0⁻¹) * R0) + θ * ((1 - ρ⁻¹) * ρ) := by
          rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0,
            Real.norm_of_nonneg (by linarith), ha, hw]
        _ = (1 - θ) * (R0 - 1) + θ * (ρ - 1) := by
          rw [show (1 - R0⁻¹) * R0 = R0 - 1 by rw [sub_mul, one_mul, hj2],
            show (1 - ρ⁻¹) * ρ = ρ - 1 by rw [sub_mul, one_mul, hi2]]
    have hlow : ‖v‖ - ‖(1 - θ) • ((1 - R0⁻¹) • a) + θ • ((1 - ρ⁻¹) • w)‖ ≤
        ‖(1 - θ) • ((1 - R0⁻¹) • a) + θ • ((1 - ρ⁻¹) • w) - v‖ := by
      have := norm_sub_norm_le v ((1 - θ) • ((1 - R0⁻¹) • a) + θ • ((1 - ρ⁻¹) • w))
      rwa [norm_sub_rev v] at this
    rcases eq_or_lt_of_le hθ1 with rfl | hθ
    · -- the end point on the target
      have hX : (1 - (1:ℝ)) • ((1 - R0⁻¹) • a) + (1:ℝ) • ((1 - ρ⁻¹) • w) = (1 - ρ⁻¹) • w := by
        simp
      rw [hX] at hzb
      have hsq := norm_sub_sq_real ((1 - ρ⁻¹) • w) v
      rw [norm_smul, real_inner_smul_left, Real.norm_of_nonneg (by linarith), hw] at hsq
      have hsq2 := norm_sub_sq_real w v
      rw [hw] at hsq2
      have h4 : (2:ℝ) ^ 2 ≤ ‖w - v‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hwv 2
      have hI : 2 * inner ℝ w v ≤ ρ ^ 2 + ‖v‖ ^ 2 - 4 := by linarith
      have hAρ : (1 - ρ⁻¹) * ρ = ρ - 1 := by rw [sub_mul, one_mul, hi2]
      rw [hAρ] at hsq
      exact ws_end (by linarith) hi2 hi1 hi3
        (pow_le_pow_left₀ hρp.le hv 2) hI hzb (norm_nonneg _) hsq
    · by_cases hBs : ρ < ‖v‖
      · have : (1 - θ) * (R0 - 1) + θ * (ρ - 1) ≤ ρ - 1 := by
          have := mul_le_mul_of_nonneg_left (by linarith : R0 - 1 ≤ ρ - 1) (by linarith : (0:ℝ) ≤ 1 - θ)
          linarith
        linarith
      · have hBe : ‖v‖ = ρ := le_antisymm (not_lt.1 hBs) hv
        rcases eq_or_lt_of_le hρ1 with hρe | hρl
        · -- all three on the circle of radius `R0`
          subst hρe
          have hcl := MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Final.inner_chord_clear a w v R0 θ (by linarith) ha hw hBe hθ0 hθ1 hav hwv
          have hX : (1 - θ) • ((1 - R0⁻¹) • a) + θ • ((1 - R0⁻¹) • w) =
              (1 - R0⁻¹) • ((1 - θ) • a + θ • w) := by module
          rw [hX] at hzb
          linarith
        · have : (1 - θ) * (R0 - 1) + θ * (ρ - 1) < ρ - 1 := by
            have := mul_lt_mul_of_pos_left (by linarith : R0 - 1 < ρ - 1) (by linarith : (0:ℝ) < 1 - θ)
            linarith
          linarith
  · -- the other pivot, on `L_p` beyond `R0`
    have hmx : |c m 0 - O 0| ≤ ρ := hm ▸ pc_abs_x (c m) O
    have hE : -ρ ≤ e * (c m 0 - O 0) := by
      rcases he with rfl | rfl <;> [linarith [(abs_le.1 hmx).1]; linarith [(abs_le.1 hmx).2]]
    have hzx' : e * (z 0 - O 0) ≤ -R0 + 1 := by
      have := abs_le.1 hzx
      rcases he with rfl | rfl <;> [linarith; linarith]
    have hz0' : e * (z 0 - O 0) = (1 - θ) * (R0 - 1) + θ * ((1 - ρ⁻¹) * (e * (c m 0 - O 0))) := by
      rw [hz0, hp0]
      have : (1 - R0⁻¹) * (e * R0) = e * (R0 - 1) := by
        rw [mul_left_comm, sub_mul, one_mul, hj2]
      rw [this]
      linear_combination (1 - θ) * (R0 - 1) * hee
    have hzy : θ * ((1 - ρ⁻¹) * (c m 1 - O 1)) ≤ 1 := by linarith [hzv.2]
    exact ws_q hR0 hρ2 hθ0 hA0 (by rw [sub_mul, one_mul, hi2]) hz0' hzx' hE (by linarith) hzy
  · -- a robot below `L_p`
    have : 0 ≤ θ * ((1 - ρ⁻¹) * (c m 1 - O 1)) :=
      mul_nonneg hθ0 (mul_nonneg (by linarith) (by linarith))
    linarith [hzv.1]


/-- An arc colour is not a pivot colour. -/
theorem ws_arc_piv : ∀ c : Col, c ∈ ({cVertex, cEmove} : Finset Col) → c ∉ pivFam := by decide

/-- The colours of a non-pivot robot that is not aligning or dodging. -/
theorem ws_cls : ∀ c : Col, c ∈ restFam → c ∉ dodgeFam →
    c = cOff ∨ c = cMid ∨ c ∈ ({cVertex, cEmove} : Finset Col) := by decide

/-- A point of a segment is not below both ends. -/
theorem ws_seg_y {u z w : P} {L : ℝ} (hu : L ≤ u 1) (hz : L ≤ z 1) (hw : w ∈ segment ℝ u z) :
    L ≤ w 1 := by
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := pc_segment_parameter u z w hw
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hz h0, mul_le_mul_of_nonneg_left hu h0]

/-- **`VertexHigh` at `t + 1` for positions** during an expansion: an arc robot at `t + 1` is at
least `3` above `L_p`.  It was an arc robot at `t` (an `off`/`mid` robot below `L_p` cannot turn
`vertex`/`emove` at its place, and no robot dodges during an expansion), and an arc robot moves
only towards a target at least `3` above `L_p`. -/
theorem ws_high {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    {x y : Fin k} {t₀ t : ℕ} (hW : Win r x y t₀ t) (hRt : RestPart r x y t₀ t)
    (hRN : RestPart r x y t₀ (t + 1)) (hPN : PivPart r x y t₀ (t + 1))
    (hexp : colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam) (l : Fin k)
    (hl : colAt r (t + 1) l ∈ ({cVertex, cEmove} : Finset Col)) :
    lpY r x t₀ + 3 ≤ r.posAt (t + 1) l 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hND, -, hVH⟩ := hW
  have hlx : l ≠ x := fun h => ws_arc_piv _ hl (h ▸ hPN.1)
  have hly : l ≠ y := fun h => ws_arc_piv _ hl (h ▸ hPN.2.1)
  rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
      ⟨hc1, -⟩ | ⟨-, -, hc1, -⟩ | ⟨he, a, cf, -, hc1, -⟩ | ⟨z, q, he, hph0, hon, hc1, -⟩ |
        ⟨z, he, hph0, hc1, -⟩
  · have hp : r.posAt (t + 1) l = r.posAt t l := by
      show ((r.state (t + 1)).conf l).1.1 = ((r.state t).conf l).1.1
      rw [hc1]
    have hc : colAt r (t + 1) l = colAt r t l := by
      show ((r.state (t + 1)).conf l).1.2 = ((r.state t).conf l).1.2
      rw [hc1]
    rw [hp]; exact (hVH.1 l (hc ▸ hl)).1
  · have hp : r.posAt (t + 1) l = r.posAt t l := by
      show ((r.state (t + 1)).conf l).1.1 = ((r.state t).conf l).1.1
      rw [hc1]
    have hc : colAt r (t + 1) l = colAt r t l := by
      show ((r.state (t + 1)).conf l).1.2 = ((r.state t).conf l).1.2
      rw [hc1]
    rw [hp]; exact (hVH.1 l (hc ▸ hl)).1
  · have hp : r.posAt (t + 1) l = r.posAt t l := hc1
    by_cases hct : colAt r t l ∈ ({cVertex, cEmove} : Finset Col)
    · rw [hp]; exact (hVH.1 l hct).1
    · exfalso
      have hkx : colAt r (t + 1) x = colAt r t x :=
        col_keep r t x (by rw [he]; simp [hlx])
      have hky : colAt r (t + 1) y = colAt r t y :=
        col_keep r t y (by rw [he]; simp [hly])
      have hexp' : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam := by
        rw [← hkx, ← hky]; exact hexp
      rcases ws_cls _ (hRt.1 l hlx hly) (hND hexp' l).1 with h | h | h
      · have h1 := hRt.2.1 l (Or.inl h)
        have h2 := hRN.2.2.1 l hl
        rw [hp] at h2; linarith
      · have h1 := hRt.2.1 l (Or.inr (Or.inl h))
        have h2 := hRN.2.2.1 l hl
        rw [hp] at h2; linarith
      · exact hct h
  · have hc : colAt r (t + 1) l = colAt r t l := col_keep r t l (by rw [he]; simp)
    obtain ⟨g1, g2⟩ := hVH.1 l (hc ▸ hl)
    have hq : q ∈ segment ℝ (r.posAt t l) z := hon
    have hp : r.posAt (t + 1) l = q := hc1
    rw [hp]; exact ws_seg_y g1 (g2 z hph0) hq
  · have hc : colAt r (t + 1) l = colAt r t l := col_keep r t l (by rw [he]; simp)
    obtain ⟨-, g2⟩ := hVH.1 l (hc ▸ hl)
    have hp : r.posAt (t + 1) l = z := hc1
    rw [hp]; exact g2 z hph0

theorem ws_O (a b : ℝ) : (!₂[a, b] : P) 0 = a ∧ (!₂[a, b] : P) 1 = b := by simp

/-- **`ExpSight` at `t + 1`** (decision form): (A) by the arc robot nearest to the centre among those
not on `S*`, which the pivot sees (`ws_sees`); (B) by `ws_sees` with `ρ = 2 R`. -/
theorem ws_expSight {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (x y : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1)) :
    ExpSight r x y (t + 1) := by
  intro p q hpq _hlook _hidle hcol
  obtain ⟨-, hPiv, hRest, hDodge, hExp, -, -⟩ := hA
  have hRt := (hH t ht le_rfl).2.2.2.1
  have hW := hWin t ht le_rfl
  have hpxy : p = x ∨ p = y := by rcases hpq with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hexpN : colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam := by
    rcases hpxy with h | h <;> [left; right] <;> rw [← h, hcol] <;> decide
  have hsep := sep_of_inv r (t + 1) (hinv (t + 1) le_rfl)
  have hhigh := ws_high r hW hRt hRest hPiv hexpN
  have hpy : r.posAt (t + 1) p 1 = lpY r x t₀ := by
    rcases hpxy with h | h <;> rw [h]; exacts [hPiv.2.2.1, hPiv.2.2.2.1]
  have hqy : r.posAt (t + 1) q 1 = lpY r x t₀ := by
    rcases hpq with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; exacts [hPiv.2.2.2.1, hPiv.2.2.1]
  have hxy : x ≠ y := by
    intro h; have := hPiv.2.2.2.2.2.1; rw [h, sub_self, abs_zero] at this; norm_num at this
  have hqp : q ≠ p := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]; exacts [hxy.symm, hxy]
  -- the other robots: off/mid robots low, arc robots high
  have hcl : ∀ b, b ≠ p → b ≠ q → (r.posAt (t + 1) b 1 + 2 < lpY r x t₀) ∨
      colAt r (t + 1) b ∈ ({cVertex, cEmove} : Finset Col) := by
    intro b hbp hbq
    have hbx : b ≠ x := by rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> assumption
    have hby : b ≠ y := by rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [← h2]; rw [← h1]] <;> assumption
    rcases ws_cls _ (hRest.1 b hbx hby) (hX hexpN b).1 with h | h | h
    · left
      rcases hDodge.1 b (Or.inl h) with h' | ⟨h', -⟩ <;> linarith
    · left
      rcases hDodge.1 b (Or.inr h) with h' | ⟨h', -⟩ <;> linarith
    · exact Or.inr h
  refine ⟨fun hqcol hgood => ?_, ?_⟩
  · -- (A)
    obtain ⟨cx0, R0, e, hR0, he, hcl0, hvx, -, hem, -⟩ := hExp hexpN
    obtain ⟨ep, hP, hQ⟩ : ∃ ep : ℝ, ((p = x ∧ q = y ∧ ep = e) ∨ (p = y ∧ q = x ∧ ep = -e)) ∧
        ((q = x ∧ p = y ∧ -ep = e) ∨ (q = y ∧ p = x ∧ -ep = -e)) := by
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e, Or.inl ⟨h1, h2, rfl⟩, Or.inr ⟨h2, h1, rfl⟩⟩
      · exact ⟨-e, Or.inr ⟨h1, h2, rfl⟩, Or.inl ⟨h2, h1, by ring⟩⟩
    have hep : ep = 1 ∨ ep = -1 := by
      rcases hP with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rcases he with he | he <;> rw [h, he] <;> norm_num
    have hpR : ep * (r.posAt (t + 1) p 0 - cx0) = R0 := ((hcl0 p q ep hP).2.2.1 hcol).1
    have hqR : -ep * (r.posAt (t + 1) q 0 - cx0) = R0 := by
      have hQc := hcl0 q p (-ep) hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqcol
      rcases hqcol with h | h | h | h
      · rcases hQc.2.2.2.2.2 (Or.inl h) with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact h1
        · rw [hcol] at h2; exact absurd h2 (by decide)
      · rcases hQc.2.2.2.2.2 (Or.inr (Or.inl h)) with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact h1
        · rw [hcol] at h2; exact absurd h2 (by decide)
      · rcases hQc.2.2.2.2.2 (Or.inr (Or.inr h)) with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact h1
        · rw [hcol] at h2; exact absurd h2 (by decide)
      · exact (hQc.2.2.1 h).1
    have hp0 : r.posAt (t + 1) p 0 = cx0 + ep * R0 := by
      rcases hep with rfl | rfl <;> linarith
    have hq0 : r.posAt (t + 1) q 0 = cx0 - ep * R0 := by
      rcases hep with rfl | rfl <;> linarith
    have hcx : cxAt r x y (t + 1) = cx0 := by
      unfold cxAt
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    have hrad : radAt r x y (t + 1) = R0 := by
      unfold radAt
      have : |r.posAt (t + 1) x 0 - r.posAt (t + 1) y 0| = 2 * R0 := by
        rw [abs_eq (by linarith)]
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hep with rfl | rfl <;>
          first | (left; linarith) | (right; linarith)
      rw [this]; ring
    set O : P := !₂[cx0, lpY r x t₀] with hOdef
    obtain ⟨hO0, hO1⟩ := ws_O cx0 (lpY r x t₀)
    rw [hcx, hrad, hpy] at hgood
    rw [hcx, hrad, hpy]
    have key : ∀ l, l ≠ p → colAt r (t + 1) l ∈ ({cVertex, cEmove} : Finset Col) →
        colAt r (t + 1) l = cVertex ∧ dist (r.posAt (t + 1) l) O = 2 * R0 := by
      classical
      by_contra hcon
      push Not at hcon
      obtain ⟨l1, h1p, h1a, h1b⟩ := hcon
      set S := Finset.univ.filter (fun l => l ≠ p ∧
        colAt r (t + 1) l ∈ ({cVertex, cEmove} : Finset Col) ∧
        ¬ (colAt r (t + 1) l = cVertex ∧ dist (r.posAt (t + 1) l) O = 2 * R0)) with hSdef
      have hS : S.Nonempty :=
        ⟨l1, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1p, h1a, fun h => h1b h.1 h.2⟩⟩
      obtain ⟨m, hmS, hmin⟩ := S.exists_min_image (fun l => dist (r.posAt (t + 1) l) O) hS
      obtain ⟨-, hmp, hma, hmb⟩ := Finset.mem_filter.1 hmS
      have hrng : ∀ l, colAt r (t + 1) l ∈ ({cVertex, cEmove} : Finset Col) →
          R0 ≤ dist (r.posAt (t + 1) l) O ∧ dist (r.posAt (t + 1) l) O ≤ 2 * R0 := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with hl | hl
        · rcases hvx l hl with h | h <;> rw [h] <;> constructor <;> linarith
        · obtain ⟨-, -, h1, h2, -⟩ := hem l hl
          exact ⟨h1, h2⟩
      have hsees : SeesFatBoundary (r.posAt (t + 1)) p m := by
        refine ws_sees (r.posAt (t + 1)) p m O R0 (dist (r.posAt (t + 1) m) O) ep hR0 hep
          (by rw [hO0, hp0]; ring) (by rw [hO1, hpy]) rfl (hrng m hma).1 (hrng m hma).2
          (by rw [hO1]; exact hhigh m hma) ?_
        intro b hbp hbm
        by_cases hbq : b = q
        · subst hbq
          exact Or.inr (Or.inl ⟨by rw [hO1, hqy], by rw [hO0, hqR]⟩)
        · rcases hcl b hbp hbq with h | h
          · exact Or.inr (Or.inr (by rw [hO1]; exact h))
          · left
            refine ⟨?_, hsep b m hbm, hsep b p hbp⟩
            by_cases hbS : b ∈ S
            · exact hmin b hbS
            · have : colAt r (t + 1) b = cVertex ∧ dist (r.posAt (t + 1) b) O = 2 * R0 := by
                by_contra hn
                exact hbS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbp, h, hn⟩)
              rw [this.2]; exact (hrng m hma).2
      exact hmb (hgood m hmp hma hsees)
    exact key
  · -- (B)
    intro c R ep hR hep hpR hqR1 _hqR2 hall l hlp hl
    obtain ⟨hO0, hO1⟩ := ws_O c (r.posAt (t + 1) p 1)
    obtain ⟨-, hlR⟩ := hall l hlp hl
    refine ws_sees (r.posAt (t + 1)) p l !₂[c, r.posAt (t + 1) p 1] R (2 * R) ep hR hep
      (by rw [hO0]; rcases hep with rfl | rfl <;> linarith) hO1.symm hlR (by linarith) le_rfl
      (by rw [hO1, hpy]; exact hhigh l hl) ?_
    intro b hbp hbl
    by_cases hbq : b = q
    · subst hbq
      exact Or.inr (Or.inl ⟨by rw [hO1, hqy, hpy], by rw [hO0]; linarith⟩)
    · rcases hcl b hbp hbq with h | h
      · exact Or.inr (Or.inr (by rw [hO1, hpy]; exact h))
      · exact Or.inl ⟨(hall b hbp h).2.symm.le, hsep b l hbl, hsep b p hbp⟩

/-! ## `Spacing` at `t + 1` -/

/-- Two points at least `3` apart: same side of the centre line by the rows, otherwise by the
horizontal distance of `p` to the centre line. -/
theorem ws_far0 {p v : P} {c : ℝ} (hrow : 0 < (p 0 - c) * (v 0 - c) → 3 ≤ |p 1 - v 1|)
    (hsq : 13 ≤ (p 0 - c) ^ 2) : 3 ≤ dist p v := by
  have hd := pc_dist_sq p v
  have h9 : 9 ≤ dist p v ^ 2 := by
    rw [hd]
    by_cases h : 0 < (p 0 - c) * (v 0 - c)
    · have h3 := hrow h
      nlinarith [sq_abs (p 1 - v 1), abs_nonneg (p 1 - v 1), sq_nonneg (p 0 - v 0)]
    · push Not at h
      nlinarith [sq_nonneg (v 0 - c), sq_nonneg (p 1 - v 1)]
  nlinarith [dist_nonneg (x := p) (y := v)]

/-- The same for a robot moved outward from `p` to `u` at the same height. -/
theorem ws_far {p u v : P} {c el : ℝ} (hel : el = 1 ∨ el = -1) (hu1 : u 1 = p 1)
    (hrow : 0 < (p 0 - c) * (v 0 - c) → 3 ≤ |p 1 - v 1|) (hpos : 0 < el * (p 0 - c))
    (hout : el * (p 0 - c) ≤ el * (u 0 - c)) (hsq : 13 ≤ (p 0 - c) ^ 2) : 3 ≤ dist u v := by
  have hd := pc_dist_sq u v
  have hee : el * el = 1 := by rcases hel with rfl | rfl <;> norm_num
  have h9 : 9 ≤ dist u v ^ 2 := by
    rw [hd, hu1]
    by_cases h : 0 < (p 0 - c) * (v 0 - c)
    · have h3 := hrow h
      nlinarith [sq_abs (p 1 - v 1), abs_nonneg (p 1 - v 1), sq_nonneg (u 0 - v 0)]
    · push Not at h
      have hprod : el * (p 0 - c) * (el * (v 0 - c)) = (p 0 - c) * (v 0 - c) := by
        linear_combination ((p 0 - c) * (v 0 - c)) * hee
      have hB : el * (v 0 - c) ≤ 0 := by
        by_contra hc
        push Not at hc
        have := mul_pos hpos hc
        linarith
      have hD : el * (p 0 - c) ≤ el * (u 0 - c) - el * (v 0 - c) := by linarith
      have hsq1 : (u 0 - v 0) ^ 2 = (el * (u 0 - c) - el * (v 0 - c)) ^ 2 := by
        linear_combination (-(u 0 - v 0) ^ 2) * hee
      have hsq2 : (p 0 - c) ^ 2 = (el * (p 0 - c)) ^ 2 := by
        linear_combination (-(p 0 - c) ^ 2) * hee
      have h13 : 13 ≤ (el * (u 0 - c) - el * (v 0 - c)) ^ 2 := by
        nlinarith [mul_le_mul hD hD hpos.le (by linarith)]
      nlinarith [sq_nonneg (p 1 - v 1)]
  nlinarith [dist_nonneg (x := u) (y := v)]

/-- A point at least `R` from `(c, Y)` and between `Y + 3` and `Y + R - 1` in height is at least
`√13` off the line `x = c`. -/
theorem ws_rad {u : P} {c Y R : ℝ} (hR : 7 ≤ R) (hd : R ≤ dist u !₂[c, Y]) (h3 : Y + 3 ≤ u 1)
    (h1 : u 1 + 1 ≤ Y + R) : 13 ≤ (u 0 - c) ^ 2 := by
  have h := PhaseCertArrExp.hp_dsq u c Y
  have h2 : R ^ 2 ≤ dist u !₂[c, Y] ^ 2 := pow_le_pow_left₀ (by linarith) hd 2
  have h4 : (u 1 - Y) ^ 2 ≤ (R - 1) ^ 2 := by nlinarith
  nlinarith

/-- The auxiliary expansion invariant on `[t₀, t]` (the induction of `arr_exp`, as in
`PhaseCertArrStepWinVert.wv_aux`). -/
theorem ws_aux {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1)) :
    ∀ u, t₀ ≤ u → u ≤ t → PhaseCertArrExp.Aux r x y t₀ u := by
  have hHyp : ∀ u, t₀ ≤ u → u ≤ t → PhaseCertArrExp.HypAt r x y t₀ u := fun u h1 h2 =>
    ⟨hH u h1 h2, hWin u h1 h2, hinv u (by omega)⟩
  have hA : ∀ u, t₀ ≤ u → u ≤ t → ∀ v, t₀ ≤ v → v ≤ u → PhaseCertArrExp.Aux r x y t₀ v := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base =>
      intro _ v h1 h2
      rw [show v = t₀ by omega]
      exact PhaseCertArrExp.aux_init inst r d hadm x y t₀ (hH t₀ le_rfl ht).1
    | succ u hu ih =>
      intro hut v h1 h2
      rcases Nat.lt_or_eq_of_le h2 with h | rfl
      · exact ih (by omega) v h1 (by omega)
      · obtain ⟨-, -, hP, hR, hD, -⟩ := hH (u + 1) (by omega) hut
        exact PhaseCertArrExp.aux_step inst r d hadm x y t₀ u ⟨hu, fun w h1 h2 => hHyp w h1 (by omega),
          ⟨hP, hR, hD, hinv (u + 1) (by omega)⟩, fun s hs => hent s (by omega), ih (by omega)⟩
  exact fun u h1 h2 => hA u h1 h2 u h1 le_rfl

/-- **`Spacing` at `t + 1`**.  Only the robot named by the event changes.  A *Look*, or a
*Compute* of an arc robot, keeps `Spacing` at `t`.  A `move4` *Compute* keeps the position, which
is on `S(t)` between `L_p + 3` and the top minus `1`: `VertexRows` on its side, and at least `√13`
off the centre line otherwise.  A moving `vertex` robot stays.  An `emove` robot moves at its
height and outward on its side (`X3`), from at least `√13` off the centre line (`ExpPart`, `X6`,
`VertexHigh`). -/
theorem ws_spacing {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (x y : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1)) : Spacing r (t + 1) := by
  have hAux := ws_aux inst r d hadm x y t₀ t ht hH hWin hinv hent t ht le_rfl
  obtain ⟨hEm, -, hSp, -, -, -, -, hVL, -, -, -, -, ⟨-, -, -, -, hVR⟩, hVH⟩ := hWin t ht le_rfl
  obtain ⟨-, hPiv, -, hDodge, -⟩ := (hH t ht le_rfl).2
  have hR7 : 7 ≤ radAt r x y t := by unfold radAt; linarith [hPiv.2.2.2.2.2.1]
  -- an `emove` robot moving towards `z`
  have hem : ∀ l m, l ≠ m → colAt r t l = cEmove →
      colAt r t m ∈ ({cVertex, cEmove} : Finset Col) → ∀ z : P,
      (r.state t).phase l = .moving z → ∀ u ∈ segment ℝ (r.posAt t l) z,
      3 ≤ dist u (r.posAt t m) := by
    intro l m hlm hel hm z hz u hu
    obtain ⟨c, R, e, hB, -, -, hX3, -, hX6, -⟩ := hAux.2 (hEm l hel)
    obtain ⟨hR, he, hpv, -, -, h4, -⟩ := hB
    obtain ⟨hx, hy, hdR, -, h5, -⟩ := h4 l hel
    have g1 := ((hpv x y e (Or.inl ⟨rfl, rfl, rfl⟩)).2.2.1 hx).1
    have g2 := ((hpv y x (-e) (Or.inr ⟨rfl, rfl, rfl⟩)).2.2.1 hy).1
    have hcx : cxAt r x y t = c := by
      unfold cxAt
      rcases he with rfl | rfl <;> linarith
    have hlA : colAt r t l ∈ ({cVertex, cEmove} : Finset Col) := by rw [hel]; decide
    obtain ⟨el, hel1, hpos, hout⟩ := hX3 l hel z hz
    have hz1 := (h5 z hz).1
    obtain ⟨τ, hτ0, hτ1, hw⟩ := PhaseCertArrExp.seg_coord hu
    have hu1 : u 1 = r.posAt t l 1 := by rw [hw 1, hz1]; ring
    have hu0 : el * (r.posAt t l 0 - c) ≤ el * (u 0 - c) := by
      rw [hw 0]
      nlinarith [mul_nonneg hτ0 (sub_nonneg.2 hout)]
    have hsq : 13 ≤ (r.posAt t l 0 - c) ^ 2 :=
      ws_rad hR hdR (hVH.1 l hlA).1 (hX6 l hlA).1
    have hrow : 0 < (r.posAt t l 0 - c) * (r.posAt t m 0 - c) →
        3 ≤ |r.posAt t l 1 - r.posAt t m 1| := fun h =>
      hVR.1 l m hlm hlA hm (by rw [hcx]; exact h)
    exact ws_far hel1 hu1 hrow hpos hu0 hsq
  -- the robot `l` acts, `m` does not
  have key : ∀ l m, l ≠ m → colAt r (t + 1) l ∈ ({cVertex, cEmove} : Finset Col) →
      colAt r (t + 1) m ∈ ({cVertex, cEmove} : Finset Col) →
      r.posAt (t + 1) m = r.posAt t m → colAt r (t + 1) m = colAt r t m →
      3 ≤ dist (r.posAt (t + 1) l) (r.posAt (t + 1) m) := by
    intro l m hlm hl hm hpm hcm
    rw [hpm]
    rw [hcm] at hm
    rcases PhaseCertArrExp.rstep inst r d hadm t l with
        ⟨hp, hc, -⟩ | ⟨-, -, hp, hc, -⟩ | ⟨-, a, cf, hph, hp, -, hcf2, σ, -, hc, -⟩ |
        ⟨z, q, -, hph, hon, hc, -⟩ | ⟨z, -, hph, hp, hc, -⟩
    · rw [hp]; rw [hc] at hl; exact hSp l m hlm hl hm
    · rw [hp]; rw [hc] at hl; exact hSp l m hlm hl hm
    · rw [hp]
      by_cases hct : colAt r t l ∈ ({cVertex, cEmove} : Finset Col)
      · exact hSp l m hlm hct hm
      · rw [hc, PhaseCertArrExp.g_fst] at hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        have hsrc := PhaseCertArrExp.ra_arc_src _ _ _ hl
        rw [hcf2] at hsrc
        rcases hsrc with h | h | hmv
        · exact absurd (by rw [h]; decide) hct
        · exact absurd (by rw [h]; decide) hct
        · have hnm : ∀ w : P, (r.state t).phase l ≠ .moving w := by
            intro w h; rw [hph] at h; cases h
          obtain ⟨-, -, -, hd4⟩ := hDodge.2.2.2.2.2.2.1 l hmv
          have h3 := (hVH.2 l hmv).2 hnm
          have h1 := (hVL l (by rw [hmv]; decide)).1
          have hsq := ws_rad hR7 (hd4 hnm).ge h3 h1
          exact ws_far0 (fun h => (hVR.2 l m hmv hm h).2 hnm) hsq
    · rw [hc] at hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with hv | hv
      · have hz := PhaseCertArrExp.vertex_pending inst r d hadm t l z hv hph
        rw [hz, segment_same, Set.mem_singleton_iff] at hon
        rw [hon]
        exact hSp l m hlm (by rw [hv]; decide) hm
      · exact hem l m hlm hv hm z hph _ hon
    · rw [hc] at hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with hv | hv
      · have hz := PhaseCertArrExp.vertex_pending inst r d hadm t l z hv hph
        rw [hp, hz]
        exact hSp l m hlm (by rw [hv]; decide) hm
      · rw [hp]
        exact hem l m hlm hv hm z hph z (right_mem_segment ℝ _ _)
  intro l m hlm hl hm
  by_cases hAm : PhaseCertArrExp.Acts r t m
  · have hAl : ¬ PhaseCertArrExp.Acts r t l := fun h =>
      hlm (PhaseCertArrExp.acts_unique h hAm)
    obtain ⟨hp, hc, -⟩ := PhaseCertArrExp.unch inst r d hadm t l hAl
    rw [dist_comm]
    exact key m l (Ne.symm hlm) hm hl hp hc
  · obtain ⟨hp, hc, -⟩ := PhaseCertArrExp.unch inst r d hadm t m hAm
    exact key l m hlm hl hm hp hc

/-- **#3797 piece**: `Win` clauses ExpSight, Spacing at the successor (win_sight). -/
theorem win_sight (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1)) :
    ExpSight r x y (t + 1) ∧ Spacing r (t + 1) := by
  exact ⟨ws_expSight inst r x y t₀ t ht hH hWin hinv hX hA,
    ws_spacing inst r d hadm x y t₀ t ht hH hWin hinv (by rw [hxy]; exact hent)⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepWinSight
