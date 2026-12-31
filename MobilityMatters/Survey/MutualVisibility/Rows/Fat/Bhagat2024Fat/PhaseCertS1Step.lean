module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Shared.P1FlipInj
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2SeesAbove
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS1Rule
public import MobilityMatters.Survey.MutualVisibility.Shared.LdBHmove
public import MobilityMatters.Survey.MutualVisibility.Shared.LdBCand
public import MobilityMatters.Survey.MutualVisibility.Shared.P1BVmove
public import MobilityMatters.Survey.MutualVisibility.Shared.P1BOff
public import MobilityMatters.Survey.MutualVisibility.Shared.DupIvCases
public import MobilityMatters.Survey.MutualVisibility.Shared.DgExt

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS1Step (piece of #3721)

[Bhagat2024Fat] §3.2–3.3, case S1 before the first ready time (`PivotsS1Inv.iv_step`, #3500, without
`SepAll.sep_all`).  **To prove** `g_step_s1`: if the S1 clause `G inst r Y a b` holds at every
`s ≤ t`, no time `≤ t` is a ready time (`ReadyS1`), and the robots are pairwise at distance at
least `2` at every `s ≤ t`, and P2 supplies non-entry at `t`, then `G` holds at `t + 1`.  `PivotsS1Inv.iv_step` proves the same
conclusion using the whole-run `SepAll.sep_all` (which imports `Safety`: an import cycle); here
the separation is a hypothesis on the prefix only, which `PhaseCertificate.cert_s1` supplies from
`Inv` via `sep_of_inv`.  Expected route: copy the proof of `iv_step` (PivotsS1Inv.lean:947) and
its helpers into this file as helper lemmas, with every use of `sep_all` at a time `s ≤ t`
replaced by `hsep s`.  `G`, `NE`, `EN`, `ReadyS1` here are the copies in `PhaseCertificateCore`
(definitionally the same as `PivotsS1Inv`'s).  Do not import `PivotsS1Inv` (it reaches `Safety`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2–3.3 (case S1), `PivotsS1Inv.iv_step` | `g_step_s1` | PROVED (via `g_step_s1_of`; non-entry `hno` supplied by P2 #3796) |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS1Step

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! Helpers (hub tasks #3795, #6720).  `PivotsS1Inv` imports this file: its `iv_flip_sep`, `iv_seg1`,
`iv_seg_low`, `iv_sees_some`, `iv_incl_y`, `iv_vdest`, `iv_sel_end`, `iv_hmove` and `iv_corner_flip`
are applications of the `p1_*` lemmas proved here. -/

theorem p1_upd {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    (s : Assemble.PlaneEvents.EState sys S) (i j : Fin n) (v : (sys.Pos × sys.Light) × S) :
    Function.update s.conf i v j = if j = i then v else s.conf j :=
  Function.update_apply _ _ _ _

/-- How one event changes one robot (the shared `Shared.dup_iv_cases`). -/
theorem p1_cases {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos) (j : Fin n) :
    (((s.run alg paths adv e).conf j).1 = (s.conf j).1 ∧
        (s.run alg paths adv e).phase j = s.phase j) ∨
    (s.phase j = .idle ∧ ((s.run alg paths adv e).conf j).1 = (s.conf j).1 ∧
        (s.run alg paths adv e).phase j = .looked adv s.seen) ∨
    (e = .compute j ∧ ∃ a cf, s.phase j = .looked a cf ∧
        ((s.run alg paths adv e).conf j).1.1 = (s.conf j).1.1) ∨
    (∃ y q, s.phase j = .moving y ∧ paths.on (s.conf j).1.1 y q ∧
        ((s.run alg paths adv e).conf j).1 = (q, (s.conf j).1.2) ∧
        (s.run alg paths adv e).phase j = s.phase j) ∨
    (e = .arrive j ∧ ∃ y, s.phase j = .moving y ∧
        ((s.run alg paths adv e).conf j).1 = (y, (s.conf j).1.2) ∧
        (s.run alg paths adv e).phase j = .idle) :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_iv_cases s adv e j

theorem p1_step_state {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) :
    r.state (t + 1) = (r.state t).run
      (PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
      (Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
      (r.adv t) (r.ev t) := rfl

/-! Plane geometry. -/

theorem p1_pt_eq {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q :=
  MobilityMatters.Survey.MutualVisibility.Shared.DgExt.dg_ext h0 h1

theorem p1_flip_inj {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x y : P} (h : flipX σ x = flipX σ y) :
    x = y :=
  MobilityMatters.Survey.MutualVisibility.Shared.P1FlipInj.p1_flip_inj hσ h

theorem p1_flip_sep {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {u v : P} (h : 2 ≤ dist u v) :
    2 ≤ dist (flipX σ u) (flipX σ v) := by
  have h1 := SeesAbove.sa_dsq (flipX σ u) (flipX σ v)
  have h2 := SeesAbove.sa_ge2 h
  rw [EntryRule.er_fl0, EntryRule.er_fl0, EntryRule.er_fl1, EntryRule.er_fl1] at h1
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h3 : (σ * u 0 - σ * v 0) ^ 2 = (u 0 - v 0) ^ 2 := by
    have : (σ * u 0 - σ * v 0) ^ 2 = (σ * σ) * (u 0 - v 0) ^ 2 := by ring
    rw [this, hs, one_mul]
  have h0 := dist_nonneg (x := flipX σ u) (y := flipX σ v)
  by_contra hlt
  push Not at hlt
  nlinarith [mul_lt_mul'' hlt hlt h0 h0]

theorem p1_seg_same {x q : P} (h : q ∈ segment ℝ x x) : q = x := by
  rw [segment_same] at h
  exact h

theorem p1_seg1 {x y q : P} (h : q ∈ segment ℝ x y) : min (x 1) (y 1) ≤ q 1 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := h
  have e : (u • x + v • y) 1 = u * x 1 + v * y 1 := by simp
  rw [e]
  obtain rfl : u = 1 - v := by linarith
  rcases le_total (x 1) (y 1) with h | h
  · rw [min_eq_left h]; nlinarith [mul_nonneg hv (sub_nonneg.2 h)]
  · rw [min_eq_right h]; nlinarith [mul_nonneg hu (sub_nonneg.2 h)]

theorem p1_seg_low {x y q : P} {Y : ℝ} (h : q ∈ segment ℝ x y) (hx : Y ≤ x 1) (hy : Y < y 1)
    (hq : q 1 ≤ Y) : q = x := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := h
  have e : (u • x + v • y) 1 = u * x 1 + v * y 1 := by simp
  rw [e] at hq
  obtain rfl : u = 1 - v := by linarith
  have hv0 : v = 0 := by
    by_contra hne
    have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hne)
    nlinarith [mul_pos hvp (sub_pos.2 hy), mul_nonneg hu (sub_nonneg.2 hx)]
  subst hv0
  simp

/-- A robot of a separated configuration sees some other robot (its nearest one). -/
theorem p1_sees_some {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (d e : Fin k) (hed : e ≠ d) : ∃ j, j ≠ d ∧ SeesFatBoundary c d j := by
  classical
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.erase d).exists_min_image (fun l => dist (c d) (c l))
    ⟨e, Finset.mem_erase.2 ⟨hed, Finset.mem_univ _⟩⟩
  have hjd : j ≠ d := (Finset.mem_erase.1 hj).1
  refine ⟨j, hjd, seesFatBoundary_of_openSegment (hsep d j (Ne.symm hjd)) ?_⟩
  intro l hld hlj
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hz hzl
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  have hl : dist (c d) (c j) ≤ dist (c d) (c l) :=
    hmin l (Finset.mem_erase.2 ⟨hld, Finset.mem_univ _⟩)
  have h1 := SeesAbove.sa_le1 (Metric.mem_closedBall.1 hzl)
  have h2 := SeesAbove.sa_ge2 (hsep j l (Ne.symm hlj))
  have h3 := SeesAbove.sa_ge2 (hsep d j (Ne.symm hjd))
  have h4 : dist (c d) (c j) ^ 2 ≤ dist (c d) (c l) ^ 2 := pow_le_pow_left₀ dist_nonneg hl 2
  rw [SeesAbove.sa_dsq, SeesAbove.sa_dsq] at h4
  have e0 : (u • c d + v • c j) 0 = u * c d 0 + v * c j 0 := by simp
  have e1 : (u • c d + v • c j) 1 = u * c d 1 + v * c j 1 := by simp
  rw [e0, e1] at h1
  obtain rfl : v = 1 - u := by linarith
  have hu1 : 0 ≤ 1 - u := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h4 hu.le, mul_le_mul_of_nonneg_left h2 hu1,
    mul_le_mul_of_nonneg_left h3 (sq_nonneg u), sq_nonneg (2 * u - 1)]

/-! The rule. -/

theorem p1_incl_y (p : P) (O : Finset (P × Col)) (κ len : ℝ) (hlen : 16 ≤ len) :
    p 1 + 8 < inclPt p O κ len 1 := by
  have hb : 0 ≤ inclAngle p O κ ∧ inclAngle p O κ ≤ Real.pi / 4 := by
    have harc : ∀ x : ℝ, 0 ≤ Real.arccos x / 4 ∧ Real.arccos x / 4 ≤ Real.pi / 4 := fun x =>
      ⟨div_nonneg (Real.arccos_nonneg x) (by norm_num), by linarith [Real.arccos_le_pi x]⟩
    unfold inclAngle
    split_ifs
    · exact harc _
    · constructor <;> linarith [Real.pi_pos]
  have hcos : Real.sqrt 2 / 2 ≤ Real.cos (inclAngle p O κ) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hb.1 (by linarith [Real.pi_pos]) hb.2
  have hs2 : 1 < Real.sqrt 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  show p 1 + 8 < p 1 + len * Real.cos (inclAngle p O κ)
  nlinarith [mul_nonneg (sub_nonneg.2 hlen) (sub_nonneg.2 hcos),
    mul_nonneg (sub_nonneg.2 hlen) (Real.sqrt_nonneg 2)]

theorem p1_vdest (p : P) (O : Finset (P × Col)) (hne : (oth p O).Nonempty)
    (hsep : ∀ x ∈ oth p O, 2 ≤ dist x.1 p) : p 1 + 8 < vDest p O 1 := by
  have hn : 2 ≤ nearD p O := by
    unfold nearD
    rw [dite_eq_left hne]
    apply Finset.le_inf'
    exact hsep
  have hc : (2 : ℝ) ≤ (⌈nearD p O⌉₊ : ℝ) := hn.trans (Nat.le_ceil _)
  unfold vDest
  split_ifs
  all_goals first
    | exact p1_incl_y _ _ _ _ (by linarith)
    | (show p 1 + 8 < p 1 + 8 * (⌈nearD p O⌉₊ : ℝ); linarith)

theorem p1_sel_cases (p : P) (O : Finset (P × Col)) :
    selectRule p cOff O = (cOff, p) ∨ selectRule p cOff O = (cMid, p) ∨
      (selectRule p cOff O).1 ∈ candFam ∪ pivFam := by
  have hm : markCol p O = cCand ∨ markCol p O = cMid := by
    unfold markCol
    split_ifs <;> simp
  unfold selectRule
  split_ifs
  all_goals first
    | exact absurd rfl ‹cOff ≠ cOff›
    | (left; rfl)
    | (right; right; show cVmove ∈ candFam ∪ pivFam; decide)
    | (rcases hm with h | h <;> rw [h]
       · right; right; show cCand ∈ candFam ∪ pivFam; decide
       · right; left; rfl)

theorem p1_sel_mid (p : P) (O : Finset (P × Col)) : selectRule p cMid O = (cMid, p) := by
  unfold selectRule
  rw [ite_eq_left (show cMid ≠ cOff by decide)]

theorem p1_sel_low (p : P) (O : Finset (P × Col)) (hab : (aboveS p O).Nonempty)
    (hl : ∀ x ∈ lineS p O, x.2 ≠ cCand ∧ x.2 ≠ cMid) :
    selectRule p cOff O = (cOff, p) ∨ (selectRule p cOff O).1 ∈ candFam ∪ pivFam := by
  unfold selectRule
  rw [ite_eq_right (fun h => h rfl), ite_eq_right (fun h => (Finset.nonempty_iff_ne_empty.1 hab) h.1), ite_eq_right]
  · split_ifs
    · right; show cVmove ∈ candFam ∪ pivFam; decide
    · left; rfl
  · rintro ⟨-, -, x, hx, hc⟩
    rcases hc with hc | hc
    · exact (hl x hx).1 hc
    · exact (hl x hx).2 hc

theorem p1_sel_end (p : P) (O : Finset (P × Col)) (hc : IsCorner p O) :
    selectRule p cOff O = (cOff, p) ∨ selectRule p cOff O = (cCand, p) ∨
      selectRule p cOff O = (cVmove, vDest p O) ∨
      ((∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (aboveS p O).Nonempty ∧
        selectRule p cOff O = (cVmove, !₂[p 0, aboveY p O])) := by
  have hm : markCol p O = cCand := by
    unfold markCol
    rw [ite_eq_left hc]
  unfold selectRule
  rw [ite_eq_right (fun h => h rfl)]
  split_ifs with h2 h3 h4 h5
  · right; right; left; rfl
  · right; left; rw [hm]
  · right; left; rw [hm]
  · right; right; right
    exact ⟨h5.2.1, Finset.card_pos.1 (by rw [h5.1]; norm_num), rfl⟩
  · left; rfl

theorem p1_cand (p : P) (O : Finset (P × Col)) :
    candRule p O = (cVmove, vDest p O) ∨ candRule p O = (cCand, p) := by
  unfold candRule
  split_ifs
  · left; rfl
  · right; rfl

theorem p1_hmove (p : P) (O : Finset (P × Col)) :
    ((hmoveRule p O).1 = cHmove ∨ (hmoveRule p O).1 = cAmove ∨ (hmoveRule p O).1 = cPivot) ∧
      p 1 ≤ (hmoveRule p O).2 1 := by
  unfold hmoveRule
  split_ifs with h1 h2
  · refine ⟨Or.inr (Or.inl rfl), ?_⟩
    obtain ⟨x, hx⟩ := id h1
    exact (Finset.mem_filter.1 hx).2.2.le.trans (Finset.le_sup' (fun x : P × Col => x.1 1) hx)
  all_goals first
    | exact ⟨Or.inl rfl, le_rfl⟩
    | exact ⟨Or.inr (Or.inr rfl), le_rfl⟩

theorem p1_pivot (p : P) (O : Finset (P × Col)) (hT : ¬ TwoPiv O) :
    pivotRule p O = (cHmove, p) ∨ pivotRule p O = (cPivot, p) := by
  unfold pivotRule
  by_cases h1 : (pivs O).card = 2 ∧ p 1 < pY O
  · left; rw [ite_eq_left h1]
  · right; rw [ite_eq_right h1, ite_eq_left (Or.inl hT)]

theorem p1_b_off (p : P) (col : Col) (O : Finset (P × Col)) (hc : col = cOff ∨ col = cMid)
    (hT : ¬ TwoPiv O) : bRule p col O = selectRule p col O := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_off p col O hc hT

theorem p1_b_cand (p : P) (O : Finset (P × Col)) : bRule p cCand O = candRule p O := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_cand p O

theorem p1_b_vmove (p : P) (O : Finset (P × Col)) : bRule p cVmove O = (cHmove, hDest p O) := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_vmove p O

theorem p1_b_hmove (p : P) (O : Finset (P × Col)) : bRule p cHmove O = hmoveRule p O := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_hmove p O

theorem p1_b_amove (p : P) (O : Finset (P × Col)) : bRule p cAmove O = (cPivot, p) := by
  unfold bRule
  rw [ite_eq_right (show ¬ (cAmove = cOff ∨ cAmove = cMid) by decide),
    ite_eq_right (show ¬ (cAmove = cCand) by decide), ite_eq_right (show ¬ (cAmove = cVmove) by decide),
    ite_eq_right (show ¬ (cAmove = cHmove) by decide), ite_eq_left rfl]

theorem p1_b_pivot (p : P) (O : Finset (P × Col)) : bRule p cPivot O = pivotRule p O := by
  unfold bRule
  rw [ite_eq_right (show ¬ (cPivot = cOff ∨ cPivot = cMid) by decide),
    ite_eq_right (show ¬ (cPivot = cCand) by decide), ite_eq_right (show ¬ (cPivot = cVmove) by decide),
    ite_eq_right (show ¬ (cPivot = cHmove) by decide), ite_eq_right (show ¬ (cPivot = cAmove) by decide),
    ite_eq_left rfl]

theorem p1_hd1 (p : P) (O : Finset (P × Col)) : hDest p O 1 = p 1 := rfl

theorem p1_g1 (σ : ℝ) (p : P) (col : Col) (O : Finset (P × Col)) :
    (gRule σ p col O).1 =
      (bRule (flipX σ p) col (O.image fun x : P × Col => (flipX σ x.1, x.2))).1 := rfl

theorem p1_g2 (σ : ℝ) (p : P) (col : Col) (O : Finset (P × Col)) :
    (gRule σ p col O).2 1 =
      (bRule (flipX σ p) col (O.image fun x : P × Col => (flipX σ x.1, x.2))).2 1 :=
  EntryRule.er_fl1 σ _

theorem p1_gstay {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : P} {col c : Col} {O : Finset (P × Col)}
    (h : bRule (flipX σ p) col (O.image fun x : P × Col => (flipX σ x.1, x.2)) = (c, flipX σ p)) :
    gRule σ p col O = (c, p) := by
  unfold gRule
  rw [h]
  show (c, flipX σ (flipX σ p)) = (c, p)
  rw [Bridge.fb_flip_flip hσ]

theorem p1_gmove {σ : ℝ} {p : P} {col c : Col} {O : Finset (P × Col)} {v : P}
    (h : bRule (flipX σ p) col (O.image fun x : P × Col => (flipX σ x.1, x.2)) = (c, v)) :
    (gRule σ p col O).1 = c ∧ (gRule σ p col O).2 1 = v 1 := by
  constructor
  · rw [p1_g1, h]
  · rw [p1_g2, h]

theorem p1_corner_flip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (h : IsCorner p O) :
    IsCorner (flipX σ p) (O.image fun x : P × Col => (flipX σ x.1, x.2)) := by
  apply EntryRuleS1.s1_corner hσ
  have hid : ((O.image fun x : P × Col => (flipX σ x.1, x.2)).image
      fun x : P × Col => (flipX σ x.1, x.2)) = O := by
    rw [Finset.image_image]
    refine (Finset.image_congr ?_).trans Finset.image_id
    intro x _
    simp [Bridge.fb_flip_flip hσ]
  rw [Bridge.fb_flip_flip hσ, hid]
  exact h

theorem p1_mem_oth {p : P} {O : Finset (P × Col)} {x : P × Col} (h : x ∈ O) (hne : x.1 ≠ p) :
    x ∈ oth p O := Finset.mem_filter.2 ⟨h, hne⟩

theorem p1_mem_above {p : P} {O : Finset (P × Col)} {x : P × Col} (h : x ∈ O)
    (hlt : p 1 < x.1 1) : x ∈ aboveS p O :=
  Finset.mem_filter.2 ⟨p1_mem_oth h (fun he => by rw [he] at hlt; exact lt_irrefl _ hlt), hlt⟩


/-- The snapshot of the run at time `s`: positions and colours. -/
noncomputable def p1_sn {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ) :
    Fin k → P × Col := fun j => (r.posAt s j, colAt r s j)

/-- The global rule applied by robot `l` to the snapshot of time `s`, frame sign `σ`. -/
noncomputable def p1_gR {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ) (σ : ℝ)
    (l : Fin k) : Col × P :=
  gRule σ (r.posAt s l) (colAt r s l) (gviewF (p1_sn r s) l)

theorem p1_end_y {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {t : ℕ} {c : Fin k} (hY : inst.start c 1 = Y) (h : EN inst r Y t c) : Y ≤ r.posAt t c 1 := by
  rcases h with ⟨-, hp, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · rw [hp, hY]
  · exact h
  · linarith

theorem p1_piv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} (hG : G inst r Y a b t) (l : Fin k) (h : colAt r t l ∈ pivFam) :
    (l = a ∨ l = b) ∧ colAt r t l = cPivot ∧ Y + 8 < r.posAt t l 1 := by
  by_cases hl : l = a ∨ l = b
  · rcases (hG l).2 hl with ⟨hc, -, -⟩ | ⟨hc, -⟩ | ⟨hc, hp, -⟩
    · rcases hc with hc | hc <;> rw [hc] at h <;> exact absurd h (by decide)
    · rw [hc] at h; exact absurd h (by decide)
    · rcases hc with hc | hc | hc
      · rw [hc] at h; exact absurd h (by decide)
      · rw [hc] at h; exact absurd h (by decide)
      · exact ⟨hl, hc, hp⟩
  · push Not at hl
    rcases ((hG l).1 hl.1 hl.2).1 with hc | hc <;> rw [hc] at h <;> exact absurd h (by decide)

theorem p1_cand_at {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} (hG : G inst r Y a b t) (l : Fin k) (h : colAt r t l = cCand) :
    (l = a ∨ l = b) ∧ r.posAt t l = inst.start l := by
  by_cases hl : l = a ∨ l = b
  · refine ⟨hl, ?_⟩
    rcases (hG l).2 hl with ⟨-, hp, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
    · exact hp
    · rw [h] at hc; exact absurd hc (by decide)
    · rw [h] at hc; rcases hc with hc | hc | hc <;> exact absurd hc (by decide)
  · push Not at hl
    rcases ((hG l).1 hl.1 hl.2).1 with hc | hc <;> rw [h] at hc <;> exact absurd hc (by decide)

theorem p1_mid_at {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} (hG : G inst r Y a b t) (l : Fin k) (h : colAt r t l = cMid) :
    ¬ (l = a ∨ l = b) := by
  intro hl
  rcases (hG l).2 hl with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
  · rw [h] at hc; rcases hc with hc | hc <;> exact absurd hc (by decide)
  · rw [h] at hc; exact absurd hc (by decide)
  · rw [h] at hc; rcases hc with hc | hc | hc <;> exact absurd hc (by decide)

theorem p1_at_Y {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} (hG : G inst r Y a b t) (l : Fin k) (hY : r.posAt t l 1 ≤ Y) :
    r.posAt t l = inst.start l := by
  by_cases hl : l = a ∨ l = b
  · rcases (hG l).2 hl with ⟨-, hp, -⟩ | ⟨-, -, hp, -⟩ | ⟨-, hp, -⟩
    · exact hp
    · exact hp hY
    · exfalso; linarith
  · push Not at hl
    exact ((hG l).1 hl.1 hl.2).2.1

theorem p1_mem {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ)
    (l : Fin k) (σ : ℝ) {x : P × Col}
    (hx : x ∈ (gviewF (p1_sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2)) :
    ∃ e, (e = l ∨ (e ≠ l ∧ SeesFatBoundary (r.posAt s) l e)) ∧
      x = (flipX σ (r.posAt s e), colAt r s e) := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨e, he, rfl⟩ := (Bridge.fb_mem_gviewF (p1_sn r s) l y).1 hy
  exact ⟨e, he, rfl⟩

theorem p1_in_view {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ)
    (l e : Fin k) (σ : ℝ) (hel : e ≠ l) (hse : SeesFatBoundary (r.posAt s) l e) :
    (flipX σ (r.posAt s e), colAt r s e) ∈
      (gviewF (p1_sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2) :=
  Finset.mem_image.2 ⟨p1_sn r s e, (Bridge.fb_mem_gviewF (p1_sn r s) l _).2 ⟨e, Or.inr ⟨hel, hse⟩, rfl⟩,
    rfl⟩

/-- Before a ready time no robot sees two pivots on one line. -/
theorem p1_notTwo {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {s : ℕ} (htop : ∀ l, inst.start l 1 ≤ Y) (hG : G inst r Y a b s)
    (hnr : ¬ ReadyS1 r s) (l : Fin k) (σ : ℝ) :
    ¬ TwoPiv ((gviewF (p1_sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2)) := by
  set O' := (gviewF (p1_sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2) with hO'
  rintro ⟨h2, hpy⟩
  obtain ⟨x, hx, y, hy', hxy⟩ := Finset.one_lt_card.1 (by rw [h2]; norm_num : 1 < (pivs O').card)
  have hne : (pivs O').Nonempty := ⟨x, hx⟩
  have bnd : ∀ z ∈ pivs O', z.1 1 = pY O' := by
    intro z hz
    have h1 : pyMin O' ≤ z.1 1 := by
      unfold pyMin
      rw [dite_eq_left hne]
      exact Finset.inf'_le (fun x : P × Col => x.1 1) hz
    have h3 : z.1 1 ≤ pY O' := by
      unfold pY
      rw [dite_eq_left hne]
      exact Finset.le_sup' (fun x : P × Col => x.1 1) hz
    linarith
  have hxy1 := (bnd x hx).trans (bnd y hy').symm
  have hxm := Finset.mem_filter.1 hx
  have hym := Finset.mem_filter.1 hy'
  obtain ⟨jx, -, rfl⟩ := p1_mem r s l σ hxm.1
  obtain ⟨jy, -, rfl⟩ := p1_mem r s l σ hym.1
  obtain ⟨hjx, hcx, hpx⟩ := p1_piv hG jx hxm.2
  obtain ⟨hjy, hcy, hpy'⟩ := p1_piv hG jy hym.2
  have hjj : jx ≠ jy := by
    rintro rfl
    exact hxy rfl
  have hyeq : r.posAt s jx 1 = r.posAt s jy 1 := by
    have h' : flipX σ (r.posAt s jx) 1 = flipX σ (r.posAt s jy) 1 := hxy1
    rwa [EntryRule.er_fl1, EntryRule.er_fl1] at h'
  apply hnr
  refine ⟨jx, jy, hjj, hcx, hcy, hyeq, fun m hm1 hm2 => ?_⟩
  have hmab : m ≠ a ∧ m ≠ b := by
    rcases hjx with rfl | rfl <;> rcases hjy with rfl | rfl
    · exact absurd rfl hjj
    · exact ⟨hm1, hm2⟩
    · exact ⟨hm2, hm1⟩
    · exact absurd rfl hjj
  obtain ⟨hc, hp, -, -⟩ := (hG m).1 hmab.1 hmab.2
  refine ⟨hc, ?_⟩
  rw [hp]
  linarith [htop m]

/-- **The rule of a robot other than the ends** at a *Look* before a ready time
(`PivotsS1Inv.iv_rule_ne`): the non-entry into `candFam ∪ pivFam` is read from `NoEntryRule`
instead of the corner-mark and branch-4 lemmas, and the separation at `s` is a hypothesis. -/
theorem p1_rule_ne {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (Y : ℝ) (htop : ∀ l, inst.start l 1 ≤ Y)
    (a b : Fin k) (ha : inst.start a 1 = Y) (hb : inst.start b 1 = Y) (t s : ℕ) (hst : s ≤ t)
    (hG : G inst r Y a b s) (hnr : ¬ ReadyS1 r s)
    (hsep : ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    (hno : NoEntryRule r {a, b} t)
    (l : Fin k) (hla : l ≠ a) (hlb : l ≠ b) (hev : r.ev s = .look l)
    (hidle : (r.state s).phase l = .idle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ((p1_gR r s σ l).1 = cOff ∨ (p1_gR r s σ l).1 = cMid) ∧ (p1_gR r s σ l).2 = r.posAt s l ∧
      (inst.start l 1 < Y → (p1_gR r s σ l).1 = cOff) := by
  obtain ⟨hcl, hpl, hbl, -⟩ := (hG l).1 hla hlb
  have hT := p1_notTwo htop hG hnr l σ
  unfold p1_gR
  rcases hcl with hc | hc
  · rw [hc]
    have hB := p1_b_off (flipX σ (r.posAt s l)) cOff
      ((gviewF (p1_sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2)) (Or.inl rfl) hT
    have hX : (selectRule (flipX σ (r.posAt s l)) cOff
        ((gviewF (p1_sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2))).1 ∉
          candFam ∪ pivFam := by
      intro hin
      have hin' : (gRule σ (r.posAt s l) cOff (gviewF (p1_sn r s) l)).1 ∈ candFam ∪ pivFam := by
        rw [p1_g1, hB]; exact hin
      have hlab : l ∉ ({a, b} : Finset (Fin k)) := by simp [hla, hlb]
      have hoff : colAt r s l ∉ candFam ∪ pivFam := by rw [hc]; decide
      have h := hno s hst l hlab hev hidle hoff σ hσ
      rw [hc] at h
      exact h hin'
    by_cases hlow : inst.start l 1 < Y
    · have hlt : r.posAt s l 1 < r.posAt s a 1 := by
        have := p1_end_y ha ((hG a).2 (Or.inl rfl))
        rw [hpl]; linarith
      obtain ⟨e, hel, he1, hse⟩ := SeesAbove.sees_above (r.posAt s) hsep l ⟨a, hlt⟩
      have hab' : (aboveS (flipX σ (r.posAt s l))
          ((gviewF (p1_sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2))).Nonempty := by
        refine ⟨_, p1_mem_above (p1_in_view r s l e σ hel hse) ?_⟩
        show flipX σ (r.posAt s l) 1 < flipX σ (r.posAt s e) 1
        rw [EntryRule.er_fl1, EntryRule.er_fl1]; exact he1
      have hln : ∀ x ∈ lineS (flipX σ (r.posAt s l))
          ((gviewF (p1_sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2)),
          x.2 ≠ cCand ∧ x.2 ≠ cMid := by
        intro x hx
        have hx1 := Finset.mem_filter.1 hx
        have hx0 := (Finset.mem_filter.1 hx1.1).1
        obtain ⟨e, -, rfl⟩ := p1_mem r s l σ hx0
        have he1 : r.posAt s e 1 = inst.start l 1 := by
          have h' : flipX σ (r.posAt s e) 1 = flipX σ (r.posAt s l) 1 := hx1.2
          rw [EntryRule.er_fl1, EntryRule.er_fl1, hpl] at h'
          exact h'
        constructor
        · intro hcand
          obtain ⟨hee, hpe⟩ := p1_cand_at hG e hcand
          have : inst.start e 1 = Y := by
            rcases hee with rfl | rfl
            · exact ha
            · exact hb
          rw [hpe] at he1
          linarith
        · intro hmid
          have hmid' : colAt r s e = cMid := hmid
          have hne := p1_mid_at hG e hmid'
          push Not at hne
          obtain ⟨-, hpe, hbe, -⟩ := (hG e).1 hne.1 hne.2
          rw [hpe] at he1
          have hlt' : inst.start e 1 < Y := by linarith
          rw [hbe hlt'] at hmid'
          exact absurd hmid' (by decide)
      rcases p1_sel_low _ _ hab' hln with h | h
      · rw [p1_gstay hσ (hB.trans h)]
        exact ⟨Or.inl rfl, rfl, fun _ => rfl⟩
      · exact absurd h hX
    · rcases p1_sel_cases (flipX σ (r.posAt s l))
          ((gviewF (p1_sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2)) with h | h | h
      · rw [p1_gstay hσ (hB.trans h)]
        exact ⟨Or.inl rfl, rfl, fun _ => rfl⟩
      · rw [p1_gstay hσ (hB.trans h)]
        exact ⟨Or.inr rfl, rfl, fun h' => absurd h' hlow⟩
      · exact absurd h hX
  · rw [hc]
    have h : gRule σ (r.posAt s l) cMid (gviewF (p1_sn r s) l) = (cMid, r.posAt s l) :=
      p1_gstay hσ (by rw [p1_b_off _ _ _ (Or.inr rfl) hT]; exact p1_sel_mid _ _)
    rw [h]
    refine ⟨Or.inr rfl, rfl, fun h' => ?_⟩
    have h2 := hbl h'
    rw [hc] at h2
    exact absurd h2 (by decide)


/-- **The rule of an end** at a *Look* before a ready time (`PivotsS1Inv.iv_rule_en`, separation at `s`). -/
theorem p1_rule_en {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (Y : ℝ) (htop : ∀ l, inst.start l 1 ≤ Y)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = Y) (hb : inst.start b 1 = Y)
    (hend : ∀ l, inst.start l 1 = Y →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0)
    (s : ℕ) (hG : G inst r Y a b s) (hnr : ¬ ReadyS1 r s)
    (hsep : ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    (c : Fin k) (hcab : c = a ∨ c = b) (hidle : (r.state s).phase c = .idle)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (((p1_gR r s σ c).1 = cOff ∨ (p1_gR r s σ c).1 = cCand) ∧ (p1_gR r s σ c).2 = r.posAt s c ∧
        r.posAt s c = inst.start c) ∨
      ((p1_gR r s σ c).1 = cVmove ∧ r.posAt s c = inst.start c ∧
        Y + 8 < (p1_gR r s σ c).2 1) ∨
      (((p1_gR r s σ c).1 = cHmove ∨ (p1_gR r s σ c).1 = cAmove ∨ (p1_gR r s σ c).1 = cPivot) ∧
        Y + 8 < r.posAt s c 1 ∧ r.posAt s c 1 ≤ (p1_gR r s σ c).2 1) := by
  have hT := p1_notTwo htop hG hnr c σ
  have hY : inst.start c 1 = Y := by
    rcases hcab with rfl | rfl
    · exact ha
    · exact hb
  unfold p1_gR
  rcases (hG c).2 hcab with ⟨hcol, hpos, -⟩ | ⟨hcol, -, -, hmv⟩ | ⟨hcol, hpos, -⟩
  · -- `off` or `cand` at its start
    have key : ∀ x ∈ lineS (r.posAt s c) (gviewF (p1_sn r s) c),
        inst.start a 0 ≤ x.1 0 ∧ x.1 0 ≤ inst.start b 0 := by
      intro x hx
      have hx1 := Finset.mem_filter.1 hx
      have hx0 := (Finset.mem_filter.1 hx1.1).1
      obtain ⟨e, -, rfl⟩ := (Bridge.fb_mem_gviewF (p1_sn r s) c x).1 hx0
      have hy1 : r.posAt s e 1 = r.posAt s c 1 := hx1.2
      rw [hpos, hY] at hy1
      have he : r.posAt s e = inst.start e := p1_at_Y hG e hy1.le
      have hey : inst.start e 1 = Y := by rw [← he]; exact hy1
      show inst.start a 0 ≤ r.posAt s e 0 ∧ r.posAt s e 0 ≤ inst.start b 0
      rw [he]
      exact hend e hey
    have hcor0 : IsCorner (r.posAt s c) (gviewF (p1_sn r s) c) := by
      rcases hcab with rfl | rfl
      · rintro ⟨⟨x, hx, hxl⟩, -⟩
        have := (key x hx).1
        rw [hpos] at hxl
        linarith
      · rintro ⟨-, ⟨x, hx, hxr⟩⟩
        have := (key x hx).2
        rw [hpos] at hxr
        linarith
    have hcor := p1_corner_flip hσ _ _ hcor0
    have hne : (oth (flipX σ (r.posAt s c))
        ((gviewF (p1_sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2))).Nonempty := by
      obtain ⟨e0, he0⟩ : ∃ e0, e0 ≠ c := by
        rcases hcab with rfl | rfl
        · exact ⟨b, hab.symm⟩
        · exact ⟨a, hab⟩
      obtain ⟨e, hec, hse⟩ := p1_sees_some (r.posAt s) hsep c e0 he0
      refine ⟨_, p1_mem_oth (p1_in_view r s c e σ hec hse) ?_⟩
      intro h
      have h' := hsep e c hec
      rw [p1_flip_inj hσ h, dist_self] at h'
      norm_num at h'
    have hsp : ∀ x ∈ oth (flipX σ (r.posAt s c))
        ((gviewF (p1_sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)),
        2 ≤ dist x.1 (flipX σ (r.posAt s c)) := by
      intro x hx
      have hx1 := Finset.mem_filter.1 hx
      obtain ⟨e, -, rfl⟩ := p1_mem r s c σ hx1.1
      have hec : e ≠ c := by
        rintro rfl
        exact hx1.2 rfl
      exact p1_flip_sep hσ (hsep e c hec)
    have hV : Y + 8 < vDest (flipX σ (r.posAt s c))
        ((gviewF (p1_sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)) 1 := by
      have h := p1_vdest _ _ hne hsp
      rw [EntryRule.er_fl1] at h
      have h2 : r.posAt s c 1 = Y := by rw [hpos, hY]
      linarith
    rcases hcol with hc | hc
    · rw [hc]
      have hB := p1_b_off (flipX σ (r.posAt s c)) cOff
        ((gviewF (p1_sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)) (Or.inl rfl) hT
      rcases p1_sel_end _ _ hcor with h | h | h | ⟨hpv, hab', h⟩
      · left
        rw [p1_gstay hσ (hB.trans h)]
        exact ⟨Or.inl rfl, rfl, hpos⟩
      · left
        rw [p1_gstay hσ (hB.trans h)]
        exact ⟨Or.inr rfl, rfl, hpos⟩
      · right; left
        obtain ⟨m1, m2⟩ := p1_gmove (hB.trans h)
        exact ⟨m1, hpos, by rw [m2]; exact hV⟩
      · right; left
        obtain ⟨m1, m2⟩ := p1_gmove (hB.trans h)
        refine ⟨m1, hpos, ?_⟩
        rw [m2]
        obtain ⟨x, hx⟩ := id hab'
        have hxO := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
        obtain ⟨e, -, rfl⟩ := p1_mem r s c σ hxO
        have hce : colAt r s e = cPivot := hpv (flipX σ (r.posAt s e), colAt r s e) hx
        obtain ⟨-, -, h8⟩ := p1_piv hG e (by rw [hce]; decide)
        have hle : flipX σ (r.posAt s e) 1 ≤ aboveY (flipX σ (r.posAt s c))
            ((gviewF (p1_sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)) := by
          unfold aboveY
          rw [dite_eq_left hab']
          exact Finset.le_sup' (fun x : P × Col => x.1 1) hx
        rw [EntryRule.er_fl1] at hle
        show Y + 8 < aboveY _ _
        linarith
    · rw [hc]
      have hB := p1_b_cand (flipX σ (r.posAt s c))
        ((gviewF (p1_sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2))
      rcases p1_cand (flipX σ (r.posAt s c))
          ((gviewF (p1_sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)) with h | h
      · right; left
        obtain ⟨m1, m2⟩ := p1_gmove (hB.trans h)
        exact ⟨m1, hpos, by rw [m2]; exact hV⟩
      · left
        rw [p1_gstay hσ (hB.trans h)]
        exact ⟨Or.inr rfl, rfl, hpos⟩
  · -- `vertical move`: it has arrived
    have hp8 : Y + 8 < r.posAt s c 1 := by
      rcases hmv with ⟨y, hph, -⟩ | ⟨-, h⟩
      · rw [hidle] at hph; cases hph
      · exact h
    right; right
    rw [hcol]
    obtain ⟨m1, m2⟩ := p1_gmove (p1_b_vmove (flipX σ (r.posAt s c))
      ((gviewF (p1_sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)))
    refine ⟨Or.inl m1, hp8, ?_⟩
    rw [m2, p1_hd1, EntryRule.er_fl1]
  · -- `horizontal move`, `horizontal alignment move`, `pivot`
    right; right
    rcases hcol with hc | hc | hc <;> rw [hc]
    · obtain ⟨h1, h2⟩ := p1_hmove (flipX σ (r.posAt s c))
        ((gviewF (p1_sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2))
      refine ⟨by rw [p1_g1, p1_b_hmove]; exact h1, hpos, ?_⟩
      rw [p1_g2, p1_b_hmove]
      rw [EntryRule.er_fl1] at h2
      exact h2
    · obtain ⟨m1, m2⟩ := p1_gmove (p1_b_amove (flipX σ (r.posAt s c))
        ((gviewF (p1_sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)))
      refine ⟨Or.inr (Or.inr m1), hpos, ?_⟩
      rw [m2, EntryRule.er_fl1]
    · rcases p1_pivot (flipX σ (r.posAt s c))
          ((gviewF (p1_sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)) hT with h | h
      · obtain ⟨m1, m2⟩ := p1_gmove ((p1_b_pivot _ _).trans h)
        refine ⟨Or.inl m1, hpos, ?_⟩
        rw [m2, EntryRule.er_fl1]
      · obtain ⟨m1, m2⟩ := p1_gmove ((p1_b_pivot _ _).trans h)
        refine ⟨Or.inr (Or.inr m1), hpos, ?_⟩
        rw [m2, EntryRule.er_fl1]

/-! Engine steps. -/


theorem p1_keep {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} {l : Fin k}
    (hcol : colAt r (t + 1) l = colAt r t l) (hpos : r.posAt (t + 1) l = r.posAt t l)
    (hmv : ∀ y : P, (r.state (t + 1)).phase l = .moving y ↔ (r.state t).phase l = .moving y)
    (h : (l ≠ a → l ≠ b → NE inst r Y t l) ∧ (l = a ∨ l = b → EN inst r Y t l)) :
    (l ≠ a → l ≠ b → NE inst r Y (t + 1) l) ∧ (l = a ∨ l = b → EN inst r Y (t + 1) l) := by
  refine ⟨fun h1 h2 => ?_, fun h3 => ?_⟩
  · obtain ⟨c1, c2, c3, c4⟩ := h.1 h1 h2
    exact ⟨by rw [hcol]; exact c1, by rw [hpos]; exact c2, by rw [hcol]; exact c3,
      fun y hy => c4 y ((hmv y).1 hy)⟩
  · rcases h.2 h3 with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3⟩
    · exact Or.inl ⟨by rw [hcol]; exact c1, by rw [hpos]; exact c2, fun y hy => c3 y ((hmv y).1 hy)⟩
    · refine Or.inr (Or.inl ⟨by rw [hcol]; exact c1, by rw [hpos]; exact c2,
        by rw [hpos]; exact c3, ?_⟩)
      rcases c4 with ⟨y, hy, hy8⟩ | ⟨hn, h8⟩
      · exact Or.inl ⟨y, (hmv y).2 hy, hy8⟩
      · exact Or.inr ⟨fun y hy => hn y ((hmv y).1 hy), by rw [hpos]; exact h8⟩
    · exact Or.inr (Or.inr ⟨by rw [hcol]; exact c1, by rw [hpos]; exact c2,
        fun y hy => c3 y ((hmv y).1 hy)⟩)

theorem p1_prog {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} {l : Fin k} {y q : P}
    (hcol : colAt r (t + 1) l = colAt r t l) (hpos : r.posAt (t + 1) l = q)
    (hq : q ∈ segment ℝ (r.posAt t l) y) (hy : (r.state t).phase l = .moving y)
    (hp : (r.state (t + 1)).phase l = (r.state t).phase l)
    (h : (l ≠ a → l ≠ b → NE inst r Y t l) ∧ (l = a ∨ l = b → EN inst r Y t l)) :
    (l ≠ a → l ≠ b → NE inst r Y (t + 1) l) ∧ (l = a ∨ l = b → EN inst r Y (t + 1) l) := by
  have hmv : ∀ y' : P, (r.state (t + 1)).phase l = .moving y' →
      (r.state t).phase l = .moving y' := fun y' h' => by rw [← hp]; exact h'
  refine ⟨fun h1 h2 => ?_, fun h3 => ?_⟩
  · obtain ⟨c1, c2, c3, c4⟩ := h.1 h1 h2
    have hys := c4 y hy
    rw [c2, hys] at hq
    exact ⟨by rw [hcol]; exact c1, by rw [hpos]; exact p1_seg_same hq, by rw [hcol]; exact c3,
      fun y' h' => c4 y' (hmv y' h')⟩
  · rcases h.2 h3 with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3⟩
    · have hys := c3 y hy
      rw [c2, hys] at hq
      exact Or.inl ⟨by rw [hcol]; exact c1, by rw [hpos]; exact p1_seg_same hq,
        fun y' h' => c3 y' (hmv y' h')⟩
    · have hy8 : Y + 8 < y 1 := by
        rcases c4 with ⟨y', hy', h8⟩ | ⟨hn, -⟩
        · rw [hy] at hy'
          injection hy' with e
          rw [e]; exact h8
        · exact absurd hy (hn y)
      have hmin := p1_seg1 hq
      refine Or.inr (Or.inl ⟨by rw [hcol]; exact c1, ?_, ?_, Or.inl ⟨y, by rw [hp]; exact hy, hy8⟩⟩)
      · rw [hpos]
        exact le_trans (le_min c2 (by linarith)) hmin
      · intro hq1
        rw [hpos] at hq1 ⊢
        have he := p1_seg_low hq c2 (by linarith) hq1
        rw [he] at hq1 ⊢
        exact c3 hq1
    · have hmin := p1_seg1 hq
      have h8 := c3 y hy
      exact Or.inr (Or.inr ⟨by rw [hcol]; exact c1,
        by rw [hpos]; exact lt_of_lt_of_le (lt_min c2 h8) hmin, fun y' h' => c3 y' (hmv y' h')⟩)

theorem p1_arr {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} {l : Fin k} {y : P}
    (hcol : colAt r (t + 1) l = colAt r t l) (hpos : r.posAt (t + 1) l = y)
    (hy : (r.state t).phase l = .moving y) (hp : (r.state (t + 1)).phase l = .idle)
    (h : (l ≠ a → l ≠ b → NE inst r Y t l) ∧ (l = a ∨ l = b → EN inst r Y t l)) :
    (l ≠ a → l ≠ b → NE inst r Y (t + 1) l) ∧ (l = a ∨ l = b → EN inst r Y (t + 1) l) := by
  have hnm : ∀ y' : P, (r.state (t + 1)).phase l ≠ .moving y' := fun y' h' => by
    rw [hp] at h'; cases h'
  refine ⟨fun h1 h2 => ?_, fun h3 => ?_⟩
  · obtain ⟨c1, -, c3, c4⟩ := h.1 h1 h2
    exact ⟨by rw [hcol]; exact c1, by rw [hpos]; exact c4 y hy, by rw [hcol]; exact c3,
      fun y' h' => absurd h' (hnm y')⟩
  · rcases h.2 h3 with ⟨c1, -, c3⟩ | ⟨c1, -, -, c4⟩ | ⟨c1, -, c3⟩
    · exact Or.inl ⟨by rw [hcol]; exact c1, by rw [hpos]; exact c3 y hy,
        fun y' h' => absurd h' (hnm y')⟩
    · have hy8 : Y + 8 < y 1 := by
        rcases c4 with ⟨y', hy', h8⟩ | ⟨hn, -⟩
        · rw [hy] at hy'
          injection hy' with e
          rw [e]; exact h8
        · exact absurd hy (hn y)
      refine Or.inr (Or.inl ⟨by rw [hcol]; exact c1, by rw [hpos]; linarith, fun h' => ?_,
        Or.inr ⟨hnm, by rw [hpos]; exact hy8⟩⟩)
      rw [hpos] at h'
      exfalso
      linarith
    · exact Or.inr (Or.inr ⟨by rw [hcol]; exact c1, by rw [hpos]; exact c3 y hy,
        fun y' h' => absurd h' (hnm y')⟩)


/-- **P1 with the non-entry clause** (`PivotsS1Inv.iv_step`, separation on the prefix, the
non-entry of the robots other than the ends read from `NoEntryRule r {a, b} t`, piece P2). -/
theorem g_step_s1_of {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b)
    (t : ℕ) (hG : ∀ s ≤ t, G inst r Y a b s) (hnr : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hsep : ∀ s ≤ t, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    (hno : NoEntryRule r {a, b} t) :
    G inst r Y a b (t + 1) := by
  obtain ⟨htop, hab, ha, hb, hend⟩ := hS
  intro l
  have hGt := hG t le_rfl
  have hc := p1_cases (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) l
  rw [← p1_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a', cf, hph', hc⟩ | ⟨y, q, hy', hq, hc, hp⟩ |
      ⟨hev, y, hy', hc, hp⟩
  · have hcol : colAt r (t + 1) l = colAt r t l := by
      show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; rfl
    have hpos : r.posAt (t + 1) l = r.posAt t l := by
      show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; rfl
    exact p1_keep hcol hpos (fun y => by rw [hp]) (hGt l)
  · have hcol : colAt r (t + 1) l = colAt r t l := by
      show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; rfl
    have hpos : r.posAt (t + 1) l = r.posAt t l := by
      show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; rfl
    refine p1_keep hcol hpos (fun y => ?_) (hGt l)
    rw [hp, hidle]
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · obtain ⟨hposcf, σ, hσ, hcol', hph''⟩ := Bridge.compute_gRule inst r d hadm t l a' cf hev hph'
    obtain ⟨s, hst, hevs, hidles, -, hcf, hcolst⟩ := EntryLook.el_inv r t l a' cf hph'
    subst hcf
    have hGs := hG s hst.le
    have hnrs := hnr s hst.le
    have hcol : colAt r (t + 1) l = (p1_gR r s σ l).1 := hcol'
    have hpos : r.posAt (t + 1) l = r.posAt s l := by
      show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]
      exact hposcf.symm
    have hph : (r.state (t + 1)).phase l = .moving (p1_gR r s σ l).2 := hph''
    refine ⟨fun hla hlb => ?_, fun hcab => ?_⟩
    · obtain ⟨r1, r2, r3⟩ := p1_rule_ne inst r Y htop a b ha hb t s hst.le hGs hnrs
        (hsep s hst.le) hno l hla hlb hevs hidles σ hσ
      obtain ⟨-, hpl, -, -⟩ := (hGs l).1 hla hlb
      refine ⟨by rw [hcol]; exact r1, by rw [hpos, hpl], fun h' => by rw [hcol]; exact r3 h',
        fun y' h' => ?_⟩
      rw [hph] at h'
      injection h' with e
      rw [← e, r2, hpl]
    · have hYl : inst.start l 1 = Y := by
        rcases hcab with rfl | rfl
        · exact ha
        · exact hb
      rcases p1_rule_en inst r Y htop a b hab ha hb hend s hGs hnrs (hsep s hst.le) l hcab
          hidles σ hσ with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
      · refine Or.inl ⟨by rw [hcol]; exact r1, by rw [hpos, r3], fun y' h' => ?_⟩
        rw [hph] at h'
        injection h' with e
        rw [← e, r2, r3]
      · refine Or.inr (Or.inl ⟨by rw [hcol]; exact r1, by rw [hpos, r2, hYl], fun _ => by
          rw [hpos, r2], Or.inl ⟨_, hph, r3⟩⟩)
      · refine Or.inr (Or.inr ⟨by rw [hcol]; exact r1, by rw [hpos]; exact r2, fun y' h' => ?_⟩)
        rw [hph] at h'
        injection h' with e
        rw [← e]
        linarith
  · have hcol : colAt r (t + 1) l = colAt r t l := by
      show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; try rfl
    have hpos : r.posAt (t + 1) l = q := by
      show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; try rfl
    exact p1_prog hcol hpos hq hy' hp (hGt l)
  · have hcol : colAt r (t + 1) l = colAt r t l := by
      show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; try rfl
    have hpos : r.posAt (t + 1) l = y := by
      show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; try rfl
    exact p1_arr hcol hpos hy' hp (hGt l)


/-- **P1**: one step of the S1 pre-ready clause, with prefix separation and P2 non-entry. -/
theorem g_step_s1 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b)
    (t : ℕ) (hG : ∀ s ≤ t, G inst r Y a b s) (hnr : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hsep : ∀ s ≤ t, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    (hno : NoEntryRule r {a, b} t) :
    G inst r Y a b (t + 1) := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  exact g_step_s1_of inst r d hadm Y a b hS t hG hnr hsep hno

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS1Step
