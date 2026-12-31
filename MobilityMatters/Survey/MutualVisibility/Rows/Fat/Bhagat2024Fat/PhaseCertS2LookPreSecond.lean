module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Shared.OsSegUp
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Step
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS1B4Seen

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS2LookPreSecond (piece of #3820)

**Second-pivot branch.** A pre-ready idle *Look* of an `off` robot `j ∈ {i, b}` whose rule is
branch 4 of `selectRule` (vertical move to `aboveY`) keeps its new reservation separated from every
other one.  (The assembly excludes `j ∉ {i, b}` by `PhaseCertS2NoEntPre.noent_pre`, since the output
colour is `vertical move`.)  Hint: `j = i` should be impossible (a `pivot` above `i` forces `i`
into `qFam`); for `j = b`, the strip geometry of `PhaseCertLookS1OffSecond.os_above_avoiding`.

Common hypotheses (those of `PhaseCertS2LookPre.look_pre_off` / `look_pre_lead`): an admitted run
from a legal start of case S2 (`i` the unique robot of the topmost start line), the second pivot
`b ≠ i` chosen by the run as the robot with the first entering idle *Look* among the robots other
than `i` (`hfirst`), the prefix certificate up to `t` (`hP`) and `t` before the first ready time
(`hpre`).  Usable sorry-free facts (import closure `PhaseCertS2Step` = 58 files, so a leaf
importing only it and small leaves stays within 60): `S2Pre` on the prefix (`PostQ` is excluded
by `readyS1_of_readyW`), `PhaseCertS2Step.s2_q_all` (the prefix invariant `SQ`),
`PhaseCertS2Step.s2_notwo`, `Entrants r {i, b} t` from `hP`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 case S2 before the first ready time (S2 *Look* pieces) | `second_pre` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2LookPreSecond

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

private theorem sp_dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem sp_seg_up {a z : P} {h : ℝ} (hh : 0 ≤ h)
    (hz : z ∈ segment ℝ a !₂[a 0, a 1 + h]) :
    z 0 = a 0 ∧ a 1 ≤ z 1 ∧ (z 1 = a 1 → z = a) := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.OsSegUp.seg_up hh hz

private theorem sp_snap {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (l : Fin k) (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state (t + 1)).phase l = .looked adv cf) :
    cf = fun j => (r.posAt t j, colAt r t j) := by
  rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
    ⟨-, hp⟩ | ⟨-, -, -, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · rw [hph, hidle] at hp; cases hp
  · rw [hph] at hp
    cases hp
    rfl
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

private theorem sp_pre_of_phaseQ {k : ℕ} {inst : PlaneInstance k}
    {r : Stmts.Run bhagatProg k inst} {i b : Fin k} {t : ℕ}
    (hP : ∀ s ≤ t, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s)
    (hnr : ∀ s ≤ t, ¬ ReadyS1 r s) :
    ∀ s ≤ t, S2Pre inst r i b s := by
  intro s hs
  rcases (hP s hs).2.2 with ⟨h, -⟩ | ⟨x, y, t₁, -, h₁, -, hW⟩
  · exact h
  · exact absurd (readyS1_of_readyW r x y t₁ (hW t₁ le_rfl h₁).1) (hnr t₁ (h₁.trans hs))

private theorem sp_b_off_implies_i_qfam {k : ℕ} (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (i b : Fin k) (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (hbi : b ≠ i)
    (t : ℕ) (hsep : ∀ s ≤ t, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    (hpre : ∀ s ≤ t, S2Pre inst r i b s) (hnr : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hQ : ∀ s ≤ t, PhaseCertS2Step.SQ inst r i b s) :
    ∀ s ≤ t, colAt r s b ≠ cOff → colAt r s i ∈ qFam := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs hbn
    cases s with
    | zero => exact absurd (col_zero inst r d hadm b) hbn
    | succ n =>
      have hnt : n ≤ t := Nat.le_of_succ_le hs
      by_cases hn_off : colAt r n b = cOff
      · rcases PhaseCertS2Step.s2_ev inst r d hadm n b with
            ⟨hcol', -, -⟩ | ⟨m, σ, hm, -, -, hσ, hcm, -, hcol', -⟩ | ⟨hcol', -⟩ | ⟨hcol', -⟩
        · exact absurd (hcol'.trans hn_off) hbn
        · have hmt : m ≤ t := hm.le.trans hnt
          have hmb : colAt r m b = cOff := hcm.symm.trans hn_off
          have hpos_b : r.posAt m b = inst.start b :=
            ((hQ m hmt b).2.2.2.1 (Or.inr rfl) (Or.inl hmb)).1
          have hlt : r.posAt m b 1 < r.posAt m i 1 := by
            have hsi : inst.start i 1 ≤ r.posAt m i 1 := ((hQ m hmt i).2.2.2.2.2 rfl).1
            have hsb : r.posAt m b 1 = inst.start b 1 := congrArg (fun z : P => z 1) hpos_b
            linarith [htop b hbi]
          have hne := PhaseCertS2Step.s2_above_ne r m (hsep m hmt) b i σ hlt
          have hT := PhaseCertS2Step.s2_notwo htop (hQ m hmt) (hpre m hmt) (hnr m hmt) b σ
          have hb := PhaseCertS1Step.p1_b_off (flipX σ (r.posAt m b)) cOff
            ((viewAt r m b).image fun x : P × Col => (flipX σ x.1, x.2)) (Or.inl rfl) hT
          rw [hcol', PhaseCertS1Step.p1_g1, hmb, hb] at hbn
          rcases PhaseCertS2Step.s2_sel (flipX σ (r.posAt m b))
              ((viewAt r m b).image fun x : P × Col => (flipX σ x.1, x.2)) with
            h1 | ⟨h1, hmk⟩ | ⟨h1, -⟩ | ⟨-, hpv, -⟩
          · rw [h1] at hbn; exact absurd rfl hbn
          · exfalso
            rcases hmk with hmk | ⟨x, hx, hxc⟩
            · exact hne.ne_empty hmk
            · have hx1 := Finset.mem_filter.1 hx
              have hx0 := Finset.mem_filter.1 hx1.1
              obtain ⟨e, -, rfl⟩ := PhaseCertS1Step.p1_mem r m b σ hx0.1
              have he1 : r.posAt m e 1 = r.posAt m b 1 := by
                have h' : flipX σ (r.posAt m e) 1 = flipX σ (r.posAt m b) 1 := hx1.2
                rwa [EntryRule.er_fl1, EntryRule.er_fl1] at h'
              have hei : e ≠ i := by rintro rfl; linarith
              have hK := (hQ m hmt e).2.2.2.2.1 hei
              rcases hxc with hxc | hxc
              · exact hK.1 hxc
              · exact hK.2 hxc
          · exact absurd h1 hne.ne_empty
          · obtain ⟨x, hx⟩ := hne
            have hxp : x.2 = cPivot := hpv x hx
            have hx0 := Finset.mem_filter.1 (Finset.mem_filter.1 hx).1
            obtain ⟨e, hev', rfl⟩ := PhaseCertS1Step.p1_mem r m b σ hx0.1
            have heb : e ≠ b := by rintro rfl; exact hx0.2 rfl
            have hxp' : colAt r m e = cPivot := hxp
            have hei : e = i := by
              by_contra hne_i
              rcases (hpre m hmt e hne_i heb).1 with hc | hc <;> rw [hc] at hxp'
              · exact absurd hxp' (by decide)
              · exact absurd hxp' (by decide)
            rw [hei] at hxp'
            have hq : colAt r m i ∈ qFam := by rw [hxp']; decide
            exact q_stay inst r d hadm m i hq (n + 1) (by omega)
        · exact absurd (hcol'.trans hn_off) hbn
        · exact absurd (hcol'.trans hn_off) hbn
      · have ih_n := ih n (Nat.lt_succ_self n) hnt hn_off
        exact q_stay inst r d hadm n i ih_n (n + 1) (Nat.le_succ n)

def pivMoveC : Finset Col := {cVmove, cHmove, cAmove, cPivot}

private theorem sp_b_stays_off {k : ℕ} (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (i b : Fin k) (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (_hbi : b ≠ i)
    (t : ℕ) (hpre : ∀ s ≤ t, S2Pre inst r i b s) (hnr : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hQ : ∀ s ≤ t, PhaseCertS2Step.SQ inst r i b s) :
    ∀ s ≤ t, colAt r s b ∈ pivMoveC → colAt r t b ∈ pivMoveC := by
  intro s hs hsm
  have hkeep : ∀ u, s ≤ u → u ≤ t → colAt r u b ∈ pivMoveC := by
    intro u hsu hut
    induction u, hsu using Nat.le_induction with
    | base => exact hsm
    | succ u hsu' ih =>
      have hut' : u ≤ t := Nat.le_of_succ_le hut
      have ih' := ih hut'
      rcases PhaseCertS2Step.s2_ev inst r d hadm u b with
          ⟨hcol', -, -⟩ | ⟨m, σ, hm, -, -, hσ, hcm, -, hcol', -⟩ | ⟨hcol', -⟩ | ⟨hcol', -⟩
      · rw [hcol']; exact ih'
      · have hmt : m ≤ t := hm.le.trans hut'
        have hmb : colAt r m b ∈ pivMoveC := by rw [← hcm]; exact ih'
        have hT := PhaseCertS2Step.s2_notwo htop (hQ m hmt) (hpre m hmt) (hnr m hmt) b σ
        rw [hcol', PhaseCertS1Step.p1_g1]
        have hc : colAt r m b = cVmove ∨ colAt r m b = cHmove ∨ colAt r m b = cAmove ∨
            colAt r m b = cPivot := by
          rcases PhaseCertS2Step.s2_cases (hQ m hmt b).1 with h | h | h | h | h | h | h
          · rw [h] at hmb; exact absurd hmb (by decide)
          · rw [h] at hmb; exact absurd hmb (by decide)
          · rw [h] at hmb; exact absurd hmb (by decide)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        rcases hc with hc | hc | hc | hc
        · rw [hc, PhaseCertS1Step.p1_b_vmove]; simp [pivMoveC]
        · rw [hc, PhaseCertS1Step.p1_b_hmove]
          rcases (PhaseCertS1Step.p1_hmove _ _).1 with h1 | h1 | h1 <;> rw [h1] <;> simp [pivMoveC]
        · rw [hc, PhaseCertS1Step.p1_b_amove]; simp [pivMoveC]
        · rw [hc, PhaseCertS1Step.p1_b_pivot]
          rcases PhaseCertS1Step.p1_pivot _ _ hT with h1 | h1 <;> rw [h1] <;> simp [pivMoveC]
      · rw [hcol']; exact ih'
      · rw [hcol']; exact ih'
  exact hkeep t hs le_rfl

private theorem sp_i_sees_b {k : ℕ} (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (i b : Fin k) (_hbi : b ≠ i)
    (htop_b : inst.start b 1 < inst.start i 1) (m : ℕ)
    (hsep : ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt m x) (r.posAt m y))
    (hpb : r.posAt m b = inst.start b)
    (hhi : inst.start i 1 + 8 < r.posAt m i 1)
    (hbw : ∀ w, w ≠ i → r.posAt m w 1 ≤ inst.start b 1) :
    SeesFatBoundary (r.posAt m) i b := by
  set p : P := !₂[r.posAt m i 0, r.posAt m i 1 + 1]
  set q : P := !₂[r.posAt m b 0, r.posAt m b 1 + 1]
  have hp_sp : p ∈ Metric.sphere (r.posAt m i) 1 := by
    rw [Metric.mem_sphere]
    have h2 : dist p (r.posAt m i) ^ 2 = 1 := by
      rw [sp_dsq]; simp [p]
    nlinarith [dist_nonneg (x := p) (y := r.posAt m i)]
  have hq_sp : q ∈ Metric.sphere (r.posAt m b) 1 := by
    rw [Metric.mem_sphere]
    have h2 : dist q (r.posAt m b) ^ 2 = 1 := by
      rw [sp_dsq]; simp [q]
    nlinarith [dist_nonneg (x := q) (y := r.posAt m b)]
  refine ⟨p, hp_sp, q, hq_sp, fun w hwi hwb => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz_seg, hz_ball⟩
  rw [Metric.mem_closedBall] at hz_ball
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz_seg
  have hq1 : q 1 = inst.start b 1 + 1 := by simp [q, hpb]
  have hp1 : p 1 = r.posAt m i 1 + 1 := by simp [p]
  have hlt : q 1 < p 1 := by linarith
  have hz1_seg : (α • p + β • q) 1 = α * p 1 + β * q 1 := by simp
  have hz1_ball : (α • p + β • q) 1 ≤ r.posAt m w 1 + 1 := by
    have h1 := sp_dsq (α • p + β • q) (r.posAt m w)
    have h2 : dist (α • p + β • q) (r.posAt m w) ^ 2 ≤ 1 := by
      nlinarith [dist_nonneg (x := α • p + β • q) (y := r.posAt m w)]
    nlinarith [sq_nonneg ((α • p + β • q) 0 - r.posAt m w 0)]
  have hw1 : r.posAt m w 1 + 1 ≤ q 1 := by linarith [hbw w hwi]
  have hα0 : α = 0 := by
    by_contra hne
    have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hne)
    have : q 1 < α * p 1 + β * q 1 := by
      have : q 1 = α * q 1 + β * q 1 := by linear_combination q 1 * hαβ.symm
      nlinarith [mul_pos hαp (sub_pos.2 hlt)]
    linarith
  have hβ1 : β = 1 := by linarith
  subst hα0; subst hβ1
  simp only [zero_smul, one_smul, zero_add] at hz_ball
  have hq_sq : (q 0 - r.posAt m w 0) ^ 2 + (q 1 - r.posAt m w 1) ^ 2 ≤ 1 := by
    rw [← sp_dsq]
    nlinarith [dist_nonneg (x := q) (y := r.posAt m w)]
  have hq_ge : 1 ≤ q 1 - r.posAt m w 1 := by linarith
  have hq0_eq : q 0 = r.posAt m w 0 := by
    have : (q 0 - r.posAt m w 0) ^ 2 ≤ 0 := by nlinarith
    have : q 0 - r.posAt m w 0 = 0 := by nlinarith [sq_nonneg (q 0 - r.posAt m w 0)]
    linarith
  have hq1_eq : q 1 = r.posAt m w 1 + 1 := by linarith
  have hq1_def : q 1 = r.posAt m b 1 + 1 := by simp [q]
  have hwb_eq : r.posAt m w = r.posAt m b :=
    PhaseCertS1Step.p1_pt_eq (by simp only [q] at hq0_eq; exact hq0_eq.symm) (by linarith)
  have hsep_wb := hsep w b hwb
  rw [hwb_eq, dist_self] at hsep_wb
  norm_num at hsep_wb

private theorem sp_hdest_far {k : ℕ} (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (i b : Fin k) (hbi : b ≠ i) (m : ℕ)
    (hsep : ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt m x) (r.posAt m y))
    (hsees : SeesFatBoundary (r.posAt m) i b)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    8 * dist (r.posAt m i) (r.posAt m b) ≤
      |(gRule σ (r.posAt m i) cVmove (viewAt r m i)).2 0 - r.posAt m i 0| := by
  set p := flipX σ (r.posAt m i)
  set O := (viewAt r m i).image (fun x : P × Col => (flipX σ x.1, x.2))
  have hmem_v : (r.posAt m b, colAt r m b) ∈ viewAt r m i :=
    (Finset.mem_filter.1 (view_oth r m i b hbi hsees (hsep b i hbi))).1
  have hmem_O : (flipX σ (r.posAt m b), colAt r m b) ∈ O :=
    Finset.mem_image.2 ⟨(r.posAt m b, colAt r m b), hmem_v, rfl⟩
  have hmem_oth : (flipX σ (r.posAt m b), colAt r m b) ∈ oth p O := by
    refine Finset.mem_filter.2 ⟨hmem_O, ?_⟩
    intro heq
    have h2 := hsep b i hbi
    rw [PhaseCertS1Step.p1_flip_inj hσ heq, dist_self] at h2
    norm_num at h2
  have hcard : (1 : ℝ) ≤ ((oth p O).card : ℝ) := by
    have : 1 ≤ (oth p O).card := Finset.card_pos.2 ⟨_, hmem_oth⟩
    exact_mod_cast this
  have hfar : dist (r.posAt m i) (r.posAt m b) ≤ farD p O := by
    unfold farD
    rw [dite_eq_left ⟨_, hmem_oth⟩]
    have hle := Finset.le_sup' (fun x : P × Col => dist x.1 p) hmem_oth
    have hdist : dist (flipX σ (r.posAt m b)) p = dist (r.posAt m i) (r.posAt m b) := by
      rw [dist_comm]
      have hsq1 := sp_dsq p (flipX σ (r.posAt m b))
      have hsq2 := sp_dsq (r.posAt m i) (r.posAt m b)
      have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hsq0 : (p 0 - flipX σ (r.posAt m b) 0) ^ 2 = (r.posAt m i 0 - r.posAt m b 0) ^ 2 := by
        simp only [p, EntryRule.er_fl0]
        calc (σ * r.posAt m i 0 - σ * r.posAt m b 0) ^ 2
            = (σ * σ) * (r.posAt m i 0 - r.posAt m b 0) ^ 2 := by ring
          _ = (r.posAt m i 0 - r.posAt m b 0) ^ 2 := by rw [hs, one_mul]
      have hsqy : (p 1 - flipX σ (r.posAt m b) 1) ^ 2 = (r.posAt m i 1 - r.posAt m b 1) ^ 2 := by
        simp only [p, EntryRule.er_fl1]
      nlinarith [dist_nonneg (x := p) (y := flipX σ (r.posAt m b)),
        dist_nonneg (x := r.posAt m i) (y := r.posAt m b)]
    linarith
  have hhl2 : hl2Y p O ≤ p 1 := by
    unfold hl2Y
    by_cases h : (belowS p O).Nonempty
    · rw [dite_eq_left h]
      exact Finset.sup'_le h _ (fun z hz => (Finset.mem_filter.1 hz).2.le)
    · rw [dite_eq_right h]
  have hceil : farD p O ≤ (⌈farD p O + (p 1 - hl2Y p O)⌉₊ : ℝ) := by
    have h1 : farD p O ≤ farD p O + (p 1 - hl2Y p O) := by linarith
    exact h1.trans (Nat.le_ceil _)
  have hfar_nn : 0 ≤ farD p O := le_trans dist_nonneg hfar
  have hmul : 8 * dist (r.posAt m i) (r.posAt m b) ≤
      8 * ((oth p O).card : ℝ) * (⌈farD p O + (p 1 - hl2Y p O)⌉₊ : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 8),
      mul_le_mul_of_nonneg_left (hfar.trans hceil) (by linarith : (0 : ℝ) ≤ 8 * ((oth p O).card : ℝ))]
  have hgr : (gRule σ (r.posAt m i) cVmove (viewAt r m i)).2 = flipX σ (hDest p O) := by
    unfold gRule
    dsimp only
    rw [PhaseCertS1Step.p1_b_vmove]
  rw [hgr]
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hdx : |flipX σ (hDest p O) 0 - r.posAt m i 0| = |hDest p O 0 - p 0| := by
    have h1 : flipX σ (hDest p O) 0 - r.posAt m i 0 = σ * (hDest p O 0 - p 0) := by
      simp only [EntryRule.er_fl0, p]
      linear_combination (r.posAt m i 0) * hσ2
    rw [h1, abs_mul]
    have habs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [habs, one_mul]
  rw [hdx]
  have hhd : hDest p O 0 - p 0 =
      hSide p O * (8 * ((oth p O).card : ℝ) * (⌈farD p O + (p 1 - hl2Y p O)⌉₊ : ℝ)) := by
    unfold hDest
    simp
  rw [hhd, abs_mul]
  have hside : |hSide p O| = 1 := by
    unfold hSide
    split_ifs <;> norm_num
  rw [hside, one_mul, abs_of_nonneg (by linarith [dist_nonneg (x := r.posAt m i) (y := r.posAt m b)])]
  exact hmul

private theorem sp_i_far_x {k : ℕ} (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (i b : Fin k) (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (hbi : b ≠ i)
    (t : ℕ) (hsep : ∀ s ≤ t, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    (hpre : ∀ s ≤ t, S2Pre inst r i b s) (hnr : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hQ : ∀ s ≤ t, PhaseCertS2Step.SQ inst r i b s)
    (hb_off : ∀ s ≤ t, colAt r s b = cOff)
    (hbw : ∀ w, w ≠ i → inst.start w 1 ≤ inst.start b 1) :
    ∀ s ≤ t, colAt r s i ∈ ({cHmove, cAmove, cPivot} : Finset Col) →
      (∃ y : P, (r.state s).phase i = .moving y ∧ 2 < |y 0 - inst.start b 0|) ∨
      ((∀ y : P, (r.state s).phase i ≠ .moving y) ∧ 2 < |r.posAt s i 0 - inst.start b 0|) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs hcol
    cases s with
    | zero =>
      rw [col_zero inst r d hadm i] at hcol
      exact absurd hcol (by decide)
    | succ n =>
      have hnt : n ≤ t := Nat.le_of_succ_le hs
      rcases PhaseCertS2Step.s2_ev inst r d hadm n i with
          ⟨hcol', hpos', hmv⟩ | ⟨m, σ, hm, -, hidle, hσ, hcm, hpos', hcol', hph'⟩ |
          ⟨hcol', y, hy, hy', -⟩ | ⟨hcol', y, hy, hidle, hpos'⟩
      · rw [hcol'] at hcol
        rcases ih n (Nat.lt_succ_self n) hnt hcol with ⟨y, hy, h2⟩ | ⟨hnm, h2⟩
        · exact Or.inl ⟨y, (hmv y).2 hy, h2⟩
        · exact Or.inr ⟨fun y hy => hnm y ((hmv y).1 hy), by rw [hpos']; exact h2⟩
      · have hmt : m ≤ t := hm.le.trans hnt
        have hT := PhaseCertS2Step.s2_notwo htop (hQ m hmt) (hpre m hmt) (hnr m hmt) i σ
        have hnm : ∀ y : P, (r.state m).phase i ≠ .moving y := fun y h => by
          rw [hidle] at h; cases h
        have hc1 := (hQ m hmt i).1
        rw [hcol'] at hcol
        rcases PhaseCertS2Step.s2_cases hc1 with hc | hc | hc | hc | hc | hc | hc
        · exfalso
          obtain ⟨hlo, -⟩ := PhaseCertS2Step.s2_low htop hbi (hQ m hmt) (hpre m hmt)
            (hsep m hmt) i σ hσ hT (Or.inl hc)
          rcases hlo with ⟨e, -⟩ | ⟨e, -⟩
          · rcases e with e | e | e <;> rw [e] at hcol <;> exact absurd hcol (by decide)
          · rw [e] at hcol; exact absurd hcol (by decide)
        · exfalso
          obtain ⟨hlo, -⟩ := PhaseCertS2Step.s2_low htop hbi (hQ m hmt) (hpre m hmt)
            (hsep m hmt) i σ hσ hT (Or.inr (Or.inl hc))
          rcases hlo with ⟨e, -⟩ | ⟨e, -⟩
          · rcases e with e | e | e <;> rw [e] at hcol <;> exact absurd hcol (by decide)
          · rw [e] at hcol; exact absurd hcol (by decide)
        · exfalso
          obtain ⟨hlo, -⟩ := PhaseCertS2Step.s2_low htop hbi (hQ m hmt) (hpre m hmt)
            (hsep m hmt) i σ hσ hT (Or.inr (Or.inr hc))
          rcases hlo with ⟨e, -⟩ | ⟨e, -⟩
          · rcases e with e | e | e <;> rw [e] at hcol <;> exact absurd hcol (by decide)
          · rw [e] at hcol; exact absurd hcol (by decide)
        · -- `cVmove`: horizontal move `hDest`
          left
          rw [hc] at hph'
          refine ⟨_, hph', ?_⟩
          have hpb : r.posAt m b = inst.start b :=
            ((hQ m hmt b).2.2.2.1 (Or.inr rfl) (Or.inl (hb_off m hmt))).1
          have hhi : inst.start i 1 + 8 < r.posAt m i 1 := ((hQ m hmt i).2.2.1 hc).2 hnm
          have hbw_m : ∀ w, w ≠ i → r.posAt m w 1 ≤ inst.start b 1 := by
            intro w hwi
            by_cases hwb : w = b
            · rw [hwb, hpb]
            · rw [(hpre m hmt w hwi hwb).2.1]
              exact hbw w hwi
          have hsees := sp_i_sees_b inst r i b hbi (htop b hbi) m (hsep m hmt) hpb hhi hbw_m
          have hfar := sp_hdest_far inst r i b hbi m (hsep m hmt) hsees σ hσ
          set y1 := (gRule σ (r.posAt m i) cVmove (viewAt r m i)).2
          have htri : |y1 0 - r.posAt m i 0| - |r.posAt m i 0 - inst.start b 0| ≤
              |y1 0 - inst.start b 0| := by
            have := abs_sub_le (y1 0) (inst.start b 0) (r.posAt m i 0)
            rw [abs_sub_comm (inst.start b 0) (r.posAt m i 0)] at this
            linarith
          have hdist_ge : |r.posAt m i 0 - inst.start b 0| ≤ dist (r.posAt m i) (r.posAt m b) := by
            rw [← hpb]
            have h2 := sp_dsq (r.posAt m i) (r.posAt m b)
            have hsq0 : (r.posAt m i 0 - r.posAt m b 0) ^ 2 ≤ dist (r.posAt m i) (r.posAt m b) ^ 2 := by
              nlinarith [sq_nonneg (r.posAt m i 1 - r.posAt m b 1)]
            exact abs_le.2 (abs_le_of_sq_le_sq' hsq0 dist_nonneg)
          have hdist_y : 8 < dist (r.posAt m i) (r.posAt m b) := by
            have h2 := sp_dsq (r.posAt m i) (r.posAt m b)
            have hdiff : 8 < r.posAt m i 1 - r.posAt m b 1 := by rw [hpb]; linarith [htop b hbi]
            nlinarith [dist_nonneg (x := r.posAt m i) (y := r.posAt m b),
              sq_nonneg (r.posAt m i 0 - r.posAt m b 0)]
          linarith
        · -- `cHmove`: `hmoveRule` preserves coordinate 0
          left
          refine ⟨_, hph', ?_⟩
          have hm_in : colAt r m i ∈ ({cHmove, cAmove, cPivot} : Finset Col) := by rw [hc]; decide
          rcases ih m (Nat.lt_trans hm (Nat.lt_succ_self n)) hmt hm_in with
              ⟨y, hy, _⟩ | ⟨-, h2⟩
          · exact absurd hy (hnm y)
          · have hx0 : (gRule σ (r.posAt m i) (colAt r m i) (viewAt r m i)).2 0 = r.posAt m i 0 := by
              unfold gRule
              dsimp only
              rw [hc, PhaseCertS1Step.p1_b_hmove]
              have h_hm : (hmoveRule (flipX σ (r.posAt m i))
                  ((viewAt r m i).image fun x : P × Col => (flipX σ x.1, x.2))).2 0 =
                  (flipX σ (r.posAt m i)) 0 := by
                unfold hmoveRule
                split_ifs <;> simp
              rw [EntryRule.er_fl0, h_hm, EntryRule.er_fl0]
              have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
              linear_combination (r.posAt m i 0) * hσ2
            rw [hx0]
            exact h2
        · -- `cAmove`: stays at `p`
          left
          refine ⟨_, hph', ?_⟩
          have hm_in : colAt r m i ∈ ({cHmove, cAmove, cPivot} : Finset Col) := by rw [hc]; decide
          rcases ih m (Nat.lt_trans hm (Nat.lt_succ_self n)) hmt hm_in with
              ⟨y, hy, _⟩ | ⟨-, h2⟩
          · exact absurd hy (hnm y)
          · have hx0 : (gRule σ (r.posAt m i) (colAt r m i) (viewAt r m i)).2 0 = r.posAt m i 0 := by
              unfold gRule
              dsimp only
              rw [hc, PhaseCertS1Step.p1_b_amove, EntryRule.er_fl0, EntryRule.er_fl0]
              have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
              linear_combination (r.posAt m i 0) * hσ2
            rw [hx0]
            exact h2
        · -- `cPivot`: stays at `p`
          left
          refine ⟨_, hph', ?_⟩
          have hm_in : colAt r m i ∈ ({cHmove, cAmove, cPivot} : Finset Col) := by rw [hc]; decide
          rcases ih m (Nat.lt_trans hm (Nat.lt_succ_self n)) hmt hm_in with
              ⟨y, hy, _⟩ | ⟨-, h2⟩
          · exact absurd hy (hnm y)
          · have hx0 : (gRule σ (r.posAt m i) (colAt r m i) (viewAt r m i)).2 0 = r.posAt m i 0 := by
              unfold gRule
              dsimp only
              rw [hc, PhaseCertS1Step.p1_b_pivot]
              rcases PhaseCertS1Step.p1_pivot _ _ hT with h1 | h1 <;> rw [h1, EntryRule.er_fl0, EntryRule.er_fl0] <;>
                · have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
                  linear_combination (r.posAt m i 0) * hσ2
            rw [hx0]
            exact h2
      · rw [hcol'] at hcol
        rcases ih n (Nat.lt_succ_self n) hnt hcol with ⟨y', hy', h2⟩ | ⟨hnm, _⟩
        · rw [hy] at hy'
          injection hy' with heq
          subst heq
          exact Or.inl ⟨y, hy', h2⟩
        · exact absurd hy (hnm y)
      · rw [hcol'] at hcol
        rcases ih n (Nat.lt_succ_self n) hnt hcol with ⟨y', hy', h2⟩ | ⟨hnm, _⟩
        · rw [hy] at hy'
          injection hy' with heq
          subst heq
          exact Or.inr ⟨fun y'' h => by simp [hidle] at h, by rw [hpos']; exact h2⟩
        · exact absurd hy (hnm y)

private theorem sp_other_tgt {k : ℕ} (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (i b : Fin k) (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (hbi : b ≠ i)
    (hfirst : ∀ m l, l ≠ i → r.ev m = .look l → (r.state m).phase l = .idle →
      colAt r m l ∉ candFam ∪ pivFam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∈ candFam ∪ pivFam →
      ∃ m' ≤ m, r.ev m' = .look b ∧ (r.state m').phase b = .idle ∧
        colAt r m' b ∉ candFam ∪ pivFam ∧ ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧
        (gRule σ' (r.posAt m' b) (colAt r m' b) (viewAt r m' b)).1 ∈ candFam ∪ pivFam)
    (t : ℕ) (hP : ∀ s ≤ t, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s)
    (hpre : ∀ s ≤ t, S2Pre inst r i b s) (hnr : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hQ : ∀ s ≤ t, PhaseCertS2Step.SQ inst r i b s)
    (hb_idle : (r.state t).phase b = .idle) (hb_off : colAt r t b = cOff) :
    ∀ l, l ≠ i → l ≠ b → tgt r t l = inst.start l := by
  have hb_all : ∀ s ≤ t, colAt r s b = cOff := by
    intro s hs
    by_contra hne
    have h1 := (hQ s hs b).1
    have h2 := (hQ s hs b).2.2.2.2.1 hbi
    have hm : colAt r s b ∈ pivMoveC := by
      rcases PhaseCertS2Step.s2_cases h1 with h | h | h | h | h | h | h
      · exact absurd h hne
      · exact absurd h h2.2
      · exact absurd h h2.1
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
    have ht_in := sp_b_stays_off inst r d hadm i b htop hbi t hpre hnr hQ s hs hm
    rw [hb_off] at ht_in
    exact absurd ht_in (by decide)
  intro l hli hlb
  cases hph : (r.state t).phase l with
  | idle =>
    unfold tgt; rw [hph]
    exact (hpre t le_rfl l hli hlb).2.1
  | moving y =>
    unfold tgt; rw [hph]
    exact (hpre t le_rfl l hli hlb).2.2 y hph
  | looked a' cf' =>
    obtain ⟨m, hm, hevm, hidlem, -, hcf', -, -⟩ :=
      snap_prefix r (fun s => Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s) t l a' cf' hP hph
    have hmt : m ≤ t := hm.le
    obtain ⟨-, -, σ', hσ', htgt'⟩ := tgt_looked inst r d hadm t l a' cf' hph
    have hcf_pos : (cf' l).1 = r.posAt m l := by rw [hcf']
    have hcf_col : (cf' l).2 = colAt r m l := by rw [hcf']
    have hview : gviewF cf' l = viewAt r m l := by rw [hcf']; rfl
    rw [htgt', hcf_pos, hcf_col, hview]
    have hpos_m : r.posAt m l = inst.start l := (hpre m hmt l hli hlb).2.1
    rcases (hpre m hmt l hli hlb).1 with hc | hc
    · by_cases hin : (gRule σ' (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∈ candFam ∪ pivFam
      · exfalso
        have hcl : colAt r m l ∉ candFam ∪ pivFam := by rw [hc]; decide
        obtain ⟨m', hm'm, hevb, hidleb, hcb_not, σ'', hσ'', hinb⟩ :=
          hfirst m l hli hevm hidlem hcl σ' hσ' hin
        have hm't : m' < t := lt_of_le_of_lt hm'm hm
        have hcb_off : colAt r m' b = cOff := hb_all m' hm't.le
        have hph_succ_eq : (r.state (m' + 1)).phase b = .looked (r.adv m') (r.state m').seen := by
          rw [PhaseCertS1Step.p1_step_state, hevb]
          simp [Assemble.PlaneEvents.EState.run, hidleb]
        have hph_succ : ∃ adv_b cf_b, (r.state (m' + 1)).phase b = .looked adv_b cf_b :=
          ⟨_, _, hph_succ_eq⟩
        have hP_idle : ∃ u ≤ t, m' + 1 ≤ u ∧
            ∀ adv_u cf_u, (r.state u).phase b ≠ .looked adv_u cf_u :=
          ⟨t, le_rfl, hm't, fun _ _ h => by rw [hb_idle] at h; cases h⟩
        classical
        let u₀ := Nat.find hP_idle
        have hu₀ := Nat.find_spec hP_idle
        have hu₀_gt : m' + 1 < u₀ := by
          rcases eq_or_lt_of_le hu₀.2.1 with h_eq | h_lt
          · obtain ⟨a0, c0, h0⟩ := hph_succ
            rw [h_eq] at h0
            exact absurd h0 (hu₀.2.2 a0 c0)
          · exact h_lt
        have hprev_looked : ∀ u, m' < u → u ≤ u₀ - 1 →
            ∃ adv_u cf_u, (r.state u).phase b = .looked adv_u cf_u := by
          intro u hmu huu
          by_contra hnot
          push Not at hnot
          have hle : u₀ ≤ u := Nat.find_min' hP_idle ⟨by omega, by omega, hnot⟩
          omega
        have hlooked_eq : ∀ u, m' + 1 ≤ u → u ≤ u₀ - 1 →
            (r.state u).phase b = .looked (r.adv m') (r.state m').seen := by
          intro u hmu huu
          induction u, hmu using Nat.le_induction with
          | base => exact hph_succ_eq
          | succ u hmu' ih =>
            have ih' := ih (by omega)
            rcases si_cases (r.state u) (r.adv u) (r.ev u) b (r.state (u + 1)) rfl with
              ⟨-, hp⟩ | ⟨-, hi, -, -⟩ | ⟨-, a1, c1, -, -, hph_mv⟩ |
              ⟨y, q, -, h1, -, -, -⟩ | ⟨y, -, h1, -, -⟩
            · rw [hp, ih']
            · rw [ih'] at hi; cases hi
            · exfalso
              obtain ⟨a2, c2, h2⟩ := hprev_looked (u + 1) (by omega) huu
              rw [hph_mv] at h2; cases h2
            · rw [ih'] at h1; cases h1
            · rw [ih'] at h1; cases h1
        have hprev' := hlooked_eq (u₀ - 1) (by omega) le_rfl
        have hev_comp : r.ev (u₀ - 1) = .compute b := by
          rcases si_cases (r.state (u₀ - 1)) (r.adv (u₀ - 1)) (r.ev (u₀ - 1)) b
              (r.state u₀) (by rw [show u₀ = u₀ - 1 + 1 by omega]; rfl) with
            ⟨-, hp⟩ | ⟨-, -, -, hp⟩ | ⟨he, -⟩ | ⟨y, q, -, h1, -, -, -⟩ | ⟨y, -, h1, -, -⟩
          · exact absurd (by rw [hp, hprev']) (hu₀.2.2 (r.adv m') (r.state m').seen)
          · exact absurd hp (hu₀.2.2 _ _)
          · exact he
          · rw [hprev'] at h1; cases h1
          · rw [hprev'] at h1; cases h1
        obtain ⟨-, σ₀, hσ₀, hcol₀, -⟩ :=
          Bridge.compute_gRule inst r d hadm (u₀ - 1) b (r.adv m') (r.state m').seen
            hev_comp hprev'
        have hcol_u0 : colAt r u₀ b =
            (gRule σ₀ (r.posAt m' b) (colAt r m' b) (viewAt r m' b)).1 := by
          rw [show u₀ = u₀ - 1 + 1 by omega]
          exact hcol₀
        have hin₀ : (gRule σ₀ (r.posAt m' b) (colAt r m' b) (viewAt r m' b)).1 ∈
            candFam ∪ pivFam := by
          have hT'' := PhaseCertS2Step.s2_notwo htop (hQ m' hm't.le) (hpre m' hm't.le)
            (hnr m' hm't.le) b σ''
          have hT' := PhaseCertS2Step.s2_notwo htop (hQ m' hm't.le) (hpre m' hm't.le)
            (hnr m' hm't.le) b σ₀
          have hpos_b' : r.posAt m' b = inst.start b :=
            ((hQ m' hm't.le b).2.2.2.1 (Or.inr rfl) (Or.inl hcb_off)).1
          have hlt_b : r.posAt m' b 1 < r.posAt m' i 1 := by
            have hsi : inst.start i 1 ≤ r.posAt m' i 1 := ((hQ m' hm't.le i).2.2.2.2.2 rfl).1
            have hsb : r.posAt m' b 1 = inst.start b 1 := congrArg (fun z : P => z 1) hpos_b'
            linarith [htop b hbi]
          have hne_b'' := PhaseCertS2Step.s2_above_ne r m' (sep_of_inv r m' (hP m' hm't.le).1)
            b i σ'' hlt_b
          have hne_b := PhaseCertS2Step.s2_above_ne r m' (sep_of_inv r m' (hP m' hm't.le).1)
            b i σ₀ hlt_b
          have hno_cm : ∀ σ1 : ℝ, ∀ x ∈ lineS (flipX σ1 (r.posAt m' b))
              ((viewAt r m' b).image fun x : P × Col => (flipX σ1 x.1, x.2)),
              ¬ (x.2 = cCand ∨ x.2 = cMid) := by
            intro σ1 x hx hxc
            obtain ⟨e, -, rfl⟩ := PhaseCertS1Step.p1_mem r m' b σ1
              (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
            have he1 : r.posAt m' e 1 = r.posAt m' b 1 := by
              have h' : flipX σ1 (r.posAt m' e) 1 = flipX σ1 (r.posAt m' b) 1 :=
                (Finset.mem_filter.1 hx).2
              rwa [EntryRule.er_fl1, EntryRule.er_fl1] at h'
            have hei : e ≠ i := by rintro rfl; linarith
            have hK := (hQ m' hm't.le e).2.2.2.2.1 hei
            rcases hxc with hxc | hxc
            · exact hK.1 hxc
            · exact hK.2 hxc
          rw [PhaseCertS1Step.p1_g1, hcb_off,
            PhaseCertS1Step.p1_b_off _ _ _ (Or.inl rfl) hT''] at hinb
          have hb4 : EntryRule.Branch4 (r.posAt m' b) (viewAt r m' b) := by
            unfold selectRule at hinb
            rw [ite_eq_right (fun h => h rfl),
              ite_eq_right (fun h => hne_b''.ne_empty h.1),
              ite_eq_right (fun h => by obtain ⟨-, -, x, hx, hxc⟩ := h; exact hno_cm σ'' x hx hxc)] at hinb
            split_ifs at hinb with h5
            · exact EntryRule.er_branch4 hσ'' _ _ h5
            · exact absurd (by simpa [candFam, pivFam] using hinb) (by decide)
          have hb3' : (aboveS (flipX σ₀ (r.posAt m' b))
              ((viewAt r m' b).image fun x : P × Col => (flipX σ₀ x.1, x.2))).card = 1 ∧
            (∀ x ∈ aboveS (flipX σ₀ (r.posAt m' b))
              ((viewAt r m' b).image fun x : P × Col => (flipX σ₀ x.1, x.2)), x.2 = cPivot) ∧
            (pivs ((viewAt r m' b).image fun x : P × Col => (flipX σ₀ x.1, x.2))).card = 1 ∧
            (∀ x ∈ (viewAt r m' b).image fun x : P × Col => (flipX σ₀ x.1, x.2),
              x.2 ∉ candFam) ∧
            (∀ x ∈ lineS (flipX σ₀ (r.posAt m' b))
              ((viewAt r m' b).image fun x : P × Col => (flipX σ₀ x.1, x.2)),
              |x.1 0 - aboveX (flipX σ₀ (r.posAt m' b))
                ((viewAt r m' b).image fun x : P × Col => (flipX σ₀ x.1, x.2))| ≤
                |(flipX σ₀ (r.posAt m' b)) 0 - aboveX (flipX σ₀ (r.posAt m' b))
                  ((viewAt r m' b).image fun x : P × Col => (flipX σ₀ x.1, x.2))|) := by
            obtain ⟨hc1, hpv, hpc, hcf, hln⟩ := hb4
            have hinj0 : Function.Injective (fun x : P × Col => (flipX σ₀ x.1, x.2)) :=
              EntryRule.er_finj hσ₀
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [EntryRule.er_above hσ₀, Finset.card_image_of_injective _ hinj0, hc1]
            · intro x hx
              rw [EntryRule.er_above hσ₀, Finset.mem_image] at hx
              obtain ⟨y, hy, rfl⟩ := hx
              exact hpv y hy
            · rw [EntryRule.er_pivs, Finset.card_image_of_injective _ hinj0, hpc]
            · intro x hx
              rw [Finset.mem_image] at hx
              obtain ⟨y, hy, rfl⟩ := hx
              exact hcf y hy
            · intro x hx
              rw [EntryRule.er_line hσ₀, Finset.mem_image] at hx
              obtain ⟨y, hy, rfl⟩ := hx
              obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc1
              have hX : aboveX (r.posAt m' b) (viewAt r m' b) = a.1 0 := EntryRule.er_aboveX ha
              have hX' : aboveX (flipX σ₀ (r.posAt m' b))
                  ((viewAt r m' b).image fun x : P × Col => (flipX σ₀ x.1, x.2)) =
                  σ₀ * a.1 0 := by
                rw [EntryRule.er_aboveX (a := (flipX σ₀ a.1, a.2)), EntryRule.er_fl0]
                rw [EntryRule.er_above hσ₀, ha, Finset.image_singleton]
              rw [hX', EntryRule.er_fl0, EntryRule.er_fl0]
              have hs0 : |σ₀| = 1 := by rcases hσ₀ with rfl | rfl <;> simp
              have hl := hln y hy
              rw [hX] at hl
              calc |σ₀ * y.1 0 - σ₀ * a.1 0|
                  = |σ₀ * (y.1 0 - a.1 0)| := by ring_nf
                _ = |σ₀| * |y.1 0 - a.1 0| := abs_mul _ _
                _ = |y.1 0 - a.1 0| := by rw [hs0, one_mul]
                _ ≤ |r.posAt m' b 0 - a.1 0| := hl
                _ = |σ₀| * |r.posAt m' b 0 - a.1 0| := by rw [hs0, one_mul]
                _ = |σ₀ * (r.posAt m' b 0 - a.1 0)| := (abs_mul _ _).symm
                _ = |σ₀ * r.posAt m' b 0 - σ₀ * a.1 0| := by ring_nf
          rw [PhaseCertS1Step.p1_g1, hcb_off,
            PhaseCertS1Step.p1_b_off _ _ _ (Or.inl rfl) hT']
          unfold selectRule
          rw [ite_eq_right (fun h => h rfl),
            ite_eq_right (fun h => hne_b.ne_empty h.1),
            ite_eq_right (fun h => by obtain ⟨-, -, x, hx, hxc⟩ := h; exact hno_cm σ₀ x hx hxc),
            ite_eq_left hb3']
          simp [candFam, pivFam]
        have hcm_piv : colAt r u₀ b ∈ pivMoveC := by
          rw [← hcol_u0] at hin₀
          have h1 := (hQ u₀ hu₀.1 b).1
          have h2 := (hQ u₀ hu₀.1 b).2.2.2.2.1 hbi
          rcases PhaseCertS2Step.s2_cases h1 with h | h | h | h | h | h | h
          · rw [h] at hin₀; exact absurd hin₀ (by decide)
          · exact absurd h h2.2
          · exact absurd h h2.1
          · rw [h]; decide
          · rw [h]; decide
          · rw [h]; decide
          · rw [h]; decide
        have ht_in := sp_b_stays_off inst r d hadm i b htop hbi t hpre hnr hQ u₀ hu₀.1 hcm_piv
        rw [hb_off] at ht_in
        exact absurd ht_in (by decide)
      · have hT := PhaseCertS2Step.s2_notwo htop (hQ m hmt) (hpre m hmt) (hnr m hmt) l σ'
        have hc' : colAt r m l = cOff ∨ colAt r m l = cMid := Or.inl hc
        have hnot_b : (bRule (flipX σ' (r.posAt m l)) (colAt r m l)
            ((viewAt r m l).image fun x : P × Col => (flipX σ' x.1, x.2))).1 ∉
            candFam ∪ pivFam := by
          intro hmem
          apply hin
          rw [PhaseCertS1Step.p1_g1]
          exact hmem
        have hq1 := (select_quiet _ _ _ hc' (fun h => hT h.1) hnot_b).1
        unfold gRule
        dsimp only
        rw [hq1, Bridge.fb_flip_flip hσ', hpos_m]
    · have hT := PhaseCertS2Step.s2_notwo htop (hQ m hmt) (hpre m hmt) (hnr m hmt) l σ'
      have hgr : gRule σ' (r.posAt m l) (colAt r m l) (viewAt r m l) = (cMid, r.posAt m l) := by
        apply PhaseCertS1Step.p1_gstay hσ'
        unfold bRule offRule
        simp only [hc, or_true, ↓reduceIte]
        rw [ite_eq_right (fun h => absurd h.1 hT)]
        exact PhaseCertS1Step.p1_sel_mid _ _
      rw [hgr, hpos_m]

/-- **Second-pivot branch** (move to `aboveY`) of a pre-ready idle *Look* of an `off` robot
`j ∈ {i, b}` (case S2). -/
theorem second_pre
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1)
    (b : Fin k) (hbi : b ≠ i)
    (hfirst : ∀ m l, l ≠ i → r.ev m = .look l → (r.state m).phase l = .idle →
      colAt r m l ∉ candFam ∪ pivFam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∈ candFam ∪ pivFam →
      ∃ m' ≤ m, r.ev m' = .look b ∧ (r.state m').phase b = .idle ∧
        colAt r m' b ∉ candFam ∪ pivFam ∧ ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧
        (gRule σ' (r.posAt m' b) (colAt r m' b) (viewAt r m' b)).1 ∈ candFam ∪ pivFam)
    (t : ℕ) (j : Fin k) (hP : ∀ s ≤ t, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s)
    (hev : r.ev t = .look j) (hidle : (r.state t).phase j = .idle)
    (hpre : S2Pre inst r i b t ∧ ∀ s ≤ t, ¬ ReadyS1 r s)
    (hjib : j = i ∨ j = b)
    (adv : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase j = .looked adv cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hp : p = flipX σ (r.posAt t j))
    (hO : O = (gviewF cf j).image (fun x => (flipX σ x.1, x.2)))
    (hcol : colAt r t j = cOff)
    (hnot : ¬ (TwoPiv O ∧ p 1 < pY O))
    (hb1 : ¬ (aboveS p O = ∅ ∧ (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)))
    (hb2 : ¬ ((aboveS p O).Nonempty ∧ (∀ x ∈ aboveS p O, x.2 ∈ moverS1) ∧
      (∃ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid)))
    (hb3 : (aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (pivs O).card = 1 ∧
      (∀ x ∈ O, x.2 ∉ candFam) ∧
      (∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|))
    (htgt : tgt r (t + 1) j = flipX σ (!₂[p 0, aboveY p O])) :
    ∀ l, l ≠ j → SepAt r (t + 1) j l := by
  classical
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  have _hnot := hnot
  have _hb1 := hb1
  have _hb2 := hb2
  have hinv : ∀ s ≤ t, Inv r s := fun s hs => (hP s hs).1
  have hsep : ∀ s ≤ t, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y) :=
    fun s hs => sep_of_inv r s (hinv s hs)
  have hpre_all : ∀ s ≤ t, S2Pre inst r i b s := sp_pre_of_phaseQ hP hpre.2
  have hQ : ∀ s ≤ t, PhaseCertS2Step.SQ inst r i b s :=
    PhaseCertS2Step.s2_q_all inst r d hadm i b htop hbi t hpre_all hsep hpre.2
  have hview : gviewF cf j = viewAt r t j := by
    rw [sp_snap r t j hev hidle adv cf hph]
    rfl
  have hO2 : O = (viewAt r t j).image (fun x => (flipX σ x.1, x.2)) := by rw [hO, hview]
  have hb3' := hb3
  rw [hp, hO2] at hb3'
  obtain ⟨x, hx⟩ : (aboveS p O).Nonempty := Finset.card_pos.1 (by rw [hb3.1]; norm_num)
  have hxc : x.2 = cPivot := hb3.2.1 x hx
  rw [hp, hO2, EntryRule.er_above hσ] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨hyo, hy1⟩ := Finset.mem_filter.1 hy
  obtain ⟨c, hcj, rfl⟩ := oth_view hyo
  change colAt r t c = cPivot at hxc
  change r.posAt t j 1 < r.posAt t c 1 at hy1
  have hcab : c = i ∨ c = b := by
    by_contra hc
    push Not at hc
    rcases (hpre.1 c hc.1 hc.2).1 with h1 | h1
    · rw [h1] at hxc; exact absurd hxc (by decide)
    · rw [h1] at hxc; exact absurd hxc (by decide)
  rcases hjib with hji | hjb
  · -- `j = i` is impossible
    exfalso
    rw [hji] at hcj hcol
    have hcb : c = b := hcab.resolve_left hcj
    rw [hcb] at hxc
    have hq : colAt r t i ∈ qFam :=
      sp_b_off_implies_i_qfam inst r d hadm i b htop hbi t hsep hpre_all hpre.2 hQ t le_rfl
        (by rw [hxc]; decide)
    rw [hcol] at hq
    exact absurd hq (by decide)
  · -- `j = b`, so `c = i`
    rw [hjb] at hev hidle hph hp hcol htgt hO2 hcj ⊢
    have hci : c = i := hcab.resolve_right hcj
    rw [hci] at hxc
    have hb_all : ∀ s ≤ t, colAt r s b = cOff := by
      intro s hs
      by_contra hne
      have h1 := (hQ s hs b).1
      have h2 := (hQ s hs b).2.2.2.2.1 hbi
      have hm : colAt r s b ∈ pivMoveC := by
        rcases PhaseCertS2Step.s2_cases h1 with h | h | h | h | h | h | h
        · exact absurd h hne
        · exact absurd h h2.2
        · exact absurd h h2.1
        · rw [h]; decide
        · rw [h]; decide
        · rw [h]; decide
        · rw [h]; decide
      have ht_in := sp_b_stays_off inst r d hadm i b htop hbi t hpre_all hpre.2 hQ s hs hm
      rw [hcol] at ht_in
      exact absurd ht_in (by decide)
    have hpos_b : r.posAt t b = inst.start b :=
      ((hQ t le_rfl b).2.2.2.1 (Or.inr rfl) (Or.inl hcol)).1
    have hbw : ∀ w, w ≠ i → inst.start w 1 ≤ inst.start b 1 := by
      intro w hwi
      by_contra hlt
      push Not at hlt
      have hwb : w ≠ b := by rintro rfl; exact lt_irrefl _ hlt
      have hpos_w : r.posAt t w = inst.start w := (hpre.1 w hwi hwb).2.1
      have hlt_pos : r.posAt t b 1 < r.posAt t w 1 := by rw [hpos_b, hpos_w]; exact hlt
      obtain ⟨f, hfb, hf1, hfw, hsees⟩ := LowerSeen.lower_seen (r.posAt t) (hsep t le_rfl) b w hlt_pos
      have hf_mem : (flipX σ (r.posAt t f), colAt r t f) ∈ aboveS p O := by
        rw [hp, hO2, EntryRule.er_above hσ]
        exact Finset.mem_image.2 ⟨(r.posAt t f, colAt r t f),
          Finset.mem_filter.2 ⟨view_oth r t b f hfb hsees (hsep t le_rfl f b hfb), hf1⟩, rfl⟩
      have hfp : colAt r t f = cPivot := hb3.2.1 (flipX σ (r.posAt t f), colAt r t f) hf_mem
      have hfi : f = i := by
        by_contra hfi
        rcases (hpre.1 f hfi hfb).1 with hc | hc <;> rw [hc] at hfp <;> exact absurd hfp (by decide)
      rw [hfi] at hfw
      have hhi : inst.start i 1 + 8 < r.posAt t i 1 := ((hQ t le_rfl i).2.1 (by rw [hxc]; decide)).1
      rw [hpos_w] at hfw
      linarith [htop w hwi]
    have hi_far : 2 < |r.posAt t i 0 - r.posAt t b 0| := by
      have hi_in : colAt r t i ∈ ({cHmove, cAmove, cPivot} : Finset Col) := by rw [hxc]; decide
      rcases sp_i_far_x inst r d hadm i b htop hbi t hsep hpre_all hpre.2 hQ hb_all hbw t le_rfl hi_in with
          ⟨y, hy, h2⟩ | ⟨-, h2⟩
      · have htg := pivot_target inst r d hadm t i hxc
        have hty : tgt r t i = y := by unfold tgt; rw [hy]
        rw [← hty, htg] at h2
        rw [hpos_b]; exact h2
      · rw [hpos_b]; exact h2
    have hother_tgt : ∀ l, l ≠ i → l ≠ b → tgt r t l = inst.start l :=
      sp_other_tgt inst r d hadm i b htop hbi hfirst t hP hpre_all hpre.2 hQ hidle hcol
    have hcl : ∀ l, l ≠ b → ∀ q ∈ res r t l, q 1 ≤ r.posAt t b 1 ∨ 2 < |q 0 - r.posAt t b 0| := by
      intro l hlb q hq
      by_cases hli : l = i
      · rw [hli] at hq
        unfold res at hq
        rw [pivot_target inst r d hadm t i hxc, segment_same, Set.mem_singleton_iff] at hq
        right
        rw [hq]
        exact hi_far
      · unfold res at hq
        rw [hother_tgt l hli hlb, (hpre.1 l hli hlb).2.1, segment_same, Set.mem_singleton_iff] at hq
        left
        rw [hq, hpos_b]
        exact hbw l hli
    -- Geometry of the vertical segment (as `PhaseCertLookS1OffSecond.second_s1`)
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hne : (aboveS p O).Nonempty := Finset.card_pos.1 (by rw [hb3.1]; norm_num)
    have hY : p 1 < aboveY p O := by
      obtain ⟨x0, hx0⟩ := hne
      have hx1 : p 1 < x0.1 1 := (Finset.mem_filter.1 hx0).2
      unfold aboveY
      rw [dite_eq_left_of_eq_true (eq_true ⟨x0, hx0⟩)]
      exact lt_of_lt_of_le hx1 (Finset.le_sup' (fun x : P × Col => x.1 1) hx0)
    have hp1 : p 1 = r.posAt t b 1 := by rw [hp]; simp [flipX]
    have hT : tgt r (t + 1) b =
        !₂[r.posAt t b 0, r.posAt t b 1 + (aboveY p O - r.posAt t b 1)] := by
      rw [htgt]
      ext m
      fin_cases m
      · simp [flipX, hp]
        linear_combination (r.posAt t b 0) * hσ2
      · simp [flipX]
    have hh : 0 ≤ aboveY p O - r.posAt t b 1 := by linarith
    have htgt0 : tgt r t b = r.posAt t b := by unfold tgt; rw [hidle]
    have hpos1 : r.posAt (t + 1) b = r.posAt t b := by
      have h := si_pos_mem r t b
      unfold res at h
      rw [htgt0, segment_same] at h
      exact h
    intro l hlb
    have hnl : ¬ (r.ev t = .look l ∧ (r.state t).phase l = .idle) := by
      rintro ⟨h1, -⟩
      rw [hev] at h1
      cases h1
      exact hlb rfl
    obtain ⟨hsub, hback⟩ := si_res_step r t l hnl
    have hsep_tb := hinv t le_rfl b l (Ne.symm hlb)
    intro z hz q hq
    have hq' := hsub hq
    have hd := hsep_tb (r.posAt t b) (by unfold res; rw [htgt0]; exact left_mem_segment ℝ _ _) q hq'
    unfold res at hz
    rw [hpos1, hT] at hz
    obtain ⟨hz0, hz1, hzeq⟩ := sp_seg_up hh hz
    rcases hcl l hlb q hq' with hqy | hfar
    · have key : dist (r.posAt t b) q ^ 2 ≤ dist z q ^ 2 := by
        rw [sp_dsq, sp_dsq, hz0]
        nlinarith
      have hdle : dist (r.posAt t b) q ≤ dist z q := by
        nlinarith [dist_nonneg (x := r.posAt t b) (y := q), dist_nonneg (x := z) (y := q)]
      obtain ⟨h2, hor⟩ := hd
      refine ⟨le_trans h2 hdle, ?_⟩
      rcases hor with ⟨-, hql⟩ | hlt
      · by_cases hzy : z 1 = r.posAt t b 1
        · left
          refine ⟨by rw [hpos1]; exact hzeq hzy, ?_⟩
          rw [hback (by rw [← hql]; exact hq)]
          exact hql
        · right
          have hzlt : r.posAt t b 1 < z 1 := lt_of_le_of_ne hz1 (Ne.symm hzy)
          have hstrict : dist (r.posAt t b) q ^ 2 < dist z q ^ 2 := by
            rw [sp_dsq, sp_dsq, hz0]
            nlinarith [mul_pos (sub_pos.2 hzlt) (by linarith : 0 < z 1 + r.posAt t b 1 - 2 * q 1)]
          nlinarith [dist_nonneg (x := r.posAt t b) (y := q), dist_nonneg (x := z) (y := q)]
      · right
        linarith
    · have hab : 2 < |r.posAt t b 0 - q 0| := by rw [abs_sub_comm]; exact hfar
      have h4 : (4 : ℝ) < (r.posAt t b 0 - q 0) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (r.posAt t b 0 - q 0)]
      have hsq : 4 < dist z q ^ 2 := by
        rw [sp_dsq, hz0]
        nlinarith [sq_nonneg (z 1 - q 1)]
      have h2 : 2 < dist z q := by nlinarith only [hsq, dist_nonneg (x := z) (y := q)]
      exact ⟨le_of_lt h2, Or.inr h2⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2LookPreSecond
