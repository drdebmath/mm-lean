module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Shared.OsSegUp
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Step
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyOffVdestPos

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS2LookPreVdest (piece of #3820)

**vDest branch.** A pre-ready idle *Look* of an `off` robot `j` whose rule is the vertical move
`vDest` of `selectRule` (empty view above and on its line) keeps its new reservation separated
from every other one.  Hint: for `j ≠ i`, `SafetyOffVdestPos.vdest_pos_low` (closure 51) gives
`posAt t i 1 ≤ posAt t j 1`, against `posAt t j = start j` (`S2Pre`/`SQ`), `start j 1 < start i 1`
(`htop`) and `start i 1 ≤ posAt t i 1` (`SQ`); for `j = i` the geometry of
`SafetyOffVdest.look_off_vdest` (its reachable premises from `SQ` and `select_quiet`).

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
| [Bhagat2024Fat] §3.2 case S2 before the first ready time (S2 *Look* pieces) | `vdest_pre` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2LookPreVdest

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

private theorem vd_dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem vd_seg_y {a b q : P} {Y : ℝ} (ha : a 1 ≤ Y) (hb : b 1 ≤ Y)
    (hq : q ∈ segment ℝ a b) : q 1 ≤ Y := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hY : α * Y + β * Y = Y := by rw [← add_mul, hαβ, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left ha hα, mul_le_mul_of_nonneg_left hb hβ]

private theorem vd_seg_up {a z : P} {h : ℝ} (hh : 0 ≤ h)
    (hz : z ∈ segment ℝ a !₂[a 0, a 1 + h]) :
    z 0 = a 0 ∧ a 1 ≤ z 1 ∧ (z 1 = a 1 → z = a) := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.OsSegUp.seg_up hh hz

private theorem s2_pre_of_phaseQ {k : ℕ} {inst : PlaneInstance k}
    {r : Stmts.Run bhagatProg k inst} {i b : Fin k} {t : ℕ}
    (hP : ∀ s ≤ t, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s)
    (hnr : ∀ s ≤ t, ¬ ReadyS1 r s) :
    ∀ s ≤ t, S2Pre inst r i b s := by
  intro s hs
  rcases (hP s hs).2.2 with ⟨h, -⟩ | ⟨x, y, t₁, -, h₁, -, hW⟩
  · exact h
  · exact absurd (readyS1_of_readyW r x y t₁ (hW t₁ le_rfl h₁).1) (hnr t₁ (h₁.trans hs))

private theorem select_off_stay_at {k : ℕ} (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (i b : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1)
    (m : ℕ) (hsep : ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt m x) (r.posAt m y))
    (hQ : PhaseCertS2Step.SQ inst r i b m) (hpre : S2Pre inst r i b m) (hnr : ¬ ReadyS1 r m)
    (hi_nopiv : colAt r m i ≠ cPivot) (hb_nopiv : colAt r m b ≠ cPivot)
    (l : Fin k) (hli : l ≠ i) (hpos_l : r.posAt m l = inst.start l) (hcol_l : colAt r m l = cOff)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l) = (cOff, r.posAt m l) := by
  apply PhaseCertS1Step.p1_gstay hσ
  set p := flipX σ (r.posAt m l)
  set O := (viewAt r m l).image fun x : P × Col => (flipX σ x.1, x.2)
  have hT := PhaseCertS2Step.s2_notwo htop hQ hpre hnr l σ
  have hb : bRule p (colAt r m l) O = selectRule p (colAt r m l) O := by
    unfold bRule offRule
    simp only [hcol_l, true_or, ↓reduceIte]
    exact ite_eq_right (fun h => absurd h.1 hT)
  rw [hb, hcol_l]
  have hlt : r.posAt m l 1 < r.posAt m i 1 := by
    have hsi : inst.start i 1 ≤ r.posAt m i 1 := ((hQ i).2.2.2.2.2 rfl).1
    have hsl : r.posAt m l 1 = inst.start l 1 := congrArg (fun z : P => z 1) hpos_l
    linarith [htop l hli]
  have hne := PhaseCertS2Step.s2_above_ne r m hsep l i σ hlt
  rcases PhaseCertS2Step.s2_sel p O with h1 | ⟨-, h2⟩ | ⟨h3, -⟩ | ⟨-, h4, -⟩
  · exact h1
  · exfalso
    rcases h2 with h2 | ⟨x, hx, hxc⟩
    · rw [h2] at hne; exact hne.ne_empty rfl
    · have hxO : x ∈ O := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
      obtain ⟨e, -, rfl⟩ := PhaseCertS1Step.p1_mem r m l σ hxO
      have hx1 : (flipX σ (r.posAt m e)) 1 = p 1 := (Finset.mem_filter.1 hx).2
      simp only [p, EntryRule.er_fl1] at hx1
      have hei : e ≠ i := by
        rintro rfl
        linarith
      have hnc := (hQ e).2.2.2.2.1 hei
      rcases hxc with hxc | hxc
      · exact hnc.1 hxc
      · exact hnc.2 hxc
  · exfalso; rw [h3] at hne; exact hne.ne_empty rfl
  · exfalso
    obtain ⟨x, hx⟩ := hne
    have hxp : x.2 = cPivot := h4 x hx
    have hxO : x ∈ O := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
    obtain ⟨e, -, rfl⟩ := PhaseCertS1Step.p1_mem r m l σ hxO
    by_cases hei : e = i
    · subst hei; exact hi_nopiv hxp
    · by_cases heb : e = b
      · subst heb; exact hb_nopiv hxp
      · have hxp' : colAt r m e = cPivot := hxp
        rcases (hpre e hei heb).1 with hc | hc <;> rw [hc] at hxp' <;>
          exact absurd hxp' (by decide)

private theorem b_off_of_i_off {k : ℕ} (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (i b : Fin k) (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (hbi : b ≠ i)
    (t : ℕ) (hinv : ∀ s ≤ t, Inv r s) (hpre : ∀ s ≤ t, S2Pre inst r i b s)
    (hnr : ∀ s ≤ t, ¬ ReadyS1 r s) (hQ : ∀ s ≤ t, PhaseCertS2Step.SQ inst r i b s)
    (hcol : colAt r t i = cOff) :
    ∀ s ≤ t, colAt r s b = cOff := by
  have hi_nopiv : ∀ m ≤ t, colAt r m i ≠ cPivot := by
    intro m hm hc
    have hq : colAt r m i ∈ qFam := by rw [hc]; decide
    have hqt := q_stay inst r d hadm m i hq t hm
    rw [hcol] at hqt
    exact absurd hqt (by decide)
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs
    cases s with
    | zero => exact col_zero inst r d hadm b
    | succ n =>
      have hnt : n ≤ t := Nat.le_of_succ_le hs
      have ih_n : colAt r n b = cOff := ih n (Nat.lt_succ_self n) hnt
      rcases PhaseCertS2Step.s2_ev inst r d hadm n b with
          ⟨hcol', -, -⟩ | ⟨m, σ, hm, -, -, hσ, -, -, hcol', -⟩ | ⟨hcol', -⟩ | ⟨hcol', -⟩
      · rw [hcol', ih_n]
      · have hmt : m ≤ t := hm.le.trans hnt
        have ihm : colAt r m b = cOff := ih m (Nat.lt_trans hm (Nat.lt_succ_self n)) hmt
        have hb_np : colAt r m b ≠ cPivot := by rw [ihm]; decide
        have hpos_b : r.posAt m b = inst.start b :=
          ((hQ m hmt b).2.2.2.1 (Or.inr rfl) (Or.inl ihm)).1
        have hgr := select_off_stay_at inst r i b htop m (sep_of_inv r m (hinv m hmt))
          (hQ m hmt) (hpre m hmt) (hnr m hmt) (hi_nopiv m hmt) hb_np b hbi hpos_b ihm σ hσ
        rw [hcol', hgr]
      · rw [hcol', ih_n]
      · rw [hcol', ih_n]

private theorem tgt_other_low {k : ℕ} (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (i b : Fin k) (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (hbi : b ≠ i)
    (t : ℕ) (hP : ∀ s ≤ t, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s)
    (hpre : ∀ s ≤ t, S2Pre inst r i b s) (hnr : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hQ : ∀ s ≤ t, PhaseCertS2Step.SQ inst r i b s) (hcol : colAt r t i = cOff) :
    ∀ l, l ≠ i → tgt r t l 1 ≤ r.posAt t i 1 := by
  have hb_off := b_off_of_i_off inst r d hadm i b htop hbi t (fun s hs => (hP s hs).1)
    hpre hnr hQ hcol
  have hi_nopiv : ∀ m ≤ t, colAt r m i ≠ cPivot := by
    intro m hm hc
    have hq : colAt r m i ∈ qFam := by rw [hc]; decide
    have hqt := q_stay inst r d hadm m i hq t hm
    rw [hcol] at hqt
    exact absurd hqt (by decide)
  have hpos_of : ∀ m ≤ t, ∀ l, l ≠ i → r.posAt m l = inst.start l := by
    intro m hm l hli
    by_cases hlb : l = b
    · rw [hlb]
      exact ((hQ m hm b).2.2.2.1 (Or.inr rfl) (Or.inl (hb_off m hm))).1
    · exact (hpre m hm l hli hlb).2.1
  intro l hli
  have htgt_eq : tgt r t l = inst.start l := by
    cases hph : (r.state t).phase l with
    | idle =>
      unfold tgt
      rw [hph]
      exact hpos_of t le_rfl l hli
    | moving y =>
      unfold tgt
      rw [hph]
      by_cases hlb : l = b
      · rw [hlb] at hph ⊢
        exact ((hQ t le_rfl b).2.2.2.1 (Or.inr rfl) (Or.inl (hb_off t le_rfl))).2 y hph
      · exact (hpre t le_rfl l hli hlb).2.2 y hph
    | looked a' cf' =>
      obtain ⟨m, hm, -, -, -, hcf', -, -⟩ :=
        snap_prefix r (fun s => Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s) t l a' cf' hP hph
      have hmt : m ≤ t := hm.le
      obtain ⟨-, -, σ', hσ', htgt'⟩ := tgt_looked inst r d hadm t l a' cf' hph
      have hcf_pos : (cf' l).1 = r.posAt m l := by rw [hcf']
      have hcf_col : (cf' l).2 = colAt r m l := by rw [hcf']
      have hview : gviewF cf' l = viewAt r m l := by rw [hcf']; rfl
      rw [htgt', hcf_pos, hcf_col, hview]
      have hcol_m : colAt r m l = cOff ∨ colAt r m l = cMid := by
        by_cases hlb : l = b
        · subst hlb; exact Or.inl (hb_off m hmt)
        · exact (hpre m hmt l hli hlb).1
      rcases hcol_m with hc | hc
      · have hb_np : colAt r m b ≠ cPivot := by rw [hb_off m hmt]; decide
        have hgr := select_off_stay_at inst r i b htop m (sep_of_inv r m (hP m hmt).1)
          (hQ m hmt) (hpre m hmt) (hnr m hmt) (hi_nopiv m hmt) hb_np l hli
          (hpos_of m hmt l hli) hc σ' hσ'
        rw [hgr]
        exact hpos_of m hmt l hli
      · have hT := PhaseCertS2Step.s2_notwo htop (hQ m hmt) (hpre m hmt) (hnr m hmt) l σ'
        have hgr : gRule σ' (r.posAt m l) (colAt r m l) (viewAt r m l) =
            (cMid, r.posAt m l) := by
          apply PhaseCertS1Step.p1_gstay hσ'
          unfold bRule offRule
          simp only [hc, or_true, ↓reduceIte]
          rw [ite_eq_right (fun h => absurd h.1 hT)]
          unfold selectRule
          simp [show cMid ≠ cOff by decide]
        rw [hgr]
        exact hpos_of m hmt l hli
  have hsi : inst.start i 1 ≤ r.posAt t i 1 := ((hQ t le_rfl i).2.2.2.2.2 rfl).1
  have hsl : tgt r t l 1 = inst.start l 1 := congrArg (fun z : P => z 1) htgt_eq
  linarith [htop l hli]

/-- **vDest branch** of a pre-ready idle *Look* of an `off` robot `j` (case S2). -/
theorem vdest_pre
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
    (adv : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase j = .looked adv cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hp : p = flipX σ (r.posAt t j))
    (hO : O = (gviewF cf j).image (fun x => (flipX σ x.1, x.2)))
    (hcol : colAt r t j = cOff)
    (hnot : ¬ (TwoPiv O ∧ p 1 < pY O))
    (habove : aboveS p O = ∅) (hcols : ∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)
    (hline : lineS p O = ∅)
    (htgt : tgt r (t + 1) j = flipX σ (vDest p O)) :
    ∀ l, l ≠ j → SepAt r (t + 1) j l := by
  have hinv : ∀ s ≤ t, Inv r s := fun s hs => (hP s hs).1
  have hS2Pre : ∀ s ≤ t, S2Pre inst r i b s := s2_pre_of_phaseQ hP hpre.2
  have hsep : ∀ s ≤ t, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y) :=
    fun s hs => sep_of_inv r s (hinv s hs)
  have hQ : ∀ s ≤ t, PhaseCertS2Step.SQ inst r i b s :=
    PhaseCertS2Step.s2_q_all inst r d hadm i b htop hbi t hS2Pre hsep hpre.2
  have hA := SafetyOffVdestPos.vdest_pos_low k inst hk hinj hfat r d hadm t j hinv hev hidle
    adv cf hph σ hσ p O hp hO hcol hnot habove hcols hline
  by_cases hji : j = i
  · subst hji
    have hB := tgt_other_low inst r d hadm j b htop hbi t hP hS2Pre hpre.2 hQ hcol
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hvd : vDest p O = !₂[p 0, p 1 + 8 * (⌈nearD p O⌉₊ : ℝ)] := by
      have hc : ¬ ∃ x ∈ lineS p O, dist x.1 p = 2 := by
        rintro ⟨x, hx, -⟩
        rw [hline] at hx
        simp at hx
      unfold vDest
      simp only [hc, ↓reduceIte]
    have hT : tgt r (t + 1) j =
        !₂[r.posAt t j 0, r.posAt t j 1 + 8 * (⌈nearD p O⌉₊ : ℝ)] := by
      rw [htgt, hvd]
      ext m
      fin_cases m
      · simp [flipX, hp]
        linear_combination (r.posAt t j 0) * hσ2
      · simp [flipX, hp]
    have htgt0 : tgt r t j = r.posAt t j := by unfold tgt; rw [hidle]
    have hpos1 : r.posAt (t + 1) j = r.posAt t j := by
      have h := si_pos_mem r t j
      unfold res at h
      rw [htgt0, segment_same] at h
      exact h
    intro l hlj
    have hnll : ¬ (r.ev t = .look l ∧ (r.state t).phase l = .idle) := by
      rintro ⟨h1, -⟩
      rw [hev] at h1
      cases h1
      exact hlj rfl
    obtain ⟨hsub, hback⟩ := si_res_step r t l hnll
    have hsep_jl := hinv t le_rfl j l (Ne.symm hlj)
    have hlow : ∀ q ∈ res r t l, q 1 ≤ r.posAt t j 1 := fun q hq =>
      vd_seg_y (hA l hlj) (hB l hlj) hq
    intro z hz q hq
    have hq' := hsub hq
    have hd := hsep_jl (r.posAt t j) (by unfold res; rw [htgt0]; exact left_mem_segment ℝ _ _) q hq'
    unfold res at hz
    rw [hpos1, hT] at hz
    obtain ⟨hz0, hz1, hzeq⟩ := vd_seg_up (by positivity) hz
    have hqy := hlow q hq'
    have key : dist (r.posAt t j) q ^ 2 ≤ dist z q ^ 2 := by
      rw [vd_dsq, vd_dsq, hz0]
      nlinarith
    have hdle : dist (r.posAt t j) q ≤ dist z q := by
      nlinarith [dist_nonneg (x := r.posAt t j) (y := q), dist_nonneg (x := z) (y := q)]
    obtain ⟨h2, hor⟩ := hd
    refine ⟨le_trans h2 hdle, ?_⟩
    rcases hor with ⟨-, hql⟩ | hlt
    · by_cases hzy : z 1 = r.posAt t j 1
      · left
        refine ⟨by rw [hpos1]; exact hzeq hzy, ?_⟩
        rw [hback (by rw [← hql]; exact hq)]
        exact hql
      · right
        have hzlt : r.posAt t j 1 < z 1 := lt_of_le_of_ne hz1 (Ne.symm hzy)
        have hstrict : dist (r.posAt t j) q ^ 2 < dist z q ^ 2 := by
          rw [vd_dsq, vd_dsq, hz0]
          nlinarith [mul_pos (sub_pos.2 hzlt) (by linarith : 0 < z 1 + r.posAt t j 1 - 2 * q 1)]
        nlinarith [dist_nonneg (x := r.posAt t j) (y := q), dist_nonneg (x := z) (y := q)]
    · right
      linarith
  · exfalso
    have hij : i ≠ j := Ne.symm hji
    have hpos_ij : r.posAt t i 1 ≤ r.posAt t j 1 := hA i hij
    have hsi : inst.start i 1 ≤ r.posAt t i 1 := ((hQ t le_rfl i).2.2.2.2.2 rfl).1
    have hpos_j : r.posAt t j = inst.start j := by
      by_cases hjb : j = b
      · subst hjb; exact ((hQ t le_rfl j).2.2.2.1 (Or.inr rfl) (Or.inl hcol)).1
      · exact (hpre.1 j hji hjb).2.1
    have hsj : r.posAt t j 1 = inst.start j 1 := congrArg (fun z : P => z 1) hpos_j
    linarith [htop j hji]

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2LookPreVdest
