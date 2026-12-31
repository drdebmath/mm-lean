module

public import MobilityMatters.Survey.MutualVisibility.Shared.LookSnap
public import MobilityMatters.Survey.MutualVisibility.Shared.DupOffRuleCases
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Step
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2NoEntPre
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2LookPreVdest
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2LookPreSecond
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2LookPreLead

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS2LookPre (piece of #3799)

**Pre-ready Looks are safe.** An idle *Look* before the first ready time keeps the
reservations separated: of an `off`/`mid` robot (`look_pre_off`), of any other robot, in
particular the leaders `i`, `b` (`look_pre_lead`).

Common hypotheses: an admitted run from a legal start of case S2 (`i` the unique robot of the
topmost start line), and the second pivot `b ≠ i` chosen by the run as the robot with the **first
entering idle Look** among the robots other than `i` (`hfirst`: every idle *Look* of a robot
`l ≠ i` not showing a colour of `candFam ∪ pivFam` whose rule output (for `σ = ±1`) enters
`candFam ∪ pivFam` comes no earlier than such a *Look* of `b`; if no robot other than `i` ever has
an entering *Look*, `b` is any robot `≠ i`).  The choice is rule-level, not colour-level, so that a
robot that crashes between its entering *Look* and its *Compute* is still the second pivot.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 case S2 before the first ready time (S2 *Look* pieces) | `look_pre_off` | PROVED here from the pieces `vdest_pre`, `second_pre` (subtasks) |
| [Bhagat2024Fat] §3.2 case S2 before the first ready time (S2 *Look* pieces) | `look_pre_lead` | PROVED here from the piece `lead_pre` (subtask) |
| (helper) rule branches, staying rule, staying *Look* (thin applications of `Shared.DupOffRuleCases`; `lp_b4_col`, `lp_stay_bRule`, `lp_snap` etc. are local) | `lp_off_rule_cases`, `lp_b4_col`, `lp_stay_bRule`, `lp_sep_stay`, `lp_snap`, `lp_stay_look`, `lp_s2`, `lp_off_looked` | PROVED |

Proof (hub task #3820). On the prefix `S2Pre` holds (`lp_s2`), the positions are separated and the
S2 prefix invariant `PhaseCertS2Step.SQ` holds. *Off/mid*: the five branches of `selectRule` /
`interRule` (`lp_off_rule_cases`, shared): stay (`lp_sep_stay`), `vDest` (piece `vdest_pre`), the
move to `aboveY` (piece `second_pre`; `j ∉ {i, b}` is excluded by `PhaseCertS2NoEntPre.noent_pre`,
the output colour being `vertical move`, `lp_b4_col`), dodge and align (a two-pivot view,
excluded by `PhaseCertS2Step.s2_notwo`). *Other colours* (`SQ`: `cand`, `vertical move`,
`horizontal move`, `align move`, `pivot`): `cand` only for `i` (`SQ`) and never for `i`
(`PhaseCertS2NoEntPre.nep_ni`); `vertical move`/`horizontal move` only for `i`, `b` (`Entrants`)
(piece `lead_pre`); `align move`, `pivot` stay (`lp_stay_bRule`, `lp_stay_look`).
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2LookPre

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- The rule of an `off`/`mid` robot, by branch (thin application of the shared `DupOffRuleCases.off_rule_cases`). -/
theorem lp_off_rule_cases (p : P) (col : Col) (O : Finset (P × Col))
    (hcol : col = cOff ∨ col = cMid) :
    (bRule p col O).2 = p ∨
    ((¬ (TwoPiv O ∧ p 1 < pY O)) ∧ col = cOff ∧ aboveS p O = ∅ ∧
        (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid) ∧ lineS p O = ∅ ∧
        (bRule p col O).2 = vDest p O) ∨
    ((¬ (TwoPiv O ∧ p 1 < pY O)) ∧ col = cOff ∧
        ¬ (aboveS p O = ∅ ∧ (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)) ∧
        ¬ ((aboveS p O).Nonempty ∧ (∀ x ∈ aboveS p O, x.2 ∈ moverS1) ∧
          (∃ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid)) ∧
        ((aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (pivs O).card = 1 ∧
          (∀ x ∈ O, x.2 ∉ candFam) ∧
          (∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|)) ∧
        (bRule p col O).2 = !₂[p 0, aboveY p O]) ∨
    ((TwoPiv O ∧ p 1 < pY O) ∧ p 1 = secY O ∧ BothPivot O ∧ DodgeSel p O ∧
        (bRule p col O).2 = upDest' p O (sgn (p 0 - cx O)) 3) ∨
    ((TwoPiv O ∧ p 1 < pY O) ∧ p 1 = secY O ∧ ¬ BothPivot O ∧ AlignSel p O ∧
        (bRule p col O).2 = upDest p O (alignSide p O) 3) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupOffRuleCases.off_rule_cases p col O hcol

/-- The colour output by the fourth branch of `selectRule` is `vertical move` (copied from
`PhaseCertLookS1OffSecond.os_b4_col`). -/
theorem lp_b4_col (p : P) (O : Finset (P × Col)) (h2 : ¬ (TwoPiv O ∧ p 1 < pY O))
    (hb1 : ¬ (aboveS p O = ∅ ∧ (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)))
    (hb2 : ¬ ((aboveS p O).Nonempty ∧ (∀ x ∈ aboveS p O, x.2 ∈ moverS1) ∧
      (∃ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid)))
    (hb3 : (aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (pivs O).card = 1 ∧
      (∀ x ∈ O, x.2 ∉ candFam) ∧
      (∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|)) :
    (bRule p cOff O).1 = cVmove := by
  have hcol : cOff = cOff ∨ cOff = cMid := Or.inl rfl
  unfold bRule
  rw [ite_eq_left hcol]
  unfold offRule
  rw [ite_eq_right h2]
  unfold selectRule
  rw [ite_eq_right (not_not.2 rfl), ite_eq_right hb1, ite_eq_right hb2, ite_eq_left hb3]

/-- The rule of the staying colours returns the robot's own point (copied from
`SafetyStay.stay_bRule`). -/
theorem lp_stay_bRule (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col = cAmove ∨ col = cPivot ∨ col = cFree ∨ col = cPemove ∨ col = cExpanded ∨
      col = cEmove ∨ col = cAlign2 ∨ col = cMv4) : (bRule p col O).2 = p := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [bRule, cOff, cHmove, cAmove,
      cPivot, cFree, cPemove, cExpanded, cVertex, cEmove, cAlign1, cAlign2, cMv4,
      ite_false, ite_true] <;>
    first
      | rfl
      | (unfold pivotRule; split_ifs <;> rfl)
      | (unfold prefreeRule; split_ifs <;> rfl)
      | (unfold freeRule; split_ifs <;> rfl)
      | (unfold expandedRule; split_ifs <;> rfl)

/-- A staying *Look* (thin application of the shared `DupOffRuleCases.sep_stay`). -/
theorem lp_sep_stay {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i j : Fin k) (hj : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle))
    (hpos : r.posAt (t + 1) i = r.posAt t i) (htgt : tgt r (t + 1) i = r.posAt t i)
    (h : SepAt r t i j) : SepAt r (t + 1) i j :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupOffRuleCases.sep_stay r t i j hj hpos htgt h

/-- The other robot does not look at `t`. -/
theorem lp_other {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (j l : Fin k) (hev : r.ev t = .look j) (hl : l ≠ j) :
    ¬ (r.ev t = .look l ∧ (r.state t).phase l = .idle) := by
  intro h
  have h1 := h.1
  rw [hev] at h1
  cases h1
  exact hl rfl

/-- **A pre-ready *Look* whose rule keeps the robot in place** is safe. -/
theorem lp_stay_look {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (j l : Fin k)
    (hinv : Inv r t) (hev : r.ev t = .look j) (hidle : (r.state t).phase j = .idle)
    (hl : l ≠ j)
    (hs : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ O : Finset (P × Col),
      (gRule σ (r.posAt t j) (colAt r t j) O).2 = r.posAt t j) :
    SepAt r (t + 1) j l := by
  have hjl := lp_other r t j l hev hl
  rcases si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl with
    ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · have hpos : r.posAt (t + 1) j = r.posAt t j := (si_tgt_congr r t j hc hp).1
    have htgt : tgt r (t + 1) j = r.posAt t j := by
      have h2 : tgt r (t + 1) j = r.posAt (t + 1) j := by
        unfold tgt
        rw [hp, hidle]
      rw [h2, hpos]
    exact lp_sep_stay r t j l hjl hpos htgt (hinv j l (Ne.symm hl))
  · have hpos : r.posAt (t + 1) j = r.posAt t j := by
      show ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1
      rw [hc]
    have hcl : colAt r (t + 1) j = colAt r t j := by
      show ((r.state (t + 1)).conf j).1.2 = ((r.state t).conf j).1.2
      rw [hc]
    obtain ⟨hp1, hc1, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) j _ _ hp
    rw [hp1, hc1, hpos, hcl] at htg
    have htgt : tgt r (t + 1) j = r.posAt t j := by
      rw [htg]
      exact hs σ hσ _
    exact lp_sep_stay r t j l hjl hpos htgt (hinv j l (Ne.symm hl))
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

/-- `S2Pre` holds on the whole prefix (a `PostQ` time would give a ready time). -/
theorem lp_s2 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (i b : Fin k)
    (t : ℕ) (hP : ∀ s ≤ t, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s)
    (hnr : ∀ s ≤ t, ¬ ReadyS1 r s) : ∀ s ≤ t, S2Pre inst r i b s := by
  intro s hs
  rcases (hP s hs).2.2 with h | ⟨x, y, t₀, -, ht₀, -, hall⟩
  · exact h.1
  · exact absurd (readyS1_of_readyW r x y t₀ (hall t₀ le_rfl ht₀).1) (hnr t₀ (ht₀.trans hs))

/-- The snapshot taken by an idle *Look* at `t` is the configuration at `t` (copied from
`PhaseCertLookS1OffSecond.os_snap`). -/
theorem lp_snap {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i : Fin k) (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state (t + 1)).phase i = .looked adv cf) :
    cf = fun j => (r.posAt t j, colAt r t j) :=
  MobilityMatters.Survey.MutualVisibility.Shared.LookSnap.look_snap r t i hev hidle adv cf hph

/-- **The computing case of an off/mid *Look*** (the robot now holds its snapshot). -/
theorem lp_off_looked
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
    (hcol : colAt r t j = cOff ∨ colAt r t j = cMid)
    (hQ : ∀ s ≤ t, PhaseCertS2Step.SQ inst r i b s) (hS2 : ∀ s ≤ t, S2Pre inst r i b s)
    (hc : (r.state (t + 1)).conf j = (r.state t).conf j)
    (hp : (r.state (t + 1)).phase j = .looked (r.adv t) (r.state t).seen)
    (l : Fin k) (hl : l ≠ j) : SepAt r (t + 1) j l := by
  have hnr : ∀ s ≤ t, ¬ ReadyS1 r s := hpre.2
  have hinv : Inv r t := (hP t le_rfl).1
  have hjl := lp_other r t j l hev hl
  have hpos : r.posAt (t + 1) j = r.posAt t j := by
    show ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1
    rw [hc]
  have hcl : colAt r (t + 1) j = colAt r t j := by
    show ((r.state (t + 1)).conf j).1.2 = ((r.state t).conf j).1.2
    rw [hc]
  have hview : gviewF (r.state t).seen j = viewAt r t j := by
    rw [lp_snap r t j hev hidle _ _ hp]
    rfl
  obtain ⟨hp1, hc1, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) j _ _ hp
  rw [hp1, hc1, hpos, hcl, hview] at htg
  have htg' : tgt r (t + 1) j = flipX σ (bRule (flipX σ (r.posAt t j)) (colAt r t j)
      (flipO σ (viewAt r t j))).2 := by
    rw [htg, gRule_eq]
  have hO : flipO σ (viewAt r t j) =
      (gviewF (r.state t).seen j).image (fun x => (flipX σ x.1, x.2)) := by
    rw [hview]
    rfl
  rcases lp_off_rule_cases (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ (viewAt r t j)) hcol with
    hs | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · have htgt : tgt r (t + 1) j = r.posAt t j := by
      rw [htg', hs, Bridge.fb_flip_flip hσ]
    exact lp_sep_stay r t j l hjl hpos htgt (hinv j l (Ne.symm hl))
  · exact PhaseCertS2LookPreVdest.vdest_pre k inst hk hinj hfat r d hadm i htop b hbi hfirst
      t j hP hev hidle hpre _ _ hp σ hσ _ _ rfl hO h2 h1 h3 h4 h5 (by rw [htg', h6]) l hl
  · have hjib : j = i ∨ j = b := by
      by_contra hn
      obtain ⟨hni, hnb⟩ := not_or.1 hn
      apply PhaseCertS2NoEntPre.noent_pre k inst hk hinj hfat r d hadm i htop b hbi hfirst t hP
        j hni hnb hev hidle (by rw [h2]; decide) σ hσ hpre
      have hb := lp_b4_col (flipX σ (r.posAt t j)) (flipO σ (viewAt r t j)) h1 h3 h4 h5
      have hg : (gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).1 = cVmove := by
        rw [gRule_eq, h2]
        exact hb
      rw [hg]
      decide
    exact PhaseCertS2LookPreSecond.second_pre k inst hk hinj hfat r d hadm i htop b hbi hfirst
      t j hP hev hidle hpre hjib _ _ hp σ hσ _ _ rfl hO h2 h1 h3 h4 h5 (by rw [htg', h6]) l hl
  · exact absurd h1.1
      (PhaseCertS2Step.s2_notwo htop (hQ t le_rfl) (hS2 t le_rfl) (hnr t le_rfl) j σ)
  · exact absurd h1.1
      (PhaseCertS2Step.s2_notwo htop (hQ t le_rfl) (hS2 t le_rfl) (hnr t le_rfl) j σ)


/-- pre-ready Look of an `off`/`mid` robot. -/
theorem look_pre_off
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
    (hcol : (colAt r t j = cOff ∨ colAt r t j = cMid)) (hpre : S2Pre inst r i b t ∧ ∀ s ≤ t, ¬ ReadyS1 r s) :
    ∀ l, l ≠ j → SepAt r (t + 1) j l := by
  intro l hl
  have hnr : ∀ s ≤ t, ¬ ReadyS1 r s := hpre.2
  have hS2 := lp_s2 r i b t hP hnr
  have hsep : ∀ s ≤ t, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y) :=
    fun s hs => sep_of_inv r s (hP s hs).1
  have hQ := PhaseCertS2Step.s2_q_all inst r d hadm i b htop hbi t hS2 hsep hnr
  have hinv : Inv r t := (hP t le_rfl).1
  have hjl := lp_other r t j l hev hl
  rcases si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl with
    ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · have hpos : r.posAt (t + 1) j = r.posAt t j := (si_tgt_congr r t j hc hp).1
    have htgt : tgt r (t + 1) j = r.posAt t j := by
      have h2 : tgt r (t + 1) j = r.posAt (t + 1) j := by
        unfold tgt
        rw [hp, hidle]
      rw [h2, hpos]
    exact lp_sep_stay r t j l hjl hpos htgt (hinv j l (Ne.symm hl))
  · exact lp_off_looked k inst hk hinj hfat r d hadm i htop b hbi hfirst t j hP hev hidle hpre
      hcol hQ hS2 hc hp l hl
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

/-- pre-ready Look of any other robot. -/
theorem look_pre_lead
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
    (hcol : ¬ (colAt r t j = cOff ∨ colAt r t j = cMid)) (hpre : S2Pre inst r i b t ∧ ∀ s ≤ t, ¬ ReadyS1 r s) :
    ∀ l, l ≠ j → SepAt r (t + 1) j l := by
  intro l hl
  have hnr : ∀ s ≤ t, ¬ ReadyS1 r s := hpre.2
  have hS2 := lp_s2 r i b t hP hnr
  have hsep : ∀ s ≤ t, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y) :=
    fun s hs => sep_of_inv r s (hP s hs).1
  have hQ := PhaseCertS2Step.s2_q_all inst r d hadm i b htop hbi t hS2 hsep hnr
  have hinv : Inv r t := (hP t le_rfl).1
  have hent : Entrants r {i, b} t := (hP t le_rfl).2.1
  have hno : NoEntryRule r {i, b} t := by
    intro m hm l' hl' hevm hidm hcm σ hσ
    have hl'i : l' ≠ i := fun h => hl' (by simp [h])
    have hl'b : l' ≠ b := fun h => hl' (by simp [h])
    exact PhaseCertS2NoEntPre.noent_pre k inst hk hinj hfat r d hadm i htop b hbi hfirst m
      (fun s hs => hP s (hs.trans hm)) l' hl'i hl'b hevm hidm hcm σ hσ
      ⟨hS2 m hm, fun s hs => hnr s (hs.trans hm)⟩
  have hjib : colAt r t j ∈ candFam ∪ pivFam → j = i ∨ j = b := by
    intro hc
    by_contra hn
    obtain ⟨hni, hnb⟩ := not_or.1 hn
    exact hent t le_rfl j (by simp [hni, hnb]) hc
  rcases PhaseCertS2Step.s2_cases (hQ t le_rfl j).1 with h | h | h | h | h | h | h
  · exact absurd (Or.inl h) hcol
  · exact absurd (Or.inr h) hcol
  · exfalso
    by_cases hji : j = i
    · subst hji
      exact (PhaseCertS2NoEntPre.nep_ni inst r d hadm j b htop t hS2 hQ t le_rfl).1 h
    · exact ((hQ t le_rfl j).2.2.2.2.1 hji).1 h
  · exact PhaseCertS2LookPreLead.lead_pre k inst hk hinj hfat r d hadm i htop b hbi hfirst t j hP
      hev hidle hpre hno (hjib (by rw [h]; decide)) (Or.inl h) l hl
  · exact PhaseCertS2LookPreLead.lead_pre k inst hk hinj hfat r d hadm i htop b hbi hfirst t j hP
      hev hidle hpre hno (hjib (by rw [h]; decide)) (Or.inr h) l hl
  · exact lp_stay_look inst r d hadm t j l hinv hev hidle hl
      (fun σ hσ O => by
        show flipX σ (bRule (flipX σ (r.posAt t j)) (colAt r t j)
          (O.image (fun x => (flipX σ x.1, x.2)))).2 = r.posAt t j
        rw [lp_stay_bRule _ _ _ (Or.inl h)]
        exact Bridge.fb_flip_flip hσ _)
  · exact lp_stay_look inst r d hadm t j l hinv hev hidle hl
      (fun σ hσ O => by
        show flipX σ (bRule (flipX σ (r.posAt t j)) (colAt r t j)
          (O.image (fun x => (flipX σ x.1, x.2)))).2 = r.posAt t j
        rw [lp_stay_bRule _ _ _ (Or.inr (Or.inl h))]
        exact Bridge.fb_flip_flip hσ _)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2LookPre
