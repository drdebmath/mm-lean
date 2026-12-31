module

public import MobilityMatters.Survey.MutualVisibility.Shared.LookSnap
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyStay
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Off
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Lead
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Arr
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Dodge

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertLookS1 (piece of #3721)

[Bhagat2024Fat] §3.2–3.7, collision freedom (Lemma 3.8), case S1, in prefix form.  **To prove**
(1) `look_s1 : LookSafeS1 (fun _ => True)`: on every admitted run of case S1 (`S1Config inst Y a b`:
`Y` the topmost start line, `a`, `b` its ends), an idle *Look* at `t` of any robot, given `Inv`
and `PhaseQ (G inst r Y a b) r a b` at every `s ≤ t`, leaves its new reservation separated from
every other one at `t + 1`.  `LookSafeS1` is the run-indexed form of `SafetyInv.LookSafe` (it
resolves the uniform-`Q` mismatch of `LookSafeQ`); the `Q`-free pieces enter through
`lookSafeS1_of_lookSafe` (`SafetyOff.look_off` etc. may NOT be imported if they reach `Safety`;
re-prove or restate their statements here); the pieces that need the certificate
(`SafetyCandVertLow*`, `SafetyOffDodge*`) read it from `PhaseQ`: `phaseQ_entrants` (R1,
`cand_one_piv_of_entrants` for #3689), `g_hpos`/`g_unmoved`/`g_hcm` before the ready time (R2/R3),
`phaseQ_post` after it (R4).
(2) `off_dodge_ready_s1`: the dodge-*Look* clause of #3628 (`SafetyOffDodgeReady.off_dodge_ready`)
as a prefix-only lemma: the same conclusion from the certificate up to `t` (before the ready time a
two-pivot view is refuted by `g_no_two`; after it `phaseQ_post` gives `ArrInvW` on `[t₀, t]`,
in the shape of `ArrangedStepLook.step_look_bounded`).  No import of `Safety`, `SepAll`,
`PivotsS1Inv` or the `Entrants*` consumers; split by colour if needed.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2–3.7, Lemma 3.8 (case S1) | `look_s1` | PROVED from the pieces #3812 (`look_off_s1`), #3813 (`look_lead_s1`), #3814 (`look_arr_s1`), all without `sorry`; the colours that never move enter through `lookSafeS1_of_lookSafe SafetyStay.look_stay` |
| [Bhagat2024Fat] §3.2–3.7, Lemma 3.8 (case S1) | `off_dodge_ready_s1` | PROVED: pre-ready case refuted (`look_snap`, `g_no_two`); post-ready case by #3815 (`dodge_post`), without `sorry` |

Both theorems have the prefix certificate (`Inv` and `PhaseQ` up to `t`) as hypothesis, as the brief
asks; they are steps of Lemma 3.8, not the lemma itself.

Statement of `off_dodge_ready_s1`: the dodge target is `upDest'` (positive lean, #4037, coordinator
decision 400) in place of `upDest` of the first stub, and clause (h) has a fifth alternative, that
the whole leg stays more than `2` from the reserved point.

Split (#3798): the nine colour classes of `Safety.col_cases` (copied as `col_cases_s1`) are grouped
into off/mid (#3812), leaders `cand`/`vertical move`/`horizontal move` (#3813), arranged phase
`align 1`/`mv1`–`mv3`/`expansion`/`vertex` (#3814) and the never-moving colours (`SafetyStay`, done).
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- Every colour lies in one of the move classes (as `Safety.col_cases`). -/
theorem col_cases_s1 (c : Col) :
    (c = cOff ∨ c = cMid) ∨ (c = cCand ∨ c = cVmove ∨ c = cHmove) ∨
      ((c = cAlign1 ∨ c = cAlign1o) ∨ (c = cMv1 ∨ c = cMv2 ∨ c = cMv3) ∨ c = cExpansion ∨ c = cVertex) ∨
      (c = cAmove ∨ c = cPivot ∨ c = cPrefree ∨ c = cFree ∨ c = cPemove ∨ c = cExpanded ∨ c = cEmove ∨
        c = cAlign2 ∨ c = cMv4) := by
  revert c
  decide

/-- **P4 (1)**: every idle *Look* of case S1 is safe given the prefix certificate. -/
theorem look_s1 : LookSafeS1 (fun _ => True) := by
  intro k inst hk hinj hfat r d hadm Y a b hS t i h he hi _ j hj
  rcases col_cases_s1 (colAt r t i) with hc | hc | hc | hc
  · exact PhaseCertLookS1Off.look_off_s1 k inst hk hinj hfat r d hadm Y a b hS t i h he hi hc j hj
  · exact PhaseCertLookS1Lead.look_lead_s1 k inst hk hinj hfat r d hadm Y a b hS t i h he hi hc
      j hj
  · exact PhaseCertLookS1Arr.look_arr_s1 k inst hk hinj hfat r d hadm Y a b hS t i h he hi hc j hj
  · exact lookSafeS1_of_lookSafe _ SafetyStay.look_stay k inst hk hinj hfat r d hadm Y a b hS t i
      h he hi hc j hj

/-- The snapshot taken by an idle *Look* at `t` is the configuration at `t`. -/
theorem look_snap {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i : Fin k) (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state (t + 1)).phase i = .looked adv cf) :
    cf = fun j => (r.posAt t j, colAt r t j) :=
  MobilityMatters.Survey.MutualVisibility.Shared.LookSnap.look_snap r t i hev hidle adv cf hph

/-- Before the first ready time a snapshot taken by an idle *Look* never shows two pivots. -/
theorem pre_no_two {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (t : ℕ) (i : Fin k)
    (hG : G inst r Y a b t) (hn : ¬ ReadyS1 r t)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase i = .looked adv cf)
    (σ : ℝ) : ¬ TwoPiv ((gviewF cf i).image (fun x => (flipX σ x.1, x.2))) := by
  rw [look_snap r t i hev hidle adv cf hph]
  exact g_no_two hG hS.1 hn i σ

/-- **P4 (2)**: the dodge-*Look* clause (g)/(h) of #3628, prefix form, case S1. -/
theorem off_dodge_ready_s1 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (t : ℕ) (i : Fin k)
    (hcert : ∀ s ≤ t, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase i = .looked adv cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hp : p = flipX σ (r.posAt t i))
    (hO : O = (gviewF cf i).image (fun x => (flipX σ x.1, x.2)))
    (hcol : colAt r t i = cOff ∨ colAt r t i = cMid)
    (htwo : TwoPiv O ∧ p 1 < pY O) (hsec : p 1 = secY O) (hboth : BothPivot O)
    (hsel : DodgeSel p O)
    (htgt : tgt r (t + 1) i = flipX σ (upDest' p O (sgn (p 0 - cx O)) 3)) :
    5 < pY O - secY O ∧
      ∀ j, j ≠ i → ∀ q ∈ res r (t + 1) j, (flipX σ q) 1 < pY O →
        (upDest' p O (sgn (p 0 - cx O)) 3 0 - p 0) * ((flipX σ q) 0 - p 0) +
            (upDest' p O (sgn (p 0 - cx O)) 3 1 - p 1) * ((flipX σ q) 1 - p 1) ≤ 0 ∨
          6 < dist (flipX σ q) p ∨
          sgn (p 0 - cx O) * ((flipX σ q) 0 - p 0) < -2 ∨
          (sgn (p 0 - cx O) * ((flipX σ q) 0 - p 0) ≤ -2 ∧
            0 < sgn (p 0 - cx O) * (upDest' p O (sgn (p 0 - cx O)) 3 0 - p 0)) ∨
          ∀ z ∈ segment ℝ p (upDest' p O (sgn (p 0 - cx O)) 3), 2 < dist z (flipX σ q) := by
  rcases (hcert t le_rfl).2.2 with ⟨hG, hn⟩ | hpost
  · exfalso
    exact pre_no_two r Y a b hS t i hG (hn t le_rfl) hev hidle adv cf hph σ
      (by rw [← hO]; exact htwo.1)
  · exact PhaseCertLookS1Dodge.dodge_post k inst hk hinj hfat r d hadm Y a b hS t i hcert hpost
      hev hidle adv cf hph σ hσ p O hp hO hcol htwo hsec hboth hsel htgt

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1
