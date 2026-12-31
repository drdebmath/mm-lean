module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertOffShared
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.UpAngleFeas
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyOffAlign
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Dodge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1OffVdest
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1OffSecond
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1OffAlign

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertLookS1Off (piece of #3798)

**To prove** `look_off_s1`: on every admitted run of case S1, an idle *Look* of an `off`/`mid` robot, given the prefix certificate, keeps its new reservation separated from every other one ([Bhagat2024Fat] §3.2–3.7, Lemma 3.8).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.8 (case S1, `off`/`mid`) | `look_off_s1` | PROVED, using `vdest_s1` (#3847), `second_s1` (#3848), `align_post` (#3849) and `PhaseCertLookS1Dodge.dodge_post` (#3815), all without `sorry` |

Proof (hub task #3812): the five branches of `off_rule_cases` (in `PhaseCertOffShared`; a
copy from `SafetyOff`, whose closure is too large). *Stay*: `sep_stay` (in `PhaseCertOffShared`). *vDest* and *second pivot*: the pieces
`PhaseCertLookS1OffVdest.vdest_s1`, `PhaseCertLookS1OffSecond.second_s1`. *Dodge* and *align*:
before the first ready time a two-pivot view contradicts `g_no_two` (`pre_no_two`, copied from
`PhaseCertLookS1`); after it (`PostQ`) the dodge clause is `dodge_post` and the separation is
`dodge_sep` (the geometry of `SafetyOffDodge.look_off_dodge`, copied with the clause as a
hypothesis); the align clause is the piece `PhaseCertLookS1OffAlign.align_post` and the separation
is `SafetyOffAlign.look_off_align`.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Off

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertOffShared

theorem pre_no_two {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (t : ℕ) (i : Fin k)
    (hG : G inst r Y a b t) (hn : ¬ ReadyS1 r t)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase i = .looked adv cf)
    (σ : ℝ) : ¬ TwoPiv ((gviewF cf i).image (fun x => (flipX σ x.1, x.2))) := by
  rw [look_snap r t i hev hidle adv cf hph]
  exact g_no_two hG hS.1 hn i σ

/-- **look_off_dodge** (see the module docstring). -/
theorem dodge_sep (k : ℕ) (inst : PlaneInstance k) (_hk : 3 ≤ k)
    (_hinj : Function.Injective inst.start) (_hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (_hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k) (hinv : ∀ s ≤ t, Inv r s)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (a : PlaneAdv k) (cf : Fin k → P × Col) (_hph : (r.state (t + 1)).phase i = .looked a cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hp : p = flipX σ (r.posAt t i))
    (hO : O = (gviewF cf i).image (fun x => (flipX σ x.1, x.2)))
    (_hcol : colAt r t i = cOff ∨ colAt r t i = cMid)
    (_htwo : TwoPiv O ∧ p 1 < pY O) (hsec : p 1 = secY O) (_hboth : BothPivot O)
    (hsel : DodgeSel p O)
    (htgt : tgt r (t + 1) i = flipX σ (upDest' p O (sgn (p 0 - cx O)) 3))
    (hgap : 5 < pY O - secY O)
    (hready : ∀ j, j ≠ i → ∀ q ∈ res r (t + 1) j, (flipX σ q) 1 < pY O →
        (upDest' p O (sgn (p 0 - cx O)) 3 0 - p 0) * ((flipX σ q) 0 - p 0) +
            (upDest' p O (sgn (p 0 - cx O)) 3 1 - p 1) * ((flipX σ q) 1 - p 1) ≤ 0 ∨
          6 < dist (flipX σ q) p ∨
          sgn (p 0 - cx O) * ((flipX σ q) 0 - p 0) < -2 ∨
          (sgn (p 0 - cx O) * ((flipX σ q) 0 - p 0) ≤ -2 ∧
            0 < sgn (p 0 - cx O) * (upDest' p O (sgn (p 0 - cx O)) 3 0 - p 0)) ∨
          ∀ z ∈ segment ℝ p (upDest' p O (sgn (p 0 - cx O)) 3), 2 < dist z (flipX σ q)) :
    ∀ j, j ≠ i → SepAt r (t + 1) i j := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs : sgn (p 0 - cx O) = 1 ∨ sgn (p 0 - cx O) = -1 := od_sgn _ hsel.1
  have hs2 : sgn (p 0 - cx O) * sgn (p 0 - cx O) = 1 := by
    rcases hs with h | h <;> rw [h] <;> norm_num
  obtain ⟨hw1, hw0, hw4⟩ := od_up p O _ hs
  have htgt0 : tgt r t i = r.posAt t i := by unfold tgt; rw [hidle]
  have hpos1 : r.posAt (t + 1) i = r.posAt t i := by
    have h := si_pos_mem r t i
    unfold res at h
    rw [htgt0, segment_same] at h
    exact h
  intro j hji
  have hnlj : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    rintro ⟨h1, -⟩
    rw [hev] at h1
    cases h1
    exact hji rfl
  obtain ⟨hsub, hback⟩ := si_res_step r t j hnlj
  have hsep := hinv t le_rfl i j (Ne.symm hji)
  intro z hz q hq
  have hq' := hsub hq
  have hd := hsep (r.posAt t i) (by unfold res; rw [htgt0]; exact left_mem_segment ℝ _ _) q hq'
  unfold res at hz
  rw [hpos1, htgt] at hz
  obtain ⟨a', b, ha, hb, hab, rfl⟩ := hz
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · subst hb0
    obtain rfl : a' = 1 := by linarith
    simp only [one_smul, zero_smul, add_zero]
    obtain ⟨h2, hor⟩ := hd
    refine ⟨h2, ?_⟩
    rcases hor with ⟨-, hqj⟩ | hlt
    · left
      refine ⟨hpos1.symm, ?_⟩
      rw [hback (by rw [← hqj]; exact hq)]
      exact hqj
    · right
      exact hlt
  · obtain rfl : a' = 1 - b := by linarith
    suffices hf : 4 < dist (flipX σ ((1 - b) • r.posAt t i + b • flipX σ
        (upDest' p O (sgn (p 0 - cx O)) 3))) (flipX σ q) ^ 2 by
      rw [od_dflip2 hσ2] at hf
      have h2 : 2 < dist ((1 - b) • r.posAt t i + b • flipX σ
          (upDest' p O (sgn (p 0 - cx O)) 3)) q := by
        nlinarith [dist_nonneg (x := (1 - b) • r.posAt t i + b • flipX σ
          (upDest' p O (sgn (p 0 - cx O)) 3)) (y := q)]
      exact ⟨h2.le, Or.inr h2⟩
    rw [od_flip_comb, ← hp, Bridge.fb_flip_flip hσ]
    have hR := hready j hji q hq
    set w := upDest' p O (sgn (p 0 - cx O)) 3 with hw
    set s := sgn (p 0 - cx O) with hs_def
    set qf := flipX σ q with hqf
    clear_value w s qf
    have hZ0 : ((1 - b) • p + b • w) 0 = p 0 + b * (w 0 - p 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hZ1 : ((1 - b) • p + b • w) 1 = p 1 + b * (w 1 - p 1) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hD : dist ((1 - b) • p + b • w) qf ^ 2 =
        (p 0 + b * (w 0 - p 0) - qf 0) ^ 2 + (p 1 + b * (w 1 - p 1) - qf 1) ^ 2 := by
      rw [od_dsq, hZ0, hZ1]
    have hPq : 4 ≤ (p 0 - qf 0) ^ 2 + (p 1 - qf 1) ^ 2 := by
      have h1 : dist p qf ^ 2 = dist (r.posAt t i) q ^ 2 := by
        rw [hp, hqf, od_dflip2 hσ2]
      rw [od_dsq] at h1
      rw [h1]
      nlinarith [hd.1]
    have hb1 : b ≤ 1 := by linarith
    rw [hD]
    by_cases hhi : pY O ≤ qf 1
    · have e : 2 < qf 1 - (p 1 + b * (w 1 - p 1)) := by
        rw [hw1]
        have e3 : b * (p 1 + 3 - p 1) = 3 * b := by ring
        rw [e3]
        linarith
      have e4 : 4 < (p 1 + b * (w 1 - p 1) - qf 1) ^ 2 := by
        have h5 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 2) e
        have h6 : (p 1 + b * (w 1 - p 1) - qf 1) ^ 2 =
            (qf 1 - (p 1 + b * (w 1 - p 1))) * (qf 1 - (p 1 + b * (w 1 - p 1))) := by ring
        rw [h6]; linarith
      linarith [sq_nonneg (p 0 + b * (w 0 - p 0) - qf 0)]
    · rcases hR (not_le.1 hhi) with h1 | h1 | h1 | ⟨h1, h1'⟩ | h1
      · have e : (p 0 + b * (w 0 - p 0) - qf 0) ^ 2 + (p 1 + b * (w 1 - p 1) - qf 1) ^ 2 =
            ((p 0 - qf 0) ^ 2 + (p 1 - qf 1) ^ 2) -
              2 * b * ((w 0 - p 0) * (qf 0 - p 0) + (w 1 - p 1) * (qf 1 - p 1)) +
              b ^ 2 * ((w 0 - p 0) ^ 2 + (w 1 - p 1) ^ 2) := by ring
        rw [e, hw1]
        have hb2 : 0 < b ^ 2 := by positivity
        have e9 : (p 1 + 3 - p 1) ^ 2 = 9 := by ring
        rw [e9]
        have h3 : 0 < b ^ 2 * ((w 0 - p 0) ^ 2 + 9) :=
          mul_pos hb2 (by linarith [sq_nonneg (w 0 - p 0)])
        have h4 := mul_nonneg hbpos.le (neg_nonneg.2 h1)
        rw [hw1] at h4
        linarith
      · have hfar : 36 < (qf 0 - p 0) ^ 2 + (qf 1 - p 1) ^ 2 := by
          rw [← od_dsq, sq]
          have h5 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 6) h1
          linarith
        have hnear : dist ((1 - b) • p + b • w) p ^ 2 ≤ 13 := by
          rw [od_dsq, hZ0, hZ1, hw1]
          have e : (p 0 + b * (w 0 - p 0) - p 0) ^ 2 + (p 1 + b * (p 1 + 3 - p 1) - p 1) ^ 2
              = b ^ 2 * ((w 0 - p 0) ^ 2 + 9) := by ring
          rw [e]
          have hb2 : b ^ 2 ≤ 1 := pow_le_one₀ hb hb1
          calc b ^ 2 * ((w 0 - p 0) ^ 2 + 9) ≤ 1 * (4 + 9) :=
                mul_le_mul hb2 (by linarith) (by positivity) (by norm_num)
            _ = 13 := by norm_num
        have hn4 : dist ((1 - b) • p + b • w) p < 4 := by
          by_contra hc
          push Not at hc
          have h5 := mul_self_le_mul_self (by norm_num) hc
          rw [sq] at hnear
          linarith
        have hq6 : 6 < dist qf p := h1
        have htri := dist_triangle qf ((1 - b) • p + b • w) p
        have h2 : 2 < dist ((1 - b) • p + b • w) qf := by
          linarith [dist_comm qf ((1 - b) • p + b • w)]
        rw [← hD, sq]
        have h5 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 2) h2
        linarith
      · have e : 2 < s * (p 0 + b * (w 0 - p 0) - qf 0) := by
          have : s * (p 0 + b * (w 0 - p 0) - qf 0) = b * (s * (w 0 - p 0)) - s * (qf 0 - p 0) := by
            ring
          rw [this]
          linarith [mul_nonneg hbpos.le hw0]
        have e2 : (s * (p 0 + b * (w 0 - p 0) - qf 0)) ^ 2 = (p 0 + b * (w 0 - p 0) - qf 0) ^ 2 := by
          linear_combination ((p 0 + b * (w 0 - p 0) - qf 0) ^ 2) * hs2
        have e4 : 4 < (s * (p 0 + b * (w 0 - p 0) - qf 0)) ^ 2 := by
          rw [sq]
          have h5 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 2) e
          linarith
        linarith [sq_nonneg (p 1 + b * (w 1 - p 1) - qf 1)]
      · have e : 2 < s * (p 0 + b * (w 0 - p 0) - qf 0) := by
          have : s * (p 0 + b * (w 0 - p 0) - qf 0) = b * (s * (w 0 - p 0)) - s * (qf 0 - p 0) := by
            ring
          rw [this]
          linarith [mul_pos hbpos h1']
        have e2 : (s * (p 0 + b * (w 0 - p 0) - qf 0)) ^ 2 = (p 0 + b * (w 0 - p 0) - qf 0) ^ 2 := by
          linear_combination ((p 0 + b * (w 0 - p 0) - qf 0) ^ 2) * hs2
        have e4 : 4 < (s * (p 0 + b * (w 0 - p 0) - qf 0)) ^ 2 := by
          rw [sq]
          have h5 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 2) e
          linarith
        linarith [sq_nonneg (p 1 + b * (w 1 - p 1) - qf 1)]
      · have h2 := h1 ((1 - b) • p + b • w) ⟨1 - b, b, by linarith, hbpos.le, by ring, rfl⟩
        rw [← hD]
        nlinarith

/-- **Off/mid *Look*s of case S1** are safe given the prefix certificate. -/
theorem look_off_s1 : LookSafeS1 (fun c => c = cOff ∨ c = cMid) := by
  intro k inst hk hinj hfat r d hadm Y a b hS t i hcert hev hidle hcol j hj
  have hinv : ∀ s ≤ t, Inv r s := fun s hs => (hcert s hs).1
  have hjl : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    intro h
    have h1 := h.1
    rw [hev] at h1
    cases h1
    exact hj rfl
  rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
    ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · have hpos : r.posAt (t + 1) i = r.posAt t i := (si_tgt_congr r t i hc hp).1
    have htgt : tgt r (t + 1) i = r.posAt t i := by
      have h2 : tgt r (t + 1) i = r.posAt (t + 1) i := by
        unfold tgt
        rw [hp, hidle]
      rw [h2, hpos]
    exact sep_stay r t i j hjl hpos htgt (hinv t le_rfl i j (Ne.symm hj))
  · have hpos : r.posAt (t + 1) i = r.posAt t i := by
      show ((r.state (t + 1)).conf i).1.1 = ((r.state t).conf i).1.1
      rw [hc]
    have hcl : colAt r (t + 1) i = colAt r t i := by
      show ((r.state (t + 1)).conf i).1.2 = ((r.state t).conf i).1.2
      rw [hc]
    obtain ⟨hp1, hc1, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) i _ _ hp
    rw [hp1, hc1, hpos, hcl] at htg
    have htg' : tgt r (t + 1) i = flipX σ (bRule (flipX σ (r.posAt t i)) (colAt r t i)
        ((gviewF (r.state t).seen i).image (fun x => (flipX σ x.1, x.2)))).2 := htg
    rcases off_rule_cases (flipX σ (r.posAt t i)) (colAt r t i)
        ((gviewF (r.state t).seen i).image (fun x => (flipX σ x.1, x.2))) hcol with
      hs | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩ |
        ⟨h1, h2, h3, h4, h5⟩
    · have htgt : tgt r (t + 1) i = r.posAt t i := by
        rw [htg', hs, Bridge.fb_flip_flip hσ]
      exact sep_stay r t i j hjl hpos htgt (hinv t le_rfl i j (Ne.symm hj))
    · exact PhaseCertLookS1OffVdest.vdest_s1 k inst hk hinj hfat r d hadm Y a b hS t i hcert
        hev hidle _ _ hp σ hσ _ _ rfl rfl h2 h1 h3 h4 h5 (by rw [htg', h6]) j hj
    · exact PhaseCertLookS1OffSecond.second_s1 k inst hk hinj hfat r d hadm Y a b hS t i hcert
        hev hidle _ _ hp σ hσ _ _ rfl rfl h2 h1 h3 h4 h5 (by rw [htg', h6]) j hj
    · rcases (hcert t le_rfl).2.2 with ⟨hG, hn⟩ | hpost
      · exact absurd h1.1 (pre_no_two r Y a b hS t i hG (hn t le_rfl) hev hidle _ _ hp σ)
      · obtain ⟨hgap, hready⟩ := PhaseCertLookS1Dodge.dodge_post k inst hk hinj hfat r d hadm
          Y a b hS t i hcert hpost hev hidle _ _ hp σ hσ _ _ rfl rfl hcol h1 h2 h3 h4
          (by rw [htg', h5])
        exact dodge_sep k inst hk hinj hfat r d hadm t i hinv hev hidle _ _ hp σ hσ _ _ rfl rfl
          hcol h1 h2 h3 h4 (by rw [htg', h5]) hgap hready j hj
    · rcases (hcert t le_rfl).2.2 with ⟨hG, hn⟩ | hpost
      · exact absurd h1.1 (pre_no_two r Y a b hS t i hG (hn t le_rfl) hev hidle _ _ hp σ)
      · obtain ⟨hgap, hahead⟩ := PhaseCertLookS1OffAlign.align_post k inst hk hinj hfat r d hadm
          Y a b hS t i hcert hpost hev hidle _ _ hp σ hσ _ _ rfl rfl hcol h1 h2 h3 h4
          (by rw [htg', h5])
        exact SafetyOffAlign.look_off_align k inst hk hinj hfat r d hadm t i hinv hev hidle _ _
          hp σ hσ _ _ rfl rfl hcol h1 h2 h3 h4 (by rw [htg', h5]) hgap hahead j hj
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he


end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Off
