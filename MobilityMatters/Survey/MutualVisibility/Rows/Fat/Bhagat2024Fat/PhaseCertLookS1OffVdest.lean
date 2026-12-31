module

public import MobilityMatters.Survey.MutualVisibility.Shared.LookSnap
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryTopB1
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyOffVdestPos

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertLookS1OffVdest (piece of #3812)

**To prove** `vdest_s1`: on every admitted run of case S1, given `Inv` and the prefix certificate
`PhaseQ (G inst r Y a b) r a b` up to `t`, the vertical move `vDest` of an `off` robot (first branch of `selectRule`) at an idle *Look* at `t`
([Bhagat2024Fat] §3.2–3.7, Lemma 3.8).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.8 (case S1) | `vdest_s1` | PROVED |

Status (hub task #3847): `vdest_s1` PROVED; the case cannot occur in S1.  The branch needs
`aboveS p O = ∅` and `lineS p O = ∅`.  `SafetyOffVdestPos.vdest_pos_low` turns the first
condition into "no robot is above `i` at `t`".  After the first ready time (`PostQ`) both pivots
lie on `L_p` (`PivPart`) and an `off` robot lies below `L_p` (`RestPart`): a contradiction.
Before it (`G` at `t`) an end other than `i` lies at a height of at least `Y`.  So `i` and every
robot are on or below the topmost line `Y`, every robot is at its start, and `i` is on `Y`.
`PhaseCertNoEntryTopB1.tb1_side` then gives a seen robot of `i`'s line, contradicting `lineS p O = ∅`
(`EntryRule.er_line`).  Imports: the core, `PhaseCertNoEntryTopB1`, `SafetyOffVdestPos`.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1OffVdest

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- The snapshot of an idle *Look* is the configuration at that time (as `PhaseCertLookS1.look_snap`). -/
theorem vd_snap {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i : Fin k) (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state (t + 1)).phase i = .looked adv cf) :
    cf = fun j => (r.posAt t j, colAt r t j) :=
  MobilityMatters.Survey.MutualVisibility.Shared.LookSnap.look_snap r t i hev hidle adv cf hph

theorem vdest_s1 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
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
    (hcol : colAt r t i = cOff)
    (hnot : ¬ (TwoPiv O ∧ p 1 < pY O))
    (habove : aboveS p O = ∅) (hcols : ∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)
    (hline : lineS p O = ∅)
    (htgt : tgt r (t + 1) i = flipX σ (vDest p O)) :
    ∀ j, j ≠ i → SepAt r (t + 1) i j := by
  exfalso
  have hinv : ∀ s ≤ t, Inv r s := fun s hs => (hcert s hs).1
  have hA := SafetyOffVdestPos.vdest_pos_low k inst hk hinj hfat r d hadm t i hinv hev hidle adv
    cf hph σ hσ p O hp hO hcol hnot habove hcols hline
  rcases (hcert t le_rfl).2.2 with ⟨hG, -⟩ | ⟨x, y, t₀, -, ht₀, -, hW⟩
  · -- before the first ready time
    have hend : ∀ e, (e = a ∨ e = b) → Y ≤ r.posAt t e 1 ∧
        (r.posAt t e 1 ≤ Y → r.posAt t e = inst.start e) := by
      intro e he
      have hYe : inst.start e 1 = Y := by
        rcases he with rfl | rfl
        · exact hS.2.2.1
        · exact hS.2.2.2.1
      rcases (hG e).2 he with ⟨-, hpe, -⟩ | ⟨-, h1, h2, -⟩ | ⟨-, h1, -⟩
      · exact ⟨by rw [hpe, hYe], fun _ => hpe⟩
      · exact ⟨h1, h2⟩
      · exact ⟨by linarith, fun h => absurd h (by linarith)⟩
    have hiY : r.posAt t i = inst.start i := by
      by_cases hia : i = a
      · subst hia
        rcases (hG i).2 (Or.inl rfl) with ⟨-, hpe, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact hpe
        · rw [hcol] at h; exact absurd h (by decide)
        · rw [hcol] at h; rcases h with h | h | h <;> exact absurd h (by decide)
      · by_cases hib : i = b
        · subst hib
          rcases (hG i).2 (Or.inr rfl) with ⟨-, hpe, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · exact hpe
          · rw [hcol] at h; exact absurd h (by decide)
          · rw [hcol] at h; rcases h with h | h | h <;> exact absurd h (by decide)
        · exact g_unmoved hG i hia hib
    -- an end other than `i`
    obtain ⟨c, hc, hci⟩ : ∃ c, (c = a ∨ c = b) ∧ c ≠ i := by
      by_cases hia : a = i
      · exact ⟨b, Or.inr rfl, fun h => hS.2.1 (hia.trans h.symm)⟩
      · exact ⟨a, Or.inl rfl, hia⟩
    have hYi : r.posAt t i 1 = Y := by
      refine le_antisymm ?_ ?_
      · rw [hiY]; exact hS.1 i
      · exact ((hend c hc).1).trans (hA c hci)
    have hlow : ∀ j, r.posAt t j 1 ≤ Y := by
      intro j
      by_cases hj : j = i
      · rw [hj, hYi]
      · rw [← hYi]; exact hA j hj
    have hall : ∀ j, r.posAt t j = inst.start j := by
      intro j
      by_cases hja : j = a
      · exact (hend j (Or.inl hja)).2 (hlow j)
      · by_cases hjb : j = b
        · exact (hend j (Or.inr hjb)).2 (hlow j)
        · exact g_unmoved hG j hja hjb
    have hsep := sep_of_inv r t (hinv t le_rfl)
    have hcY : inst.start c 1 = Y := by
      rcases hc with rfl | rfl
      · exact hS.2.2.1
      · exact hS.2.2.2.1
    have hlY : inst.start i 1 = Y := by rw [← hiY]; exact hYi
    have hx : inst.start c 0 ≠ inst.start i 0 := by
      intro h0
      exact hci (hinj (PhaseCertificate.point_ext h0 (by rw [hcY, hlY])))
    obtain ⟨e, he, hpos⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
        0 < e * (inst.start c 0 - inst.start i 0) := by
      rcases lt_or_gt_of_ne hx with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    obtain ⟨z, hz, -⟩ := PhaseCertNoEntryTopB1.tb1_side inst r t i Y hall hS.1 hsep hlY e he c
      hcY hpos
    have hview : gviewF cf i = viewAt r t i := by
      rw [vd_snap r t i hev hidle adv cf hph]; rfl
    have hmem : (flipX σ z.1, z.2) ∈ lineS p O := by
      rw [hp, hO, hview, EntryRule.er_line hσ]
      exact Finset.mem_image_of_mem _ hz
    rw [hline] at hmem
    exact Finset.notMem_empty _ hmem
  · -- after the first ready time
    obtain ⟨-, hpiv, hrest, -⟩ := (hW t ht₀ le_rfl).2
    have hxi : x ≠ i := by
      intro h
      have := hpiv.1
      rw [h, hcol] at this
      exact absurd this (by decide)
    have h1 := hA x hxi
    have h2 := hrest.2.1 i (Or.inl hcol)
    rw [hpiv.2.2.1] at h1
    linarith

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1OffVdest
