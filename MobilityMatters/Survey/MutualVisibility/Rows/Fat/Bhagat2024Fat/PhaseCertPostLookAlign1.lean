module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Align1

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertPostLookAlign1 (piece of #3821)

**Post-ready Look of an `align1` robot (horizontal move to the half window) is safe**, case-free: the hypotheses are only `Inv` on the
prefix, `Entrants` and the arranged clause `PostQ` at the *Look* (ArrInvW + Win on the window), so
that case S1 (#3798) and case S2 (#3821) share it.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.3–3.8 (after the first ready time) | `post_look_align1` | PROVED (from `Inv` prefix, `Entrants`, `PostQ`; adapted from `PhaseCertLookS1Align1.look_arr_s1_align1`) |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertPostLookAlign1

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- post-ready Look of an `align1` robot (horizontal move to the half window), case-free. -/
theorem post_look_align1
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t : ℕ) (j : Fin k)
    (hinv : ∀ s ≤ t, Inv r s) (hent : Entrants r {a, b} t) (hpost : PostQ r a b t)
    (hev : r.ev t = .look j) (hidle : (r.state t).phase j = .idle)
    (hcol : colAt r t j = cAlign1 ∨ colAt r t j = cAlign1o) :
    ∀ l, l ≠ j → SepAt r (t + 1) j l := by
  intro l hlj
  obtain ⟨x, y, t₀, hxy, ht0, ⟨-, hwin⟩, harr⟩ := hpost
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hAP, -⟩, -⟩ := hwin t ht0 le_rfl
  have hmem : ∀ l, l ∈ ({x, y} : Finset (Fin k)) ↔ l ∈ ({a, b} : Finset (Fin k)) := by
    intro l; rw [hxy]
  have hx : x = a ∨ x = b := by simpa using (hmem x).1 (by simp)
  have hy : y = a ∨ y = b := by simpa using (hmem y).1 (by simp)
  have ha : a = x ∨ a = y := by simpa using (hmem a).2 (by simp)
  have hb : b = x ∨ b = y := by simpa using (hmem b).2 (by simp)
  have hcx : cxAt r x y t = cxAt r a b t := by
    unfold cxAt
    rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rw [h1, h2]
    · rcases hb with h | h <;> simp only [h, h1, h2]
    · ring
    · rcases ha with h | h <;> simp only [h, h1, h2]
  -- the other robot `l` does not look
  have hjeq : (r.state (t + 1)).conf l = (r.state t).conf l ∧
      (r.state (t + 1)).phase l = (r.state t).phase l := by
    rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
      h | ⟨he, -⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · exact h
    · rw [hev] at he; cases he; exact absurd rfl hlj
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  obtain ⟨hpj, htj⟩ := si_tgt_congr r t l hjeq.1 hjeq.2
  have hresj : res r (t + 1) l = res r t l := by unfold res; rw [hpj, htj]
  have hpi : r.posAt (t + 1) j = r.posAt t j := by
    rcases si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl with
      ⟨hc, -⟩ | ⟨-, -, hc, -⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · show ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1
      rw [hc]
    · show ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1
      rw [hc]
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  have h14 : 14 ≤ |r.posAt t x 0 - r.posAt t y 0| := (harr t ht0 le_rfl).2.2.1.2.2.2.2.2.1
  have huv : r.posAt t a 0 ≠ r.posAt t b 0 := by
    intro h
    rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rw [h1, h2] at h14 <;>
      first | (rw [h] at h14; norm_num at h14) | norm_num at h14
  -- the new target lies on the path of the pivot `p ∈ {a, b}` on the `alignTgt` side (W3721J)
  have hshape : ∃ p, (p = a ∨ p = b) ∧
      AlSideAt (r.posAt t j 0) (cxAt r a b t) (colAt r t j) (r.posAt t p 0) ∧
      tgt r (t + 1) j ∈ segment ℝ (r.posAt t j)
        !₂[(r.posAt t p 0 + cxAt r a b t) / 2, r.posAt t j 1] := by
    have hstay : tgt r (t + 1) j = r.posAt t j → ∃ p, (p = a ∨ p = b) ∧
        AlSideAt (r.posAt t j 0) (cxAt r a b t) (colAt r t j) (r.posAt t p 0) ∧
        tgt r (t + 1) j ∈ segment ℝ (r.posAt t j)
          !₂[(r.posAt t p 0 + cxAt r a b t) / 2, r.posAt t j 1] := by
      intro htg
      rcases PhaseCertLookS1Align1.al_side_exists (x := r.posAt t j 0) (colAt r t j) huv with h | h
      · exact ⟨a, Or.inl rfl, h, by rw [htg]; exact left_mem_segment ℝ _ _⟩
      · exact ⟨b, Or.inr rfl, h, by rw [htg]; exact left_mem_segment ℝ _ _⟩
    rcases si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl with
      ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · apply hstay; unfold tgt; rw [hp, hidle, hpi]
    · have hci : colAt r (t + 1) j = colAt r t j := by unfold colAt; rw [hc]
      obtain ⟨h1, h2, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) j (r.adv t) _ hp
      rw [h1, h2, hci, hpi] at htg
      have hO : ∀ z ∈ gviewF (r.state t).seen j, z.2 ∈ pivFam →
          z = (r.state t).seen a ∨ z = (r.state t).seen b := by
        intro z hz hzp
        obtain ⟨l, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hz
        by_cases hl : l ∈ ({a, b} : Finset (Fin k))
        · rcases Finset.mem_insert.1 hl with h | h
          · left; rw [h]
          · right; rw [Finset.mem_singleton.1 h]
        · exact absurd (Finset.mem_union_right _ hzp) (hent t le_rfl l hl)
      rcases PhaseCertLookS1Align1.a1_tgt_side hσ (r.posAt t j) hcol _ _ _ hO huv with h | ⟨w, hw, h, hs⟩
      · apply hstay; rw [htg, h]
      · rcases hw with rfl | rfl
        · exact ⟨a, Or.inl rfl, hs, by rw [htg, h]; exact right_mem_segment ℝ _ _⟩
        · exact ⟨b, Or.inr rfl, hs, by rw [htg, h]; exact right_mem_segment ℝ _ _⟩
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  obtain ⟨p, hp, hside, htm⟩ := hshape
  have hpxy : p = x ∨ p = y := by
    rcases hp with h | h <;> rw [h]
    exacts [ha, hb]
  have hsub : res r (t + 1) j ⊆ segment ℝ (r.posAt t j)
      !₂[(r.posAt t p 0 + cxAt r x y t) / 2, r.posAt t j 1] := by
    unfold res; rw [hpi, hcx]
    exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) htm
  rw [← hcx] at hside
  intro p' hp' q hq
  rw [hresj] at hq
  rw [hpi, hpj]
  exact hAP j hcol hidle p hpxy hside l hlj p' (hsub hp') q hq

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertPostLookAlign1
