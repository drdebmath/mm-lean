module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Exp

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertPostLookExp (piece of #3821)

**Post-ready Look of an `expansion` pivot (move along `L_p` to `S*`) is safe**, case-free: the hypotheses are only `Inv` on the
prefix, `Entrants` and the arranged clause `PostQ` at the *Look* (ArrInvW + Win on the window), so
that case S1 (#3798) and case S2 (#3821) share it.

| source | Lean name | status |
|---|---|---|
| position and target of the looking `expansion` pivot after its *Look* | `pe_tgt` | PROVED |
| [Bhagat2024Fat] §3.3–3.8 (after the first ready time) | `pe_sep`, `post_look_exp` | PROVED (from `Entrants` and `PostQ` at the *Look*; `Inv` is not needed) |

Proof: the post-ready branch of `PhaseCertLookS1Exp.look_arr_s1_exp` (#3939), which does not use the
case S1; its helpers (`ex_rule`, `ex_pivs_vals`, `ex_seg_lin`, …) are imported, not copied.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertPostLookExp

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Exp in
/-- **Position and target of an `expansion` robot after its idle *Look***: the position is
unchanged, and the target is the position or the output of `expRule` on the snapshot. -/
theorem pe_tgt {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (hcol : colAt r t i = cExpansion) :
    r.posAt (t + 1) i = r.posAt t i ∧
    (tgt r (t + 1) i = r.posAt t i ∨ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      tgt r (t + 1) i = flipX σ (expRule (flipX σ (r.posAt t i))
        ((gviewF (fun j => (r.posAt t j, colAt r t j)) i).image
          (fun x => (flipX σ x.1, x.2)))).2) := by
  have hpos : r.posAt (t + 1) i = r.posAt t i := by
    rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
      ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · exact (si_tgt_congr r t i hc hp).1
    · show ((r.state (t + 1)).conf i).1.1 = ((r.state t).conf i).1.1
      rw [hc]
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  refine ⟨hpos, ?_⟩
  rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
    ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · left
    rw [(si_tgt_congr r t i hc hp).2]
    simp [tgt, hidle]
  · right
    have hcl : colAt r (t + 1) i = colAt r t i := by
      show ((r.state (t + 1)).conf i).1.2 = ((r.state t).conf i).1.2
      rw [hc]
    obtain ⟨hp1, hc1, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) i _ _ hp
    rw [hp1, hc1, hpos, hcl, ex_snap r t i hev hidle _ _ hp] at htg
    refine ⟨σ, hσ, ?_⟩
    rw [htg, hcol]
    unfold gRule
    dsimp only
    rw [ex_bexp]
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Exp in
/-- **A post-ready *Look* of an `expansion` pivot `i`** keeps its reservation separated from that
of `j`, from the arranged clauses of the pivots `x`, `y` at the *Look*. -/
theorem pe_sep {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (harr : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t)
    (hpf : ∀ m, colAt r t m ∈ pivFam → m = x ∨ m = y) (i : Fin k)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (hcol : colAt r t i = cExpansion) (j : Fin k) (hj : j ≠ i) : SepAt r (t + 1) i j := by
  have hjl : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    intro h
    have h1 := h.1
    rw [hev] at h1
    cases h1
    exact hj rfl
  obtain ⟨hpos, htgt⟩ := pe_tgt inst r d hadm t i hev hidle hcol
  obtain ⟨hRW, hA⟩ := harr
  obtain ⟨-, hPiv, hRest, hDodge, hExp, -, -⟩ := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hHeld, hND, -, hVH⟩ := hW
  have hxy' : x ≠ y := hRW.1.1
  have hix : i = x ∨ i = y := hpf i (by rw [hcol]; decide)
  have hexp : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam := by
    rcases hix with h | h
    · left; rw [← h, hcol]; decide
    · right; rw [← h, hcol]; decide
  obtain ⟨cx0, R0, e, hR0, he, hpv, -, hc3, -, -⟩ := hExp hexp
  obtain ⟨q, ep, hqi, hep, hsel⟩ : ∃ q ep, q ≠ i ∧ (ep = 1 ∨ ep = -1) ∧
      ((i = x ∧ q = y ∧ ep = e) ∨ (i = y ∧ q = x ∧ ep = -e)) := by
    rcases hix with h | h
    · exact ⟨y, e, fun h' => hxy' (h.symm.trans h'.symm), he, Or.inl ⟨h, rfl, rfl⟩⟩
    · exact ⟨x, -e, fun h' => hxy' (h'.trans h), by rcases he with rfl | rfl <;> norm_num,
        Or.inr ⟨h, rfl, rfl⟩⟩
  have hpi := hpv i q ep (by
    rcases hsel with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩)
  have hpq := hpv q i (-ep) (by
    rcases hsel with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h2, h1, by rw [h3]⟩
    · exact Or.inl ⟨h2, h1, by rw [h3, neg_neg]⟩)
  have hpiq : ∀ m, colAt r t m ∈ pivFam → m = i ∨ m = q := by
    intro m hm
    rcases hpf m hm with h | h <;> rcases hsel with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · left; rw [h, h1]
    · right; rw [h, h2]
    · right; rw [h, h2]
    · left; rw [h, h1]
  have hyi : r.posAt t i 1 = (lpY r x t₀) := by
    rcases hsel with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    · rw [h1]; exact hPiv.2.2.1
    · rw [h1]; exact hPiv.2.2.2.1
  have hyq : r.posAt t q 1 = (lpY r x t₀) ∧ tgt r t q 1 = (lpY r x t₀) := by
    rcases hsel with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
    · rw [h2]; exact ⟨hPiv.2.2.2.1, hPiv.2.2.2.2.2.2.2⟩
    · rw [h2]; exact ⟨hPiv.2.2.1, hPiv.2.2.2.2.2.2.1⟩
  have hqpf : colAt r t q ∈ pivFam := by
    rcases hsel with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
    · rw [h2]; exact hPiv.2.1
    · rw [h2]; exact hPiv.1
  have hpi0 : r.posAt t i 0 = cx0 + ep * R0 := by
    have h := (hpi.2.2.1 hcol).1
    rcases hep with rfl | rfl <;> linarith
  have hR0p : (0 : ℝ) < R0 := by linarith
  -- clause 3 of `ExpPart` once the other pivot has moved
  have hv2 : (colAt r t q = cPemove ∨ colAt r t q = cExpanded) →
      ∀ l, colAt r t l = cVertex → dist (r.posAt t l) !₂[cx0, (lpY r x t₀)] = 2 * R0 := by
    intro hq
    apply (hc3 _).1
    rcases hq with hq | hq
    · rcases hsel with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
      · right; right; right; rw [← h2]; exact hq
      · right; right; left; rw [← h2]; exact hq
    · have h2 := hpq.2.2.2.2.1 hq
      rcases hsel with ⟨-, hq2, he2⟩ | ⟨-, hq2, he2⟩
      · right; left; rw [← hq2, ← he2]; exact h2
      · left; rw [he2, neg_neg] at h2; rw [← hq2]; exact h2
  -- the new reservation of `i`
  have hT : R0 ≤ ep * (tgt r (t + 1) i 0 - cx0) ∧ tgt r (t + 1) i 1 = (lpY r x t₀) := by
    rcases htgt with h | ⟨σ, hσ, h⟩
    · rw [h, hpi0, hyi]
      constructor
      · rcases hep with rfl | rfl <;> linarith
      · rfl
    · have hs' : σ * ep = 1 ∨ σ * ep = -1 := by
        rcases hσ with rfl | rfl <;> rcases hep with rfl | rfl <;> norm_num
      have hp1 : (flipX σ (r.posAt t i)) 1 = (lpY r x t₀) := by rw [flip_apply1, hyi]
      have hkey := ex_rule (flipX σ (r.posAt t i))
        ((gviewF (fun j => (r.posAt t j, colAt r t j)) i).image (fun x => (flipX σ x.1, x.2)))
        (σ * cx0) (2 * R0) (σ * ep) (by
          rw [flip_apply0, hpi0]
          have : σ * (cx0 + ep * R0) - σ * cx0 = (σ * ep) * R0 := by ring
          rw [this]
          exact ex_sgn _ _ hs' hR0p) (by
          intro hAB v hv
          rw [hp1]
          obtain ⟨hvO, hvc⟩ := Finset.mem_filter.1 hv
          obtain ⟨m, rfl⟩ := ex_mem hvO
          have hmc : colAt r t m = cVertex := hvc
          refine ⟨?_, ?_⟩
          · by_cases hq : colAt r t q = cPemove ∨ colAt r t q = cExpanded
            · dsimp only
              rw [ex_flip_pt, flip_dist hσ]
              exact hv2 hq m hmc
            · rcases hAB with ⟨w, hw, hwne, hwc⟩ | ⟨hTwo, -, hvd⟩
              · exfalso
                obtain ⟨hwO, hwp⟩ := Finset.mem_filter.1 hw
                obtain ⟨m', rfl⟩ := ex_mem hwO
                rcases hpiq m' hwp with rfl | rfl
                · exact hwne rfl
                · exact hq hwc
              · -- the other pivot is at `R0` on its side
                have hqR : -ep * (r.posAt t q 0 - cx0) = R0 := by
                  have hcls : ∀ c : Col, c ∈ pivFam → c ≠ cPemove → c ≠ cExpanded →
                      c = cExpansion ∨ c = cPivot ∨ (c = cPrefree ∨ c = cFree) := by decide
                  push Not at hq
                  rcases hcls _ hqpf hq.1 hq.2 with h' | h' | h'
                  · exact (hpq.2.2.1 h').1
                  · rcases hpq.2.2.2.2.2 (Or.inl h') with ⟨h'', -⟩ | ⟨-, h''⟩
                    · exact h''
                    · rw [hcol] at h''; exact absurd h'' (by decide)
                  · rcases hpq.2.2.2.2.2 (Or.inr h') with ⟨h'', -⟩ | ⟨-, h''⟩
                    · exact h''
                    · rw [hcol] at h''; exact absurd h'' (by decide)
                have hq0 : r.posAt t q 0 = cx0 - ep * R0 := by
                  rcases hep with rfl | rfl <;> linarith
                have hsub : pivs ((gviewF (fun j => (r.posAt t j, colAt r t j)) i).image
                    (fun x => (flipX σ x.1, x.2))) ⊆
                    {(flipX σ (r.posAt t i), cExpansion), (flipX σ (r.posAt t q), colAt r t q)} := by
                  intro w hw
                  obtain ⟨hwO, hwp⟩ := Finset.mem_filter.1 hw
                  obtain ⟨m', rfl⟩ := ex_mem hwO
                  rcases hpiq m' hwp with rfl | rfl
                  · rw [hcol]; exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                have hpv' := Finset.eq_of_subset_of_card_le hsub (by
                  rw [hTwo.1]
                  exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]))
                obtain ⟨hmin, hmax, hpY⟩ := ex_pivs_vals _ _ _ _ _ hpv'
                have ha : (flipX σ (r.posAt t i)) 0 = σ * cx0 + σ * ep * R0 := by
                  rw [flip_apply0, hpi0]; ring
                have hb : (flipX σ (r.posAt t q)) 0 = σ * cx0 - σ * ep * R0 := by
                  rw [flip_apply0, hq0]; ring
                have hcxv : cx ((gviewF (fun j => (r.posAt t j, colAt r t j)) i).image
                    (fun x => (flipX σ x.1, x.2))) = σ * cx0 := by
                  unfold cx
                  rw [hmin, hmax, min_add_max, ha, hb]
                  ring
                have hradv : rad ((gviewF (fun j => (r.posAt t j, colAt r t j)) i).image
                    (fun x => (flipX σ x.1, x.2))) = R0 := by
                  unfold rad
                  rw [hmax, hmin, ha, hb]
                  rcases hs' with h' | h' <;> rw [h']
                  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
                  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
                have hpYv : pY ((gviewF (fun j => (r.posAt t j, colAt r t j)) i).image
                    (fun x => (flipX σ x.1, x.2))) = (lpY r x t₀) := by
                  rw [hpY, flip_apply1, flip_apply1, hyi, hyq.1, max_self]
                have h' := hvd _ hv
                rw [hcxv, hpYv, hradv] at h'
                exact h'
          · dsimp only
            rw [flip_apply1]
            have := (hVH.1 m (by rw [hmc]; decide)).1
            linarith)
      rw [h]
      rcases hkey with hk | hk
      · rw [hk, Bridge.fb_flip_flip hσ, hpi0, hyi]
        constructor
        · rcases hep with rfl | rfl <;> linarith
        · rfl
      · rw [hk]
        refine ⟨?_, by simp [flip_apply1, hyi]⟩
        rw [flip_apply0, ex_v0]
        have hσσ := sq_sigma hσ
        have hee := sq_sigma hep
        have : ep * (σ * (σ * cx0 + σ * ep * (2 * R0)) - cx0) = 2 * R0 := by
          linear_combination (ep * cx0 + 2 * R0 * ep * ep) * hσσ + 2 * R0 * hee
        linarith
  have hTi : ∀ u ∈ res r (t + 1) i, R0 ≤ ep * (u 0 - cx0) ∧ u 1 = (lpY r x t₀) := by
    intro u hu
    have hu' : u ∈ segment ℝ (r.posAt t i) (tgt r (t + 1) i) := by
      rw [← hpos]; exact hu
    have h1 := ex_seg_lin hu' 0 1 (lpY r x t₀) (by linarith [hyi]) (by linarith [hT.2])
    have h2 := ex_seg_lin hu' 0 (-1) (-(lpY r x t₀)) (by linarith [hyi]) (by linarith [hT.2])
    have h3 := ex_seg_lin hu' ep 0 (R0 + ep * cx0)
      (by rw [hpi0]; rcases hep with rfl | rfl <;> linarith) (by have := hT.1; linarith)
    exact ⟨by linarith, by linarith⟩
  -- the reservation of `j` at `t`
  have hjres : ∀ z ∈ res r t j, (z 1 + 5 < (lpY r x t₀) ∨ (lpY r x t₀) + 3 ≤ z 1) ∨
      (z 1 = (lpY r x t₀) ∧ R0 ≤ -ep * (z 0 - cx0)) := by
    intro z hz
    have hz' : z ∈ segment ℝ (r.posAt t j) (tgt r t j) := hz
    by_cases hjq : j = q
    · subst hjq
      right
      have hq1 : R0 ≤ -ep * (r.posAt t j 0 - cx0) := hpq.1
      have hq2 : R0 ≤ -ep * (tgt r t j 0 - cx0) := by
        have hcls : ∀ c : Col, c ∈ pivFam → c = cExpansion ∨ c = cPemove ∨
            (c = cPivot ∨ (c = cPrefree ∨ c = cFree) ∨ c = cExpanded) := by decide
        rcases hcls _ hqpf with h' | h' | h'
        · rcases (hpq.2.2.1 h').2 with h'' | h'' <;> linarith
        · cases hph : (r.state t).phase j with
          | idle =>
            have : tgt r t j = r.posAt t j := by simp [tgt, hph]
            rw [this]; exact hq1
          | looked a' cf =>
            rw [ex_tgt_looked inst r d hadm t j a' cf hph (Or.inr (Or.inr (Or.inl h')))]
            exact hq1
          | moving y' =>
            have : tgt r t j = y' := by unfold tgt; rw [hph]
            rw [this, (hpq.2.2.2.1 h').1 y' hph, ex_v0]
            have hee := sq_sigma hep
            have : -ep * (cx0 + -ep * (2 * R0) - cx0) = 2 * R0 := by
              linear_combination 2 * R0 * hee
            linarith
        · cases hph : (r.state t).phase j with
          | idle =>
            have : tgt r t j = r.posAt t j := by simp [tgt, hph]
            rw [this]; exact hq1
          | looked a' cf =>
            rw [ex_tgt_looked inst r d hadm t j a' cf hph (by
              rcases h' with h' | h' | h'
              · exact Or.inl h'
              · exact Or.inr (Or.inl h')
              · exact Or.inr (Or.inr (Or.inr h')))]
            exact hq1
          | moving y' =>
            have : tgt r t j = y' := by unfold tgt; rw [hph]
            rw [this]
            rcases h' with h' | h' | h'
            · rw [piv_pending inst r d hadm t j y' h' hph]; exact hq1
            · rw [fe_pending inst r d hadm t j y' (Or.inl h') hph]; exact hq1
            · rw [fe_pending inst r d hadm t j y' (Or.inr h') hph]; exact hq1
      have h1 := ex_seg_lin hz' 0 1 (lpY r x t₀) (by linarith [hyq.1]) (by linarith [hyq.2])
      have h2 := ex_seg_lin hz' 0 (-1) (-(lpY r x t₀)) (by linarith [hyq.1]) (by linarith [hyq.2])
      have h3 := ex_seg_lin hz' (-ep) 0 (R0 - ep * cx0) (by linarith) (by linarith)
      exact ⟨by linarith, by linarith⟩
    · left
      have hjx : j ≠ x := by
        intro h
        rcases hsel with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
        · exact hj (h.trans h1.symm)
        · exact hjq (h.trans h2.symm)
      have hjy : j ≠ y := by
        intro h
        rcases hsel with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
        · exact hjq (h.trans h2.symm)
        · exact hj (h.trans h1.symm)
      have hcls2 : ∀ c : Col, c ∈ restFam → c ∉ dodgeFam →
          (c = cOff ∨ c = cMid) ∨ (c = cVertex ∨ c = cEmove) := by decide
      rcases hcls2 _ (hRest.1 j hjx hjy) (hND hexp j).1 with hom | hve
      · -- an `off`/`mid` robot stays more than `5` below `L_p`
        have hlow : r.posAt t j 1 + 5 < (lpY r x t₀) := by
          rcases hDodge.1 j hom with h' | ⟨h', -⟩ <;> linarith
        have htj : tgt r t j = r.posAt t j := by
          cases hph : (r.state t).phase j with
          | idle => simp [tgt, hph]
          | moving y' =>
            have : tgt r t j = y' := by unfold tgt; rw [hph]
            rw [this]; exact offmid_pending inst r d hadm t j y' hom hph
          | looked a' cf =>
            obtain ⟨hp1, hc1, σ', hσ', ht⟩ := tgt_looked inst r d hadm t j a' cf hph
            have h1 := hHeld j a' cf hph hom σ' hσ'
            have h2 := (hND hexp j).2 a' cf hph hom σ' hσ'
            have h3 : (gRule σ' (cf j).1 (cf j).2 (gviewF cf j)).1 ∈
                ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam :=
              off_out _ _ _ (by rw [hc1]; exact hom)
            have hcls : ∀ c : Col, c ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam →
                c ∉ candFam ∪ pivFam → c ∉ ({cAlign1, cMv1, cAlign1o} : Finset Col) →
                c = cOff ∨ c = cMid := by decide
            rw [ht, offmid_grule_tgt hσ' _ _ _ (hcls _ h3 h1 h2), hp1]
        rw [htj, segment_same, Set.mem_singleton_iff] at hz'
        rw [hz']
        exact Or.inl hlow
      · -- a `vertex`/`emove` reservation stays at least `3` above `L_p`
        have hmem : colAt r t j ∈ ({cVertex, cEmove} : Finset Col) := by
          rcases hve with h' | h' <;> rw [h'] <;> decide
        obtain ⟨hhi, hmv⟩ := hVH.1 j hmem
        have htj : (lpY r x t₀) + 3 ≤ tgt r t j 1 := by
          cases hph : (r.state t).phase j with
          | idle =>
            have : tgt r t j = r.posAt t j := by simp [tgt, hph]
            rw [this]; exact hhi
          | moving y' =>
            have : tgt r t j = y' := by unfold tgt; rw [hph]
            rw [this]; exact hmv y' hph
          | looked a' cf =>
            obtain ⟨hp1, hc1, σ', hσ', ht⟩ := tgt_looked inst r d hadm t j a' cf hph
            rw [ht]
            unfold gRule
            dsimp only
            rw [flip_apply1, ve_y _ _ _ (by rw [hc1]; exact hve), flip_apply1, hp1]
            exact hhi
        have := ex_seg_lin hz' 0 1 ((lpY r x t₀) + 3) (by linarith) (by linarith)
        right
        linarith
  -- separation
  intro u hu z hz
  have hz' := (si_res_step r t j hjl).1 hz
  obtain ⟨hu0, hu1⟩ := hTi u hu
  have hd : 2 < dist u z := by
    rcases hjres z hz' with (h | h) | ⟨h1, h2⟩
    · have := ex_abs_y u z
      have := le_abs_self (u 1 - z 1)
      linarith
    · have := ex_abs_y u z
      have := neg_abs_le (u 1 - z 1)
      linarith
    · have hx := pc_abs_x u z
      have : 2 * R0 ≤ |u 0 - z 0| := by
        rcases hep with rfl | rfl
        · have := le_abs_self (u 0 - z 0); linarith
        · have := neg_abs_le (u 0 - z 0); linarith
      linarith
  exact ⟨hd.le, Or.inr hd⟩

/-- post-ready Look of an `expansion` pivot (move along `L_p` to `S*`), case-free. -/
theorem post_look_exp
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t : ℕ) (j : Fin k)
    (hinv : ∀ s ≤ t, Inv r s) (hent : Entrants r {a, b} t) (hpost : PostQ r a b t)
    (hev : r.ev t = .look j) (hidle : (r.state t).phase j = .idle)
    (hcol : colAt r t j = cExpansion) :
    ∀ l, l ≠ j → SepAt r (t + 1) j l := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  have _hinv := hinv
  intro l hl
  obtain ⟨x, y, t₀, hxy, ht0, ⟨-, hwin⟩, harr⟩ := hpost
  have hpf : ∀ m, colAt r t m ∈ pivFam → m = x ∨ m = y := by
    intro m hm
    by_contra hc
    push Not at hc
    apply hent t le_rfl m _ (Finset.mem_union_right _ hm)
    rw [← hxy]
    simp [hc.1, hc.2]
  exact pe_sep inst r d hadm x y t₀ t (harr t ht0 le_rfl) (hwin t ht0 le_rfl) hpf j hev hidle hcol
    l hl

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertPostLookExp
