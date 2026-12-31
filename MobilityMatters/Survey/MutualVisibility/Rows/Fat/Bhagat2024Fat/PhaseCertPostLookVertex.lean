module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Vertex

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertPostLookVertex (piece of #3821)

**Post-ready Look of an `vertex` robot (horizontal move to the doubled circle) is safe**, case-free: the hypotheses are only `Inv` on the
prefix, `Entrants` and the arranged clause `PostQ` at the *Look* (ArrInvW + Win on the window), so
that case S1 (#3798) and case S2 (#3821) share it.

| source | Lean name | status |
|---|---|---|
| target of the looking `vertex` robot: its position, or the point of the doubled circle at its height | `pv_tgt` | PROVED |
| [Bhagat2024Fat] §3.3–3.8 (after the first ready time) | `pv_sep`, `post_look_vertex` | PROVED (from `Inv`, `Entrants` and `PostQ` at the *Look*) |

Proof: the post-ready branch of `PhaseCertLookS1Vertex.look_arr_s1_vertex` (#3940), which does not use
the case S1; its helpers (`vx_tgt`, `vx_tgt_side`, `vx_res`, …) are imported, not copied.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertPostLookVertex

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Vertex in
/-- **The new target of a looking `vertex` robot**: its position, or, when both pivots show
`expansion`, the point of the doubled circle at its own height on its own side. -/
theorem pv_tgt {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (hA : ArrInv r x y t₀ t) (hpf : ∀ m, colAt r t m ∈ pivFam → m = x ∨ m = y) (i : Fin k)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle) (hcol : colAt r t i = cVertex) :
    tgt r (t + 1) i = r.posAt t i ∨
      (colAt r t x = cExpansion ∧ colAt r t y = cExpansion ∧
        dist (r.posAt t i) !₂[cxAt r x y t, lpY r x t₀] = radAt r x y t ∧
        tgt r (t + 1) i = !₂[cxAt r x y t + sgn (r.posAt t i 0 - cxAt r x y t) *
          Real.sqrt ((2 * radAt r x y t) ^ 2 - (r.posAt t i 1 - lpY r x t₀) ^ 2),
          r.posAt t i 1]) := by
  rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
    ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · left
    rw [(si_tgt_congr r t i hc hp).2]
    simp [tgt, hidle]
  · obtain ⟨hp1, hc1, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) i _ _ hp
    rw [hp1, hc1, (vx_look r t i hev i).1, (vx_look r t i hev i).2, hcol] at htg
    have hV := vx_fresh hA hpf i hcol (r.state t).seen rfl
    rw [htg]
    exact vx_tgt hV hσ
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Vertex in
/-- **A post-ready *Look* of a `vertex` robot `i`** keeps its reservation separated from that of
`j`, from the arranged window of the pivots `x`, `y`. -/
theorem pv_sep {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht0 : t₀ ≤ t) (harr : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hwin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : Inv r t)
    (hpf : ∀ s ≤ t, ∀ m, colAt r s m ∈ pivFam → m = x ∨ m = y) (i : Fin k)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle) (hcol : colAt r t i = cVertex)
    (j : Fin k) (hj : j ≠ i) : SepAt r (t + 1) i j := by
  have hjl : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    intro h
    have h1 := h.1
    rw [hev] at h1
    cases h1
    exact hj rfl
  have hpi : r.posAt (t + 1) i = r.posAt t i := (vx_look r t i hev i).1
  have hpj : r.posAt (t + 1) j = r.posAt t j := (vx_look r t i hev j).1
  have hresj := (si_res_step r t j hjl).1
  have hW := hwin t ht0 le_rfl
  have hAW := harr t ht0 le_rfl
  obtain ⟨-, -, hPiv, hRest, hDodge, hExp, -, -⟩ := id hAW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hHeld, hND, ⟨-, -, -, -, hVR⟩, hVH⟩ := id hW
  rcases pv_tgt inst r d hadm x y t₀ t hAW.2 (hpf t le_rfl) i hev hidle hcol with
    hst | ⟨c1, c2, hd, hmv⟩
  · -- the robot stays: the invariant at `t`
    intro p hp q hq
    have hp' : p = r.posAt t i := by
      have hp2 : p ∈ segment ℝ (r.posAt (t + 1) i) (tgt r (t + 1) i) := hp
      rw [hpi, hst, segment_same] at hp2
      exact Set.mem_singleton_iff.1 hp2
    rw [hpi, hpj]
    exact hinv i j hj.symm p (by rw [hp']; exact left_mem_segment ℝ _ _) q (hresj hq)
  -- the robot moves away from the centre line at its own height
  obtain ⟨s, hs, h3, h4⟩ := vx_tgt_side hAW hW hcol c1 c2 hd
  have hexp : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam := by
    left; rw [c1]; decide
  have hhi : lpY r x t₀ + 3 ≤ r.posAt t i 1 := (hVH.1 i (by rw [hcol]; decide)).1
  have hTi : ∀ u ∈ res r (t + 1) i, u 1 = r.posAt t i 1 ∧ 3 ≤ s * (u 0 - cxAt r x y t) := by
    intro u hu
    have hu' : u ∈ segment ℝ (r.posAt (t + 1) i) (tgt r (t + 1) i) := hu
    rw [hpi] at hu'
    have hm0 : 3 ≤ s * (tgt r (t + 1) i 0 - cxAt r x y t) := by rw [hmv, vx_v0]; exact h4
    have hm1 : tgt r (t + 1) i 1 = r.posAt t i 1 := by rw [hmv, vx_v1]
    have g1 := vx_seg_lin hu' 0 1 (r.posAt t i 1) (by linarith) (by linarith)
    have g2 := vx_seg_lin hu' 0 (-1) (-(r.posAt t i 1)) (by linarith) (by linarith)
    have g3 := vx_seg_lin hu' s 0 (3 + s * cxAt r x y t) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  intro u hu z hz
  have hz' := hresj hz
  obtain ⟨hu1, hu0⟩ := hTi u hu
  have hd2 : 2 < dist u z := by
    have hy := vx_abs_y u z
    have hy1 := le_abs_self (u 1 - z 1)
    have hzs : z ∈ segment ℝ (r.posAt t j) (tgt r t j) := hz'
    by_cases hjp : j = x ∨ j = y
    · -- a pivot: its reservation is on `L_p`
      have hL : r.posAt t j 1 = lpY r x t₀ ∧ tgt r t j 1 = lpY r x t₀ := by
        rcases hjp with h | h
        · rw [h]; exact ⟨hPiv.2.2.1, hPiv.2.2.2.2.2.2.1⟩
        · rw [h]; exact ⟨hPiv.2.2.2.1, hPiv.2.2.2.2.2.2.2⟩
      have g := vx_seg_lin hzs 0 (-1) (-(lpY r x t₀)) (by linarith [hL.1]) (by linarith [hL.2])
      linarith
    push Not at hjp
    have hcls2 : ∀ c : Col, c ∈ restFam → c ∉ dodgeFam →
        (c = cOff ∨ c = cMid) ∨ (c = cVertex ∨ c = cEmove) := by decide
    rcases hcls2 _ (hRest.1 j hjp.1 hjp.2) (hND hexp j).1 with hom | hve
    · -- an `off`/`mid` robot stays more than `5` below `L_p`
      have hlow : r.posAt t j 1 + 5 < lpY r x t₀ := by
        rcases hDodge.1 j hom with h' | ⟨h', -⟩ <;> linarith
      have htj : tgt r t j = r.posAt t j := by
        cases hph : (r.state t).phase j with
        | idle => simp [tgt, hph]
        | moving y' =>
          have : tgt r t j = y' := by unfold tgt; rw [hph]
          rw [this]; exact offmid_pending inst r d hadm t j y' hom hph
        | looked a' cf =>
          obtain ⟨hp1, hc1, σ', hσ', ht⟩ := tgt_looked inst r d hadm t j a' cf hph
          have g1 := hHeld j a' cf hph hom σ' hσ'
          have g2 := (hND hexp j).2 a' cf hph hom σ' hσ'
          have g3 : (gRule σ' (cf j).1 (cf j).2 (gviewF cf j)).1 ∈
              ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam :=
            vx_off_out _ _ _ (by rw [hc1]; exact hom)
          have hcls : ∀ c : Col, c ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam →
              c ∉ candFam ∪ pivFam → c ∉ ({cAlign1, cMv1, cAlign1o} : Finset Col) →
              c = cOff ∨ c = cMid := by decide
          rw [ht, offmid_grule_tgt hσ' _ _ _ (hcls _ g3 g1 g2), hp1]
      rw [htj, segment_same, Set.mem_singleton_iff] at hzs
      rw [hzs] at hy hy1 ⊢
      linarith
    · -- a `vertex`/`emove` robot
      have hmem : colAt r t j ∈ ({cVertex, cEmove} : Finset Col) := by
        rcases hve with h' | h' <;> rw [h'] <;> decide
      obtain ⟨hz1, hz0⟩ := vx_res inst r d hadm x y t₀ t ht0 harr hwin hpf j hve z hz'
      by_cases hsd : 0 < (r.posAt t i 0 - cxAt r x y t) * (r.posAt t j 0 - cxAt r x y t)
      · -- same side: `VertexRows`
        have g := hVR.1 i j hj.symm (by rw [hcol]; decide) hmem hsd
        rw [← hu1, ← hz1] at g
        linarith
      · -- other side: the whole reservation of `j` is there
        have g0 : s * (r.posAt t j 0 - cxAt r x y t) ≤ 0 := by
          by_contra! hc
          apply hsd
          rcases hs with rfl | rfl
          · exact mul_pos (by linarith) (by linarith)
          · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have g1 : s * (z 0 - cxAt r x y t) ≤ 0 := by
          rcases hz0 with h | h
          · rw [h]; exact g0
          · by_contra! hc
            rcases hs with rfl | rfl
            · have : (r.posAt t j 0 - cxAt r x y t) * (z 0 - cxAt r x y t) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
              linarith
            · have : (r.posAt t j 0 - cxAt r x y t) * (z 0 - cxAt r x y t) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
              linarith
        have hx := pc_abs_x u z
        have hx1 := le_abs_self (u 0 - z 0)
        have hx2 := neg_abs_le (u 0 - z 0)
        rcases hs with rfl | rfl <;> linarith
  exact ⟨hd2.le, Or.inr hd2⟩

/-- post-ready Look of an `vertex` robot (horizontal move to the doubled circle), case-free. -/
theorem post_look_vertex
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t : ℕ) (j : Fin k)
    (hinv : ∀ s ≤ t, Inv r s) (hent : Entrants r {a, b} t) (hpost : PostQ r a b t)
    (hev : r.ev t = .look j) (hidle : (r.state t).phase j = .idle)
    (hcol : colAt r t j = cVertex) :
    ∀ l, l ≠ j → SepAt r (t + 1) j l := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  intro l hl
  obtain ⟨x, y, t₀, hxy, ht0, ⟨-, hwin⟩, harr⟩ := hpost
  have hpf : ∀ s ≤ t, ∀ m, colAt r s m ∈ pivFam → m = x ∨ m = y := by
    intro s hs m hm
    by_contra hc
    push Not at hc
    apply hent s hs m _ (Finset.mem_union_right _ hm)
    rw [← hxy]
    simp [hc.1, hc.2]
  exact pv_sep inst r d hadm x y t₀ t ht0 harr hwin (hinv t le_rfl) hpf j hev hidle hcol l hl

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertPostLookVertex
