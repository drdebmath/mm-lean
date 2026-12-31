module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Step

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS2Cut (piece of #3799)

**The S2 cut.** At the first ready time `T` (pivots `i`, `b` at one height): the horizontal
gap of at least `14` between the pivots (`s2_gap`); before `T` every pivot-family colour is
`pivot` (`s2_plain`); before `T` no robot's view (either reflection) has two pivots on one line
(`s2_single`).  These are the premises `gap`, `plain`, `single` of `readyW_cut`.

Common hypotheses: an admitted run from a legal start of case S2 (`i` the unique robot of the
topmost start line), and the second pivot `b ≠ i` chosen by the run as the robot with the **first
entering idle Look** among the robots other than `i` (`hfirst`: every idle *Look* of a robot
`l ≠ i` not showing a colour of `candFam ∪ pivFam` whose rule output (for `σ = ±1`) enters
`candFam ∪ pivFam` comes no earlier than such a *Look* of `b`; if no robot other than `i` ever has
an entering *Look*, `b` is any robot `≠ i`).  The choice is rule-level, not colour-level, so that a
robot that crashes between its entering *Look* and its *Compute* is still the second pivot.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 case S2, §3.3 (the S2 cut for `readyW_cut`) | `s2_gap` | PROVED |
| [Bhagat2024Fat] §3.2 case S2, §3.3 (the S2 cut for `readyW_cut`) | `s2_plain` | PROVED |
| [Bhagat2024Fat] §3.2 case S2, §3.3 (the S2 cut for `readyW_cut`) | `s2_single` | PROVED |
| (helper) `x` clause of a robot showing `horizontal move`/`align move`/`pivot` | `XW`, `cut_xw_step`, `cut_xw_all` | PROVED |
| (helper) `i` stays `pivot` while `b` is not adjusted; `i` is `pivot` while `b` shows `vertical move` | `cut_piv`, `cut_w` | PROVED |
| (helper) the horizontal target of a `vertical move` robot is `14` away from every seen robot | `cut_gap` | PROVED |

Proof (hub task #3817).  `s2_plain` and `s2_single` follow from the S2 prefix invariant
`PhaseCertS2Step.SQ` before `T` (`s2_piv_col`, `s2_notwo`).  For `s2_gap`: the colours
`horizontal move`, `align move`, `pivot` are closed before `T` (`s2_high`), so `b` enters them
once, at the *Compute* of an idle *Look* at `m` showing `vertical move` (an `off`/`mid`/`cand`
robot never outputs them, `s2_low`).  At `m` the robot `i` shows `pivot` (`cut_w`: `b` turned
`vertical move` by branch 4 of `selectRule`, seeing `i` as the only pivot above it, branch 1 being
excluded by `s2_above_ne`; `i` then stays `pivot` by `pivot_quiet` while `b` is not adjusted).
Both are more than `8` above every other robot, so `b` sees `i` (`al_sight`), and the
horizontal target of `b` is at least `14` from `x_i` (`hDest_clearance`, either reflection).
Afterwards the `x` of both robots is fixed (`g_x_fixed`, `piv_pending`).  The hypotheses
`hfirst`, `hno`, `hR`, `hy` are not needed.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2Cut

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- The colours `horizontal move`, `align move`, `pivot` (helper). -/
abbrev IsH (c : Col) : Prop := c = cHmove ∨ c = cAmove ∨ c = cPivot

/-- The `x` clause of robot `j` (helper): a pending target has `x = X`, and an unmoving robot is
at `x = X`. -/
def XW {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (j : Fin k) (X : ℝ)
    (w : ℕ) : Prop :=
  (∀ y : P, (r.state w).phase j = .moving y → y 0 = X) ∧
    ((∀ y : P, (r.state w).phase j ≠ .moving y) → r.posAt w j 0 = X)

/-- The S2 prefix invariant before `T` (helper, from `PhaseCertS2Step.s2_q_all`). -/
theorem cut_q {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (hbi : b ≠ i) (T : ℕ)
    (hP : ∀ s ≤ T, Inv r s ∧ S2Pre inst r i b s) (hnr : ∀ s < T, ¬ ReadyS1 r s) :
    ∀ s < T, PhaseCertS2Step.SQ inst r i b s := by
  have hsep := sep_prefix r (S2Pre inst r i b) T hP
  intro s hs
  exact PhaseCertS2Step.s2_q_all inst r d hadm i b htop hbi s (fun s' hs' => (hP s' (by omega)).2)
    (fun s' hs' => hsep s' (by omega)) (fun s' hs' => hnr s' (by omega)) s le_rfl

/-- The colours `IsH` are kept up to `T` (helper). -/
theorem cut_closeH {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (T : ℕ)
    (hQ : ∀ s < T, PhaseCertS2Step.SQ inst r i b s) (hP : ∀ s < T, S2Pre inst r i b s)
    (hnr : ∀ s < T, ¬ ReadyS1 r s) (j : Fin k) (w : ℕ) (hw : IsH (colAt r w j)) :
    ∀ w', w ≤ w' → w' ≤ T → IsH (colAt r w' j) := by
  intro w' hww'
  induction w', hww' using Nat.le_induction with
  | base => intro _; exact hw
  | succ n hn ih =>
    intro hn1
    have hc := ih (by omega)
    by_cases he : colAt r (n + 1) j = colAt r n j
    · rw [he]; exact hc
    · obtain ⟨s, hs, -, -, hcs, σ, -, hout⟩ := EntryLook.entry_look inst r d hadm n j he
      have hout' : colAt r (n + 1) j =
          (gRule σ (r.posAt s j) (colAt r s j) (viewAt r s j)).1 := hout
      rw [hout']
      have hT := PhaseCertS2Step.s2_notwo htop (hQ s (by omega)) (hP s (by omega))
        (hnr s (by omega)) j σ
      have hc' : IsH (colAt r s j) := by rw [hcs]; exact hc
      exact PhaseCertS2Step.s2_high σ _ _ _ hc' hT

/-- One step of the `x` clause of a robot showing an `IsH` colour (helper). -/
theorem cut_xw_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (j : Fin k) (X : ℝ)
    (w : ℕ) (hc : IsH (colAt r w j)) (h : XW r j X w) : XW r j X (w + 1) := by
  have hcs := PhaseCertS1Step.p1_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state w) (r.adv w) (r.ev w) j
  rw [← PhaseCertS1Step.p1_step_state] at hcs
  rcases hcs with ⟨hc1, hp⟩ | ⟨hidle, hc1, hp⟩ | ⟨hev, a', cf, hph, -⟩ | ⟨y, q, hy, -, -, hp⟩ |
      ⟨-, y, hy, hc1, hp⟩
  · have hpos : r.posAt (w + 1) j = r.posAt w j := by
      show ((r.state (w + 1)).conf j).1.1 = _
      rw [hc1]; rfl
    refine ⟨fun y hy => h.1 y (by rw [← hp]; exact hy), fun hn => ?_⟩
    rw [hpos]
    exact h.2 (fun y hy => hn y (by rw [hp]; exact hy))
  · have hpos : r.posAt (w + 1) j = r.posAt w j := by
      show ((r.state (w + 1)).conf j).1.1 = _
      rw [hc1]; rfl
    refine ⟨fun y hy => (by rw [hp] at hy; cases hy), fun _ => ?_⟩
    rw [hpos]
    exact h.2 (fun y hy => by rw [hidle] at hy; cases hy)
  · obtain ⟨hposcf, σ, hσ, -, hph'⟩ := Bridge.compute_gRule inst r d hadm w j a' cf hev hph
    have hcf2 := (tgt_looked inst r d hadm w j a' cf hph).2.1
    have hc' : (cf j).2 = cHmove ∨ (cf j).2 = cAmove ∨ (cf j).2 = cPivot := by
      rw [hcf2]; exact hc
    have hx : (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).2 0 = r.posAt w j 0 := by
      have hg := g_x_fixed hσ (cf j).1 (cf j).2 (gviewF cf j) hc'
      rw [← hposcf]; exact hg
    have hX : r.posAt w j 0 = X := h.2 (fun y hy => by rw [hph] at hy; cases hy)
    refine ⟨fun y hy => ?_, fun hn => absurd hph' (hn _)⟩
    rw [hph'] at hy
    injection hy with hy
    rw [← hy, hx, hX]
  · exact ⟨fun y' hy' => h.1 y' (by rw [← hp]; exact hy'), fun hn => absurd (hp.trans hy) (hn y)⟩
  · refine ⟨fun y' hy' => (by rw [hp] at hy'; cases hy'), fun _ => ?_⟩
    have hpos : r.posAt (w + 1) j = y := by
      show ((r.state (w + 1)).conf j).1.1 = _
      rw [hc1]
    rw [hpos]
    exact h.1 y hy

/-- The `x` clause on an interval of `IsH` colours (helper). -/
theorem cut_xw_all {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (j : Fin k) (X : ℝ)
    (w T : ℕ) (hcl : ∀ w', w ≤ w' → w' < T → IsH (colAt r w' j)) (h : XW r j X w) :
    ∀ w', w ≤ w' → w' ≤ T → XW r j X w' := by
  intro w' hww'
  induction w', hww' using Nat.le_induction with
  | base => intro _; exact h
  | succ n hn ih =>
    intro hn1
    exact cut_xw_step inst r d hadm j X n (hcl n hn (by omega)) (ih (by omega))

/-- A `pivot` robot satisfying the `x` clause is at `x = X` (helper). -/
theorem cut_xw_final {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (j : Fin k) (X : ℝ)
    (T : ℕ) (hc : colAt r T j = cPivot) (h : XW r j X T) : r.posAt T j 0 = X := by
  by_cases hm : ∃ y : P, (r.state T).phase j = .moving y
  · obtain ⟨y, hy⟩ := hm
    rw [← piv_pending inst r d hadm T j y hc hy]
    exact h.1 y hy
  · exact h.2 (fun y hy => hm ⟨y, hy⟩)

/-- While `b` shows no `IsH` colour, the robot `i` keeps `pivot` (helper). -/
theorem cut_piv {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (_hbi : b ≠ i) (T : ℕ)
    (hQ : ∀ s < T, PhaseCertS2Step.SQ inst r i b s) (hP : ∀ s < T, S2Pre inst r i b s)
    (hnr : ∀ s < T, ¬ ReadyS1 r s) (w : ℕ) (hw : colAt r w i = cPivot) :
    ∀ w', w ≤ w' → w' ≤ T → ¬ IsH (colAt r w' b) → colAt r w' i = cPivot := by
  intro w' hww'
  induction w', hww' using Nat.le_induction with
  | base => intro _ _; exact hw
  | succ n hn ih =>
    intro hn1 hnb
    have hnb' : ¬ IsH (colAt r n b) := fun h =>
      hnb (cut_closeH inst r d hadm i b htop T hQ hP hnr b n h (n + 1) (by omega) hn1)
    have hc := ih (by omega) hnb'
    by_contra hne
    have hne' : colAt r (n + 1) i ≠ colAt r n i := by rw [hc]; exact hne
    obtain ⟨s, hs, -, -, hcs, σ, hσ, hout⟩ := EntryLook.entry_look inst r d hadm n i hne'
    have hout' : colAt r (n + 1) i =
        (gRule σ (r.posAt s i) (colAt r s i) (viewAt r s i)).1 := hout
    have hsT : s < T := by omega
    have hT := PhaseCertS2Step.s2_notwo htop (hQ s hsT) (hP s hsT) (hnr s hsT) i σ
    have hcard : (pivs ((viewAt r s i).image fun x : P × Col => (flipX σ x.1, x.2))).card ≤ 1 := by
      apply Finset.card_le_one.2
      have key : ∀ x ∈ pivs ((viewAt r s i).image fun x : P × Col => (flipX σ x.1, x.2)),
          x = (flipX σ (r.posAt s i), colAt r s i) := by
        intro x hx
        obtain ⟨hxO, hxc⟩ := Finset.mem_filter.1 hx
        obtain ⟨e, -, rfl⟩ := PhaseCertS1Step.p1_mem r s i σ hxO
        have hec : colAt r s e ∈ pivFam := hxc
        by_cases hei : e = i
        · rw [hei]
        · exfalso
          by_cases heb : e = b
          · rw [heb] at hec
            have hp := PhaseCertS2Step.s2_piv_col ((hQ s hsT) b).1 hec
            exact hnb (cut_closeH inst r d hadm i b htop T hQ hP hnr b s (Or.inr (Or.inr hp))
              (n + 1) (by omega) hn1)
          · rcases ((hP s hsT) e hei heb).1 with h | h <;> rw [h] at hec <;>
              exact absurd hec (by decide)
      intro x hx y hy
      rw [key x hx, key y hy]
    apply hne
    rw [hout', hcs, hc, PhaseCertS1Step.p1_g1,
      pivot_quiet _ _ (fun h => by have := h.1; omega) hT]

/-- While `b` shows `vertical move`, the robot `i` shows `pivot` (helper). -/
theorem cut_w {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (hbi : b ≠ i) (T : ℕ)
    (hQ : ∀ s < T, PhaseCertS2Step.SQ inst r i b s) (hP : ∀ s < T, S2Pre inst r i b s)
    (hnr : ∀ s < T, ¬ ReadyS1 r s)
    (hsep : ∀ s < T, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y)) :
    ∀ v, v ≤ T → colAt r v b = cVmove → colAt r v i = cPivot := by
  intro v
  induction v with
  | zero =>
    intro _ h
    rw [col_zero inst r d hadm b] at h
    exact absurd h (by decide)
  | succ n ih =>
    intro hn h
    have hnb : ¬ IsH (colAt r (n + 1) b) := by
      rw [h]; intro h'; rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    by_cases he : colAt r (n + 1) b = colAt r n b
    · have hi := ih (by omega) (he.symm.trans h)
      exact cut_piv inst r d hadm i b htop hbi T hQ hP hnr n hi (n + 1) (by omega) hn hnb
    · obtain ⟨s, hs, -, -, hcs, σ, hσ, hout⟩ := EntryLook.entry_look inst r d hadm n b he
      have hout' : colAt r (n + 1) b =
          (gRule σ (r.posAt s b) (colAt r s b) (viewAt r s b)).1 := hout
      have hsT : s < T := by omega
      have hQs := hQ s hsT
      have hT := PhaseCertS2Step.s2_notwo htop hQs (hP s hsT) (hnr s hsT) b σ
      rcases PhaseCertS2Step.s2_cases (hQs b).1 with hc | hc | hc | hc | hc | hc | hc
      · -- off
        rw [PhaseCertS1Step.p1_g1, hc, PhaseCertS1Step.p1_b_off _ _ _ (Or.inl rfl) hT] at hout'
        rcases PhaseCertS2Step.s2_sel (flipX σ (r.posAt s b))
            ((viewAt r s b).image fun x : P × Col => (flipX σ x.1, x.2)) with
          e | ⟨e, -⟩ | ⟨hab, -⟩ | ⟨hab, hall, -⟩
        · rw [e, h] at hout'
          have h2 : cVmove = cOff := hout'
          exact absurd h2 (by decide)
        · rw [e, h] at hout'
          have hm : ∀ p O, markCol p O = cCand ∨ markCol p O = cMid := by
            intro p O; unfold markCol; split_ifs <;> simp
          have h2 : cVmove = markCol (flipX σ (r.posAt s b))
              ((viewAt r s b).image fun x : P × Col => (flipX σ x.1, x.2)) := hout'
          rcases hm (flipX σ (r.posAt s b))
              ((viewAt r s b).image fun x : P × Col => (flipX σ x.1, x.2)) with e' | e' <;>
            rw [e'] at h2 <;> exact absurd h2 (by decide)
        · exfalso
          have hbs := ((hQs b).2.2.2.1 (Or.inr rfl) (Or.inl hc)).1
          have his := ((hQs i).2.2.2.2.2 rfl).1
          have hlt : r.posAt s b 1 < r.posAt s i 1 := by
            rw [hbs]; linarith [htop b hbi]
          have hne := PhaseCertS2Step.s2_above_ne r s (hsep s hsT) b i σ hlt
          rw [hab] at hne
          exact Finset.not_nonempty_empty hne
        · obtain ⟨x, hx⟩ := hab
          have hxO := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
          obtain ⟨e, -, rfl⟩ := PhaseCertS1Step.p1_mem r s b σ hxO
          have hec : colAt r s e = cPivot := hall (flipX σ (r.posAt s e), colAt r s e) hx
          have hei : e = i := by
            by_contra hei
            by_cases heb : e = b
            · rw [heb, hc] at hec; exact absurd hec (by decide)
            · rcases ((hP s hsT) e hei heb).1 with h' | h' <;> rw [h'] at hec <;>
                exact absurd hec (by decide)
          rw [hei] at hec
          exact cut_piv inst r d hadm i b htop hbi T hQ hP hnr s hec (n + 1) (by omega) hn hnb
      · exact absurd hc ((hQs b).2.2.2.2.1 hbi).2
      · exact absurd hc ((hQs b).2.2.2.2.1 hbi).1
      · exact absurd (hcs.symm.trans hc) (fun h' => he (h.trans h'.symm))
      all_goals
        exfalso
        exact hnb (cut_closeH inst r d hadm i b htop T hQ hP hnr b s (by rw [hc]; first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
          (n + 1) (by omega) hn)

/-- **The gap of a horizontal move** (rule level, global coordinates): the horizontal target of
a `vertical move` robot is at least `14` away, horizontally, from every seen robot. -/
theorem cut_gap {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col)) (q : P × Col)
    (hq : q ∈ oth p O) (hs : 2 ≤ dist q.1 p) :
    14 ≤ |(gRule σ p cVmove O).2 0 - q.1 0| := by
  have h1 : (gRule σ p cVmove O).2 = flipX σ (hDest (flipX σ p) (flipO σ O)) := by
    show flipX σ (bRule (flipX σ p) cVmove (flipO σ O)).2 = _
    simp [PhaseCertS1Step.p1_b_vmove]
  rw [h1, flip_apply0]
  have hx' := oth_flip' hσ hq
  have hc := hDest_clearance (flipX σ p) (flipO σ O) _ hx'
    (by show 2 ≤ dist (flipX σ q.1) (flipX σ p); rw [flip_dist hσ]; exact hs)
    (pc_abs_x _ _)
  have hc' : 14 ≤ |hDest (flipX σ p) (flipO σ O) 0 - σ * q.1 0| := by
    have e : (flipX σ q.1, q.2).1 0 = σ * q.1 0 := flip_apply0 σ q.1
    rw [e] at hc; exact hc
  have e2 : σ * hDest (flipX σ p) (flipO σ O) 0 - q.1 0 =
      σ * (hDest (flipX σ p) (flipO σ O) 0 - σ * q.1 0) := by
    rw [mul_sub, ← mul_assoc, sq_sigma hσ, one_mul]
  have hab : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [e2, abs_mul, hab, one_mul]
  exact hc

/-- the S2 gap. -/
theorem s2_gap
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
    (T : ℕ) (hP : ∀ s ≤ T, Inv r s ∧ S2Pre inst r i b s) (hnr : ∀ s < T, ¬ ReadyS1 r s)
    (hR : ReadyS1 r T) (hno : NoEntryRule r {i, b} (T - 1))
    (hci : colAt r T i = cPivot) (hcb : colAt r T b = cPivot)
    (hy : r.posAt T i 1 = r.posAt T b 1) :
    14 ≤ |r.posAt T i 0 - r.posAt T b 0| := by
  have hsep0 := sep_prefix r (S2Pre inst r i b) T hP
  have hsep : ∀ s < T, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y) :=
    fun s hs => hsep0 s hs.le
  have hQ := cut_q inst r d hadm i b htop hbi T hP hnr
  have hP' : ∀ s < T, S2Pre inst r i b s := fun s hs => (hP s hs.le).2
  have hbH : IsH (colAt r T b) := Or.inr (Or.inr hcb)
  classical
  have hex : ∃ n, IsH (colAt r n b) ∧ n ≤ T := ⟨T, hbH, le_rfl⟩
  obtain ⟨hn0H, hn0T⟩ := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, col_zero inst r d hadm b] at hn0H
    rcases hn0H with h | h | h <;> exact absurd h (by decide)
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hunH : ¬ IsH (colAt r u b) := fun h =>
    Nat.find_min hex (by omega : u < Nat.find hex) ⟨h, by omega⟩
  rw [hu] at hn0H hn0T
  have huT : u < T := by omega
  rcases PhaseCertS2Step.s2_ev inst r d hadm u b with ⟨hcol, -, -⟩ |
      ⟨m, σ, hm, -, hidle, hσ, hcm, -, hcol, hph⟩ | ⟨hcol, -⟩ | ⟨hcol, -⟩
  · rw [hcol] at hn0H; exact absurd hn0H hunH
  · have hmT : m < T := by omega
    have hT := PhaseCertS2Step.s2_notwo htop (hQ m hmT) (hP' m hmT) (hnr m hmT) b σ
    have hbv : colAt r m b = cVmove := by
      have hH := hn0H
      rw [hcol] at hH
      have low : colAt r m b = cOff ∨ colAt r m b = cMid ∨ colAt r m b = cCand → False := by
        intro hc
        rcases (PhaseCertS2Step.s2_low htop hbi (hQ m hmT) (hP' m hmT) (hsep m hmT) b σ hσ hT
          hc).1 with ⟨h1, -⟩ | ⟨h1, -⟩
        · rcases h1 with e | e | e <;> rw [e] at hH <;> rcases hH with h | h | h <;>
            exact absurd h (by decide)
        · rw [h1] at hH; rcases hH with h | h | h <;> exact absurd h (by decide)
      rcases PhaseCertS2Step.s2_cases (hQ m hmT b).1 with hc | hc | hc | hc | hc | hc | hc
      · exact absurd (Or.inl hc) low
      · exact absurd (Or.inr (Or.inl hc)) low
      · exact absurd (Or.inr (Or.inr hc)) low
      · exact hc
      all_goals exact absurd (by rw [hcm, hc]; first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hunH
    have hip : colAt r m i = cPivot :=
      cut_w inst r d hadm i b htop hbi T hQ hP' hnr hsep m hmT.le hbv
    have hbh : inst.start i 1 + 8 < r.posAt m b 1 :=
      ((hQ m hmT b).2.2.1 hbv).2 (fun y hy => by rw [hidle] at hy; cases hy)
    have hih : inst.start i 1 + 8 < r.posAt m i 1 :=
      ((hQ m hmT i).2.1 (by rw [hip]; decide)).1
    have hsee : SeesFatBoundary (r.posAt m) b i :=
      PivotsS1AlignSight.al_sight (r.posAt m) b i hbi (inst.start i 1) (by linarith)
        (by linarith) (fun l hlb hli => by
          rw [((hP' m hmT) l hli hlb).2.1]; exact (htop l hli).le)
    have hsib := hsep m hmT i b (Ne.symm hbi)
    have hmem := view_oth r m b i (Ne.symm hbi) hsee hsib
    have hgap := cut_gap hσ (r.posAt m b) (viewAt r m b) _ hmem hsib
    rw [hbv] at hph
    have hXb : XW r b ((gRule σ (r.posAt m b) cVmove (viewAt r m b)).2 0) (u + 1) :=
      ⟨fun y hy => (by rw [hph] at hy; injection hy with e; rw [← e]), fun hn => absurd hph (hn _)⟩
    have hXbT := cut_xw_all inst r d hadm b _ (u + 1) T
      (fun w' h1 h2 => cut_closeH inst r d hadm i b htop T hQ hP' hnr b (u + 1) hn0H w' h1 h2.le)
      hXb T (by omega) le_rfl
    have hXi : XW r i (r.posAt m i 0) m :=
      ⟨fun y hy => (by rw [piv_pending inst r d hadm m i y hip hy]), fun _ => rfl⟩
    have hXiT := cut_xw_all inst r d hadm i _ m T
      (fun w' h1 h2 => cut_closeH inst r d hadm i b htop T hQ hP' hnr i m (Or.inr (Or.inr hip))
        w' h1 h2.le) hXi T hmT.le le_rfl
    rw [cut_xw_final inst r d hadm i _ T hci hXiT, cut_xw_final inst r d hadm b _ T hcb hXbT,
      abs_sub_comm]
    exact hgap
  · rw [hcol] at hn0H; exact absurd hn0H hunH
  · rw [hcol] at hn0H; exact absurd hn0H hunH

/-- plain pivots before `T`. -/
theorem s2_plain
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
    (T : ℕ) (hP : ∀ s ≤ T, Inv r s ∧ S2Pre inst r i b s) (hnr : ∀ s < T, ¬ ReadyS1 r s)
    (hR : ReadyS1 r T) (hno : NoEntryRule r {i, b} (T - 1))
    (hci : colAt r T i = cPivot) (hcb : colAt r T b = cPivot)
    (hy : r.posAt T i 1 = r.posAt T b 1) :
    ∀ m < T, ∀ j, colAt r m j ∈ pivFam → colAt r m j = cPivot := by
  have hQ := cut_q inst r d hadm i b htop hbi T hP hnr
  intro m hm j h
  exact PhaseCertS2Step.s2_piv_col (hQ m hm j).1 h

/-- no two-pivot view before `T`. -/
theorem s2_single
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
    (T : ℕ) (hP : ∀ s ≤ T, Inv r s ∧ S2Pre inst r i b s) (hnr : ∀ s < T, ¬ ReadyS1 r s)
    (hR : ReadyS1 r T) (hno : NoEntryRule r {i, b} (T - 1))
    (hci : colAt r T i = cPivot) (hcb : colAt r T b = cPivot)
    (hy : r.posAt T i 1 = r.posAt T b 1) :
    ∀ m < T, ∀ j σ, ¬ TwoPiv ((viewAt r m j).image (fun x => (flipX σ x.1, x.2))) := by
  have hQ := cut_q inst r d hadm i b htop hbi T hP hnr
  intro m hm j σ
  exact PhaseCertS2Step.s2_notwo htop (hQ m hm) (hP m hm.le).2 (hnr m hm) j σ

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2Cut
