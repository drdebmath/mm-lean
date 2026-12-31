module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Step
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2NoEntPreWin
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2NoEntPreEnt

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS2NoEntPre (piece of #3799)

**Non-entry before the first ready time.** An idle *Look* of a robot `l ∉ {i, b}` not showing
a colour of `candFam ∪ pivFam`, at a pre-ready time, has a rule output outside `candFam ∪ pivFam`.

Common hypotheses: an admitted run from a legal start of case S2 (`i` the unique robot of the
topmost start line), and the second pivot `b ≠ i` chosen by the run as the robot with the **first
entering idle Look** among the robots other than `i` (`hfirst`: every idle *Look* of a robot
`l ≠ i` not showing a colour of `candFam ∪ pivFam` whose rule output (for `σ = ±1`) enters
`candFam ∪ pivFam` comes no earlier than such a *Look* of `b`; if no robot other than `i` ever has
an entering *Look*, `b` is any robot `≠ i`).  The choice is rule-level, not colour-level, so that a
robot that crashes between its entering *Look* and its *Compute* is still the second pivot.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 case S2, Lemma 3.1 (#3407, #3443, #3444 in prefix form) | `noent_pre` | PROVED (with pieces #3850 `b4_win`, #3851 `b4_ent`, both done) |
| (helper) an `off` robot marks itself only with a seen `off`/`cand`/`mid` line-mate | `nep_mark` | PROVED |
| (helper) `vertical move`, `horizontal move`, `align move`, `pivot` never mark | `nep_nomark` | PROVED |
| [Bhagat2024Fat] §3.2 case S2 (#3443 for `i`, prefix form): `i` never shows `cand`/`mid` | `nep_ni` | PROVED |
| [Bhagat2024Fat] §3.2 case S2 (#3442, #3443, prefix form): an entering *Look* of `j ≠ i` at its start is branch 4 | `nep_b4` | PROVED |
| (helper) `vertical move` or a colour of `qFam` is kept | `nep_stay` | PROVED |

Proof (hub task #3818).  On the prefix, `S2Pre` holds at every time (`PostQ` would give a ready
time), the positions are separated (`sep_of_inv`), and the S2 prefix invariant
`PhaseCertS2Step.SQ` holds (`s2_q_all`).  By `EntryRule.entry_rule` an entering *Look* of `l` is
`off` with nothing seen above, a seen `cand`/`mid` robot, or the branch-4 view.  Nothing seen above
is impossible: `l` is at its start, below `i` (`SQ`), so `sees_above` gives a seen robot above.  A
seen `cand`/`mid` robot is impossible: robots other than `i` never show them (`SQ`), and neither
does `i` (`nep_ni`: an `off` `i` is at its start, and a seen line-mate showing `off`/`cand`/`mid`
would be a robot at its start on the topmost start line).  So `l` sees the branch-4 view.  By
`hfirst`, `b` took an entering idle *Look* at `m' ≤ m`; there `b` is `off` at its start (`SQ`) and
its view is branch 4 by the same argument.  If `b` has shown no leader colour up to `m`, piece
#3850 (`b4_win`) refutes the two branch-4 *Look*s; otherwise `b` shows one at `m` (`nep_stay`; `b` never shows `cand`) and
piece #3851 (`b4_ent`) refutes the branch-4 *Look* of `l`.  Axioms of the helpers: propext,
Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2NoEntPre

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- An `off` robot turns `cand` or `mid` only with a seen line-mate showing `off`, `cand` or
`mid` (branches 1 and 2 of `selectRule`; the intermediate rule never marks). -/
theorem nep_mark (p : P) (O : Finset (P × Col))
    (h : (bRule p cOff O).1 = cCand ∨ (bRule p cOff O).1 = cMid) :
    ∃ x ∈ lineS p O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid := by
  have hb : bRule p cOff O = offRule p cOff O := by
    unfold bRule
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl rfl))]
  rw [hb] at h
  unfold offRule at h
  split_ifs at h with hT
  · exfalso
    unfold interRule at h
    split_ifs at h <;> rcases h with h | h <;> (simp only at h; exact absurd h (by decide))
  · unfold selectRule at h
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.2 rfl))] at h
    by_cases h1 : aboveS p O = ∅ ∧ (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at h
      by_cases h2 : lineS p O = ∅
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at h
        rcases h with h | h <;> (simp only at h; exact absurd h (by decide))
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 h2
        exact ⟨x, hx, h1.2 x (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h
      by_cases h3 : (aboveS p O).Nonempty ∧ (∀ x ∈ aboveS p O, x.2 ∈ moverS1) ∧
          (∃ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid)
      · obtain ⟨x, hx, hc⟩ := h3.2.2
        exact ⟨x, hx, Or.inr hc⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at h
        split_ifs at h <;> rcases h with h | h <;> (simp only at h; exact absurd h (by decide))

/-- `vertical move`, `horizontal move`, `align move` and `pivot` never output `cand` or `mid`. -/
theorem nep_nomark (σ : ℝ) (p : P) (c : Col) (O : Finset (P × Col))
    (hc : c = cVmove ∨ c = cHmove ∨ c = cAmove ∨ c = cPivot) :
    (gRule σ p c O).1 ≠ cCand ∧ (gRule σ p c O).1 ≠ cMid := by
  rw [PhaseCertS1Step.p1_g1]
  rcases hc with rfl | hc
  · rw [vmove_out]
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only at h <;> exact absurd h (by decide)
  · have hq := q_rule (flipX σ p) c (O.image fun x : P × Col => (flipX σ x.1, x.2))
      (by rcases hc with rfl | rfl | rfl <;> decide)
    exact ⟨fun h => absurd (h ▸ hq) (by decide), fun h => absurd (h ▸ hq) (by decide)⟩

/-- **`i` is never marked** (case S2, on the prefix): `i` never shows `cand` or `mid` up to `m`.
An `off` `i` is at its start, and a seen line-mate of the start of `i` would be a robot at its
start (`S2Pre`, or `b` showing `off`) on the topmost start line. -/
theorem nep_ni {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (m : ℕ)
    (hS2 : ∀ s ≤ m, S2Pre inst r i b s) (hQ : ∀ s ≤ m, PhaseCertS2Step.SQ inst r i b s) :
    ∀ s ≤ m, colAt r s i ≠ cCand ∧ colAt r s i ≠ cMid := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    rcases s with _ | t
    · rw [col_zero inst r d hadm i]
      exact ⟨by decide, by decide⟩
    by_cases hne : colAt r (t + 1) i = colAt r t i
    · rw [hne]
      exact ih t (Nat.lt_succ_self t) (by omega)
    obtain ⟨u, hut, -, -, -, σ, hσ, hcol⟩ := EntryLook.entry_look inst r d hadm t i hne
    have hum : u ≤ m := by omega
    have hIu := ih u (by omega) hum
    rw [hcol]
    rcases PhaseCertS2Step.s2_cases (hQ u hum i).1 with hc | hc | hc | hc | hc | hc | hc
    · have hpi : r.posAt u i = inst.start i :=
        ((hQ u hum i).2.2.2.1 (Or.inl rfl) (Or.inl hc)).1
      rw [hc]
      suffices hn : ¬ ((gRule σ (r.posAt u i) cOff
          (gviewF (fun j => (r.posAt u j, colAt r u j)) i)).1 = cCand ∨
          (gRule σ (r.posAt u i) cOff
          (gviewF (fun j => (r.posAt u j, colAt r u j)) i)).1 = cMid) from
        ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩
      intro hcm
      obtain ⟨x, hx, hxc⟩ := nep_mark (flipX σ (r.posAt u i))
        ((gviewF (fun j => (r.posAt u j, colAt r u j)) i).image
          fun x : P × Col => (flipX σ x.1, x.2)) hcm
      rw [EntryRule.er_line hσ] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      simp only [lineS, oth, Finset.mem_filter] at hy
      obtain ⟨⟨hyO, hyp⟩, hyl⟩ := hy
      obtain ⟨e, -, rfl⟩ := (Bridge.fb_mem_gviewF _ i y).1 hyO
      have hei : e ≠ i := fun h => hyp (by rw [h])
      have h5 := (hQ u hum e).2.2.2.2.1 hei
      have hce : colAt r u e = cOff := by
        rcases hxc with h | h | h
        · exact h
        · exact absurd h h5.1
        · exact absurd h h5.2
      have hpe : r.posAt u e = inst.start e := by
        by_cases heb : e = b
        · rw [heb] at hce ⊢
          exact ((hQ u hum b).2.2.2.1 (Or.inr rfl) (Or.inl hce)).1
        · exact (hS2 u hum e hei heb).2.1
      have h1 : r.posAt u e 1 = r.posAt u i 1 := hyl
      rw [hpe, hpi] at h1
      linarith [htop e hei]
    · exact absurd hc hIu.2
    · exact absurd hc hIu.1
    · rw [hc]; exact nep_nomark σ _ _ _ (Or.inl rfl)
    · rw [hc]; exact nep_nomark σ _ _ _ (Or.inr (Or.inl rfl))
    · rw [hc]; exact nep_nomark σ _ _ _ (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hc]; exact nep_nomark σ _ _ _ (Or.inr (Or.inr (Or.inr rfl)))

/-- **An entering *Look* of a robot `j ≠ i` at its start is a branch-4 *Look*** (case S2, on the
prefix): `entry_rule` leaves three cases; nothing seen above is impossible (`i` is above the start
of `j`, `sees_above`), and no seen robot shows `cand` or `mid` (`SQ` for `j ≠ i`, `nep_ni` for
`i`). -/
theorem nep_b4 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (i b : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (m : ℕ)
    (hsep : ∀ s ≤ m, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    (hQ : ∀ s ≤ m, PhaseCertS2Step.SQ inst r i b s)
    (hNI : ∀ s ≤ m, colAt r s i ≠ cCand ∧ colAt r s i ≠ cMid)
    (s : ℕ) (hs : s ≤ m) (j : Fin k) (hji : j ≠ i) (hpos : r.posAt s j = inst.start j)
    (hcol : colAt r s j ∉ candFam ∪ pivFam) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hin : (gRule σ (r.posAt s j) (colAt r s j) (viewAt r s j)).1 ∈ candFam ∪ pivFam) :
    colAt r s j = cOff ∧ EntryRule.Branch4 (r.posAt s j) (viewAt r s j) := by
  obtain ⟨hoff, hA | hB | hC⟩ := EntryRule.entry_rule σ hσ _ _ _ hcol hin
  · exfalso
    have hup : r.posAt s j 1 < r.posAt s i 1 := by
      have h6 := ((hQ s hs i).2.2.2.2.2 rfl).1
      rw [hpos]
      linarith [htop j hji]
    obtain ⟨e, hej, he1, hse⟩ := SeesAbove.sees_above (r.posAt s) (hsep s hs) j ⟨i, hup⟩
    have hmem : (r.posAt s e, colAt r s e) ∈ viewAt r s j :=
      (Bridge.fb_mem_gviewF _ j _).2 ⟨e, Or.inr ⟨hej, hse⟩, rfl⟩
    have ha := PhaseCertS1Step.p1_mem_above hmem he1
    rw [hA] at ha
    exact Finset.notMem_empty _ ha
  · exfalso
    obtain ⟨x, hx, hxc⟩ := hB
    obtain ⟨e, -, rfl⟩ := (Bridge.fb_mem_gviewF _ j x).1 hx
    by_cases hei : e = i
    · rw [hei] at hxc
      rcases hxc with h | h
      · exact (hNI s hs).1 h
      · exact (hNI s hs).2 h
    · have h5 := (hQ s hs e).2.2.2.2.1 hei
      rcases hxc with h | h
      · exact h5.1 h
      · exact h5.2 h
  · exact ⟨hoff, hC⟩

/-- A robot showing `vertical move` or a colour of `qFam` keeps one of these colours
(`vmove_out`, `q_rule`); thin application of `PhaseCertS2NoEntPreEnt.e_stay` (hub task #6686). -/
theorem nep_stay {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (j : Fin k) (s : ℕ)
    (h : colAt r s j = cVmove ∨ colAt r s j ∈ qFam) :
    ∀ t, s ≤ t → colAt r t j = cVmove ∨ colAt r t j ∈ qFam :=
  PhaseCertS2NoEntPreEnt.e_stay inst r d hadm j s h

/-- pre-ready non-entry. -/
theorem noent_pre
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
    (m : ℕ) (hP : ∀ s ≤ m, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s)
    (l : Fin k) (hli : l ≠ i) (hlb : l ≠ b) (hev : r.ev m = .look l)
    (hidle : (r.state m).phase l = .idle) (hcol : colAt r m l ∉ candFam ∪ pivFam)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hpre : S2Pre inst r i b m ∧ ∀ s ≤ m, ¬ ReadyS1 r s) :
    (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∉ candFam ∪ pivFam := by
  intro hin
  have hnr : ∀ s ≤ m, ¬ ReadyS1 r s := hpre.2
  have hS2 : ∀ s ≤ m, S2Pre inst r i b s := by
    intro s hs
    rcases (hP s hs).2.2 with h | ⟨x, y, t₀, -, ht₀, -, hall⟩
    · exact h.1
    · exact absurd (readyS1_of_readyW r x y t₀ (hall t₀ le_rfl ht₀).1) (hnr t₀ (ht₀.trans hs))
  have hsep : ∀ s ≤ m, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y) :=
    fun s hs => sep_of_inv r s (hP s hs).1
  have hQ := PhaseCertS2Step.s2_q_all inst r d hadm i b htop hbi m hS2 hsep hnr
  have hNI := nep_ni inst r d hadm i b htop m hS2 hQ
  have hlpos : r.posAt m l = inst.start l := (hS2 m le_rfl l hli hlb).2.1
  obtain ⟨hloff, hB4⟩ := nep_b4 r i b htop m hsep hQ hNI m le_rfl l hli hlpos hcol σ hσ hin
  obtain ⟨m', hm', hev', hidle', hcol', σ', hσ', hin'⟩ :=
    hfirst m l hli hev hidle hcol σ hσ hin
  have hboff : colAt r m' b = cOff := by
    have h5 := (hQ m' hm' b).2.2.2.2.1 hbi
    rcases PhaseCertS2Step.s2_cases (hQ m' hm' b).1 with h | h | h | h | h | h | h
    · exact h
    · exact absurd h h5.2
    · exact absurd h h5.1
    all_goals exfalso; apply hcol'; rw [h]; decide
  have hbpos : r.posAt m' b = inst.start b :=
    ((hQ m' hm' b).2.2.2.1 (Or.inr rfl) (Or.inl hboff)).1
  have hB4' := (nep_b4 r i b htop m hsep hQ hNI m' hm' b hbi hbpos hcol' σ' hσ' hin').2
  by_cases hW : ∀ s ≤ m, colAt r s b ∉ candFam ∪ pivFam
  · exact PhaseCertS2NoEntPreWin.b4_win k inst hk hinj hfat r d hadm i htop b hbi hfirst m hP
      hnr l hli hlb hev hidle hloff hB4 m' hm' hev' hidle' hboff hB4' hW
  · obtain ⟨s, hs, hsb⟩ : ∃ s ≤ m, colAt r s b ∈ candFam ∪ pivFam := by
      by_contra hc
      exact hW fun s hs h => hc ⟨s, hs, h⟩
    exact PhaseCertS2NoEntPreEnt.b4_ent k inst hk hinj hfat r d hadm i htop b hbi hfirst m hP
      hnr l hli hlb hev hidle hloff hB4 m' hm' hev' hidle' hboff hB4'
      (by
        have hc := PhaseCertS2Step.s2_cases (hQ s hs b).1
        have h5 := (hQ s hs b).2.2.2.2.1 hbi
        have hv : colAt r s b = cVmove ∨ colAt r s b ∈ qFam := by
          rcases hc with h | h | h | h | h | h | h
          · exact absurd (h ▸ hsb) (by decide)
          · exact absurd h h5.2
          · exact absurd h h5.1
          · exact Or.inl h
          all_goals exact Or.inr (by rw [h]; decide)
        rcases nep_stay inst r d hadm b s hv m hs with h | h
        · rw [h]; decide
        · exact (by decide : qFam ⊆ candFam ∪ pivFam) h)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2NoEntPre
