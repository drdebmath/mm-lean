module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificate

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the phase certificate for the S1 consumers (#6199)

Migration of the case-S1 pieces of hub task #924 to the proved phase certificate (#3721): same model,
same program `bhagatProg`, same admitted runs.  [Bhagat2024Fat] §3.2 case S1, Lemma 3.1 (pp. 87-89).
`Y` is the topmost start line, `a` and `b` its two ends.  The proofs of this file use only
`PhaseCertificate` and its pieces.

| source / replaced declaration | Lean name | status |
|---|---|---|
| `SepAll.sep_all` (#3515) | `sep_all_cert` | PROVED |
| `PivotsS1Inv.iv_all` (#3500) | `iv_all_cert` | PROVED |
| `PivotsS1Inv.inv_s1` (#3500), [Bhagat2024Fat] §3.2 case S1 | `inv_s1_cert` | PROVED |
| while an end is `off` the other end is not `pivot` (helper) | `partner_not_pivot` | PROVED |
| `NoBranch4S1.no_branch4_s1` (#3452) for the two ends, as `PivotsS1UpLeft.up_left` uses it | `no_branch4_end_cert` | PROVED |
| `NoBranch4S1.no_branch4_s1` for the other robots | - | NOT STATED here (see `PhaseCertificate.no_entry_s1_cert`) |

`ReadyS1` and `G` are the copies of `PivotsS1Inv.Ready` and `PivotsS1Inv.G` in
`PhaseCertificateCore`; they unfold to the same propositions.  `inv_s1_cert` writes the ready time
out, as `inv_s1` does.

Proof of `no_branch4_end_cert`.  After the first ready time both ends show a pivot colour, so an
`off` end is before it and `G` holds.  Then only the other end can show `pivot`, so a branch-4 view
needs that end at `pivot`.  This is impossible (`partner_not_pivot`): the other end leaves the line
only after its nearest line-mate is marked.  If that line-mate is the `off` end itself, it never
leaves.  Otherwise the line-mate is `mid`, and an end at `horizontal move` waits while it sees a
`mid` robot and an `off` robot on the line below (`mid_wait`).
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertUseS1

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryTopB2
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryPreB4

/-- **Every two robots are at distance at least 2 at every time**: the statement of
`SepAll.sep_all` (#3515). -/
theorem sep_all_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ s a b, a ≠ b → 2 ≤ dist (r.posAt s a) (r.posAt s b) := by
  obtain ⟨_, _, _, -, h⟩ := cert_run k inst hk hinj hfat r d hadm
  exact fun s => sep_of_inv r s (h s).1

/-- The S1 clause `G` at `t` when no time before `t` is ready. -/
theorem g_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (Y : ℝ) (a b : Fin k)
    (hS : S1Config inst Y a b) (t : ℕ) (hn : ∀ s < t, ¬ ReadyS1 r s) :
    G inst r Y a b t := by
  have hc := cert_s1 k inst hk hinj hfat r d hadm Y a b hS
  have before : ∀ s < t, G inst r Y a b s := by
    intro s hs
    rcases (hc s).2.2 with ⟨h, -⟩ | ⟨x, y, t₀, -, ht, -, hA⟩
    · exact h
    · exact absurd (readyS1_of_readyW r x y t₀ (hA t₀ le_rfl ht).1) (hn t₀ (by omega))
  cases t with
  | zero => exact g_zero inst r d hadm Y a b
  | succ t =>
    exact PhaseCertS1Step.g_step_s1 k inst hk hinj hfat r d hadm Y a b hS t
      (fun s hs => before s (by omega)) (fun s hs => hn s (by omega))
      (fun s _ => sep_of_inv r s (hc s).1)
      (no_entry_s1_cert k inst hk hinj hfat r d hadm Y a b hS t)

/-- **Invariant of case S1 before the first ready time**: the statement of `PivotsS1Inv.iv_all`
(#3500), with the copies `ReadyS1` and `G`. -/
theorem iv_all_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (_hij : i ≠ j) (_hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ t, (∀ t' < t, ¬ ReadyS1 r t') → G inst r (inst.start i 1) a b t :=
  g_cert k inst hk hinj hfat r d hadm _ a b ⟨htop, hab, ha, hb, hend⟩

/-- **Case S1, positions and colours before the first ready time** ([Bhagat2024Fat] §3.2): the
statement of `PivotsS1Inv.inv_s1` (#3500). -/
theorem inv_s1_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ t, (∀ t' < t, ¬ (∃ x y : Fin k, x ≠ y ∧ colAt r t' x = cPivot ∧ colAt r t' y = cPivot ∧
        r.posAt t' x 1 = r.posAt t' y 1 ∧
        ∀ l, l ≠ x → l ≠ y → (colAt r t' l = cOff ∨ colAt r t' l = cMid) ∧
          r.posAt t' l 1 + 8 < r.posAt t' x 1)) →
      (∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
        r.posAt t l = inst.start l ∧ (inst.start l 1 < inst.start i 1 → colAt r t l = cOff)) ∧
      ∀ c, (c = a ∨ c = b) →
        ((colAt r t c = cOff ∨ colAt r t c = cCand) ∧ r.posAt t c = inst.start c) ∨
        (colAt r t c = cVmove ∧ inst.start i 1 ≤ r.posAt t c 1) ∨
        ((colAt r t c = cHmove ∨ colAt r t c = cAmove ∨ colAt r t c = cPivot) ∧
          inst.start i 1 + 8 < r.posAt t c 1) := by
  intro t ht
  have hG := iv_all_cert k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb hend t
    (fun t' h => ht t' h)
  refine ⟨fun l hla hlb => ?_, fun c hc => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := (hG l).1 hla hlb
    exact ⟨h1, h2, h3⟩
  · rcases (hG c).2 hc with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-! ## No branch-4 view at an `off` end -/

/-- No rule of an end in a colour of the selection or the adjustment outputs `off`. -/
theorem end_rule_ne_off (p : P) (c : Col) (O : Finset (P × Col))
    (hc : c = cCand ∨ c = cVmove ∨ c = cHmove ∨ c = cAmove ∨ c = cPivot) :
    (bRule p c O).1 ≠ cOff := by
  have hq : c ∈ qFam → (bRule p c O).1 ≠ cOff := fun h he => by
    have := q_rule p c O h
    rw [he] at this
    exact absurd this (by decide)
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · change (candRule p O).1 ≠ cOff
    unfold candRule
    split
    · exact (by decide : cVmove ≠ cOff)
    · exact (by decide : cCand ≠ cOff)
  · rw [vmove_out]; exact (by decide : cHmove ≠ cOff)
  all_goals exact hq (by decide)

/-- An end that shows `off` has shown `off` since the start. -/
theorem end_off_before {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    {Y : ℝ} {a b : Fin k} {m : ℕ} (hg : ∀ s ≤ m, G inst r Y a b s)
    {e : Fin k} (he : e = a ∨ e = b) (ho : colAt r m e = cOff) :
    ∀ s ≤ m, colAt r s e = cOff := by
  intro s hs
  induction hs using Nat.decreasingInduction with
  | self => exact ho
  | of_succ s hs ih =>
    by_contra h
    obtain ⟨u, -, -, -, hu, σ, -, hc⟩ :=
      EntryLook.entry_look inst r d hadm s e (by rw [ih]; exact Ne.symm h)
    refine end_rule_ne_off (flipX σ (r.posAt u e)) (colAt r u e) (flipO σ (viewAt r u e)) ?_
      (hc.symm.trans ih)
    rw [hu]
    rcases (hg s hs.le e).2 he with ⟨h1 | h1, -⟩ | ⟨h1, -⟩ | ⟨h1 | h1 | h1, -⟩
    · exact absurd h1 h
    all_goals simp [h1]

/-- **While one end is `off`, the other end is not `pivot`** (case S1 before the first ready time,
[Bhagat2024Fat] §3.2).  `n` is a robot of the topmost start line, possibly `b` itself, that `a` sees
while both stand at their start points. -/
theorem partner_not_pivot {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    {Y : ℝ} {a b : Fin k} {m : ℕ} (top : ∀ i, inst.start i 1 ≤ Y)
    (hg : ∀ s ≤ m, G inst r Y a b s) (hn : ∀ s ≤ m, ¬ ReadyS1 r s)
    (sep : ∀ s ≤ m, ∀ x y, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    {n : Fin k} (na : n ≠ a) (hnY : inst.start n 1 = Y) (hb : inst.start b 1 = Y)
    (line : ∀ s ≤ m, r.posAt s a = inst.start a → r.posAt s n = inst.start n →
      (r.posAt s n, colAt r s n) ∈ lineS (r.posAt s a) (viewAt r s a))
    (ho : colAt r m b = cOff) : colAt r m a ≠ cPivot := by
  have off := end_off_before d hadm hg (.inr rfl) ho
  have pb : ∀ s ≤ m, r.posAt s b = inst.start b := fun s hs =>
    ground_pos ((hg s hs b).2 (.inr rfl)) (.inl (off s hs))
  have nopiv : ∀ s ≤ m, colAt r s a ∉ pivFam → ∀ j, colAt r s j ∉ pivFam := by
    intro s hs h j
    by_cases ja : j = a
    · subst j; exact h
    by_cases jb : j = b
    · subst j; rw [off s hs]; decide
    rcases ((hg s hs j).1 ja jb).1 with h | h <;> rw [h] <;> decide
  have H : ∀ t ≤ m, Guard (colAt r t a) (colAt r t n) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      cases t with
      | zero => rw [col_zero inst r d hadm a]; exact .inl (.inl rfl)
      | succ t =>
        by_cases nb : n = b
        · subst n
          have ground : ∀ s ≤ t, Ground (colAt r s a) := fun s hs =>
            (ih s (by omega) (by omega)).resolve_right (fun h => by
              have := h.2
              rw [off s (by omega)] at this
              exact absurd this (by decide))
          by_cases he : colAt r (t + 1) a = colAt r t a
          · rw [he]; exact .inl (ground t le_rfl)
          obtain ⟨s, hs, -, -, -, σ, hσ, hc⟩ := EntryLook.entry_look inst r d hadm t a he
          change colAt r (t + 1) a =
            (bRule (flipX σ (r.posAt s a)) (colAt r s a) (flipO σ (viewAt r s a))).1 at hc
          rw [hc, off (t + 1) ht]
          refine guard_rule _ _ _ _ (.inl (ground s hs)) ?_ ?_ (.inl rfl)
            (fun _ h => absurd h (by decide)) ?_
          · intro x hx
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨j, _, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).mp hz
            exact nopiv s (by omega) (guard_np (ih s (by omega) (by omega))) j
          · intro h
            unfold flipO
            rw [EntryRule.er_line hσ]
            exact ⟨_, Finset.mem_image_of_mem _ (line s (by omega)
              (ground_pos ((hg s (by omega) a).2 (.inl rfl)) h) (pb s (by omega))),
              off s (by omega)⟩
          · rw [← hc]
            rcases (hg _ ht a).2 (.inl rfl) with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h | h | h, _⟩ <;>
              rw [h] <;> decide
        · refine guard_next d hadm top hg hn (.inl rfl) na nb ht
            (fun s hs => ih s (by omega) (by omega))
            (fun s hs => nopiv s (by omega) (guard_np (ih s (by omega) (by omega))))
            (fun s hs h => line s (by omega) (ground_pos ((hg s (by omega) a).2 (.inl rfl)) h)
              (g_unmoved (hg s (by omega)) n na nb)) ?_
          intro s hs hh hm σ hσ
          have gs := hg s (by omega)
          have high : Y < r.posAt s a 1 := by
            rcases (gs a).2 (.inl rfl) with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
            all_goals first | (rw [hh] at h; exact absurd h (by decide)) | linarith
          refine mid_wait (l := b) (n := n) (sep s (by omega)) high ?_
            (by rw [pb s (by omega), hb]) (by rw [g_unmoved gs n na nb, hnY])
            (off s (by omega)) hm hσ
          intro w hw
          by_cases he : w = b
          · subst w; rw [pb s (by omega), hb]
          rw [g_unmoved gs w hw he]
          exact top w
  intro hp
  have np := guard_np (H m le_rfl)
  rw [hp] at np
  exact np (by decide)

/-- **No branch-4 view at an `off` end of the topmost start line** ([Bhagat2024Fat] §3.2 case S1,
Lemma 3.1): what `PivotsS1UpLeft.up_left` (#3610) uses of `NoBranch4S1.no_branch4_s1` (#3452).  At
every time of the run, before or after the first ready time. -/
theorem no_branch4_end_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (_hij : i ≠ j) (_hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ s c, (c = a ∨ c = b) → colAt r s c = cOff →
      ¬ EntryRule.Branch4 (r.posAt s c) (gviewF (fun j => (r.posAt s j, colAt r s j)) c) := by
  intro s c hc hoff hB
  have cfg : S1Config inst (inst.start i 1) a b := ⟨htop, hab, ha, hb, hend⟩
  have cert := cert_s1 k inst hk hinj hfat r d hadm _ a b cfg
  have hn : ∀ u ≤ s, ¬ ReadyS1 r u := by
    rcases (cert s).2.2 with ⟨-, h⟩ | ⟨x, y, t₀, hxy, ht, -, hA⟩
    · exact h
    · exfalso
      have piv := (hA s ht le_rfl).2.2.1
      have hm : c ∈ ({x, y} : Finset (Fin k)) := by
        rw [hxy]; simpa only [Finset.mem_insert, Finset.mem_singleton] using hc
      have hp : colAt r s c ∈ pivFam := by
        rcases Finset.mem_insert.1 hm with h | h
        · rw [h]; exact piv.1
        · rw [Finset.mem_singleton.1 h]; exact piv.2.1
      rw [hoff] at hp
      exact absurd hp (by decide)
  have hg : ∀ u ≤ s, G inst r (inst.start i 1) a b u := fun u hu =>
    g_cert k inst hk hinj hfat r d hadm _ a b cfg u (fun v hv => hn v (by omega))
  have sep := fun u (_ : u ≤ s) => sep_of_inv r u (cert u).1
  have hExa : Ext inst (inst.start i 1) (-1) a := ⟨ha, fun l hl hla => by
    have h1 := (hend l hl).1
    have hne : inst.start l 0 ≠ inst.start a 0 :=
      fun he => hla (hinj (PhaseCertificate.point_ext he (hl.trans ha.symm)))
    have := lt_of_le_of_ne h1 (Ne.symm hne)
    linarith⟩
  have hExb : Ext inst (inst.start i 1) 1 b := ⟨hb, fun l hl hlb => by
    have h1 := (hend l hl).2
    have hne : inst.start l 0 ≠ inst.start b 0 :=
      fun he => hlb (hinj (PhaseCertificate.point_ext he (hl.trans hb.symm)))
    have := lt_of_le_of_ne h1 hne
    linarith⟩
  have xi := xi_all inst r d hadm _ htop a b hab hExa hExb s
    (fun u hu => ⟨(cert u).1, hg u hu⟩) (fun u hu => hn u hu.le) s le_rfl
  have gap := start_gap (hfat a b hab) (ha.trans hb.symm) (hend b hb).1
  have sight (u : ℕ) (hu : u ≤ s) (x y : Fin k) (adj : Adj inst (inst.start i 1) x y) :=
    adj_seen cfg (hg u hu) (xi u hu).1.1 (xi u hu).2.1 hfat (sep u hu) adj
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by rw [hB.1]; exact Nat.one_pos)
  have hzc := hB.2.1 z hz
  obtain ⟨e, hec, rfl⟩ := PhaseCertificate.oth_view (Finset.mem_filter.mp hz).1
  change colAt r s e = cPivot at hzc
  have hee : e = a ∨ e = b := by
    by_contra h
    push Not at h
    rcases ((hg s le_rfl e).1 h.1 h.2).1 with h | h <;> rw [hzc] at h <;>
      exact absurd h (by decide)
  rcases hc with rfl | rfl <;> rcases hee with rfl | rfl
  · exact hec rfl
  · obtain ⟨n, an, -, -⟩ := near_side (inst := inst) (l := e) (w := c) hb ha (-1) (.inr rfl)
      (by linarith)
    exact partner_not_pivot d hadm htop (fun u hu => g_swap (hg u hu)) hn sep an.2.2.1.symm
      an.2.1 ha (fun u hu h h' => sight u hu e n an h h') hoff hzc
  · obtain ⟨n, an, -, -⟩ := near_side (inst := inst) (l := e) (w := c) ha hb 1 (.inl rfl)
      (by linarith)
    exact partner_not_pivot d hadm htop hg hn sep an.2.2.1.symm
      an.2.1 hb (fun u hu h h' => sight u hu e n an h h') hoff hzc
  · exact hec rfl

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertUseS1
