module

public import MobilityMatters.Survey.MutualVisibility.Shared.DupLdTb1Side
public import MobilityMatters.Survey.MutualVisibility.Shared.LookSnap
public import MobilityMatters.Survey.MutualVisibility.Shared.OsSegUp
public import MobilityMatters.Survey.MutualVisibility.Shared.DupSaTwoBalls
public import MobilityMatters.Survey.MutualVisibility.Shared.DupLdOffCases
public import MobilityMatters.Survey.MutualVisibility.Shared.DupLdNeTgt
public import MobilityMatters.Survey.MutualVisibility.Shared.OsAboveAvoidingCommon
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryPreB4

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertLookS1OffSecond (piece of #3812)

**To prove** `second_s1`: on every admitted run of case S1, given `Inv` and the prefix certificate
`PhaseQ (G inst r Y a b) r a b` up to `t`, the second-pivot move to `aboveY` of an `off` robot (fourth branch of `selectRule`) at an idle *Look* at `t`
([Bhagat2024Fat] §3.2–3.7, Lemma 3.8).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.8 (case S1) | `second_s1` | PROVED (hub task #3848) |
| helper: an `off` robot's rule (branch 4 colour, stay / `vDest` / branch 4) | `os_b4_col`, `os_off_cases` | PROVED |
| helper: a non-end's target is its position before the first ready time | `os_ne_tgt` | PROVED |
| helper: branch 4 is never seen after the ready time (copy of `PhaseCertNoEntryPostB4.post_b4`) | `os_post_b4` | PROVED |

Proof (hub task #3848).  The snapshot is the configuration at `t` (`os_snap`), so the view is
`viewAt r t i` and the fourth-branch condition is `EntryRule.Branch4` of it.
* After the first ready time (`PostQ`) the view cannot satisfy `Branch4`: both pivots are on
  `L_p`, at least `14` apart and more than `5` above the `off` robot, and the robot sees one of
  them avoiding the other (`os_post_b4`, a copy of `PhaseCertNoEntryPostB4.post_b4`, whose helper
  `above_avoiding` is shared as `Shared.oac_above_avoiding`).
* Before it, a robot other than the ends cannot see `Branch4` (`PhaseCertNoEntryPreB4.pre_b4`).
* The remaining case is real (an end still `off` at its start on the topmost line `Y`, seeing the
  other end as its only robot above, a `pivot`): the move is proved safe.  The seen robot above is
  the other end `c` (every other robot is at its start, not above `Y`); it shows `pivot`, so its
  target is its position (`pivot_target`), and the gap clause `XB` of `xi_all` puts it at least `14`
  off the vertical of `i`.  Every robot other than the ends keeps its target at its start, not above
  `Y` (`os_ne_tgt`: a pending stale *Compute* of an `off`/`mid` robot stays, since the vertical
  move `vDest` needs an empty view above and on its line, refuted by `LowerSeen.lower_seen` or by
  the line-mate seen on the topmost line (`os_tb1_side`, which
  applies `Shared.ld_tb1_side`), and branch 4 is refuted by `pre_b4`).  The geometry of the
  vertical segment is then that of `SafetyOffSecond.look_off_second`.

Imports: `PhaseCertificateCore`, `PhaseCertNoEntryPreB4` and `Shared` modules.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1OffSecond

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- The snapshot of an idle *Look* is the configuration at that time. -/
theorem os_snap {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i : Fin k) (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state (t + 1)).phase i = .looked adv cf) :
    cf = fun j => (r.posAt t j, colAt r t j) :=
  MobilityMatters.Survey.MutualVisibility.Shared.LookSnap.look_snap r t i hev hidle adv cf hph

/-- The colour output by the fourth branch of `selectRule` is `vertical move`. -/
theorem os_b4_col (p : P) (O : Finset (P × Col)) (h2 : ¬ (TwoPiv O ∧ p 1 < pY O))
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

/-- The rule of an `off` robot without two seen pivots: it stays, or it moves by `vDest` (empty
view above and on its line), or the fourth branch holds. -/
theorem os_off_cases (p : P) (O : Finset (P × Col)) (h2 : ¬ (TwoPiv O ∧ p 1 < pY O)) :
    (bRule p cOff O).2 = p ∨ (aboveS p O = ∅ ∧ lineS p O = ∅) ∨
    ((aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (pivs O).card = 1 ∧
      (∀ x ∈ O, x.2 ∉ candFam) ∧
      (∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|)) :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_off_cases p O h2

/-- What the S1 clause says about an end `e`: not below `Y`, and at its start when not above. -/
theorem os_end {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {s : ℕ} {e : Fin k} (h : EN inst r Y s e) (hY : inst.start e 1 = Y) :
    Y ≤ r.posAt s e 1 ∧ (r.posAt s e 1 ≤ Y → r.posAt s e = inst.start e) :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_end h hY

/-- The left end of the topmost start line (as in `PhaseCertNoEntryPreB4.pre_b4`). -/
theorem os_exta {k : ℕ} {inst : PlaneInstance k} (hinj : Function.Injective inst.start)
    {Y : ℝ} {a b : Fin k} (hS : S1Config inst Y a b) : Ext inst Y (-1) a :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_exta hinj hS

/-- The right end of the topmost start line (as in `PhaseCertNoEntryPreB4.pre_b4`). -/
theorem os_extb {k : ℕ} {inst : PlaneInstance k} (hinj : Function.Injective inst.start)
    {Y : ℝ} {a b : Fin k} (hS : S1Config inst Y a b) : Ext inst Y 1 b :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_extb hinj hS

/-- The gap clause of a `pivot` end: at least `14` outward of the other end. -/
theorem os_xb {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {e : ℝ}
    {c o : Fin k} {t : ℕ} (hxb : XB r e c o t) (hc : colAt r t c = cPivot)
    (hpend : ∀ y : P, (r.state t).phase c = .moving y → y = r.posAt t c) :
    14 ≤ e * (r.posAt t c 0 - r.posAt t o 0) := by
  obtain ⟨X, hX, hmv, hst⟩ := hxb (Or.inr (Or.inr hc))
  by_cases hm : ∃ y : P, (r.state t).phase c = .moving y
  · obtain ⟨y, hy⟩ := hm
    have h1 := hpend y hy
    have h2 := hmv y hy
    rw [← h1, h2]
    exact hX
  · push Not at hm
    rw [hst hm]
    exact hX

/-! Plane geometry: `os_dsq`..`os_top` apply `Shared.dup_*` (as `EntrantsS2SeesAbove.sa_*`); `os_strip_miss`, `os_above_avoiding` apply `Shared.oac_*`; `os_tb1_side` applies
`Shared.ld_tb1_side`. -/

theorem os_dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_dsq x y

theorem os_le1 {x y : P} (h : dist x y ≤ 1) : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_le1 h

theorem os_ge2 {x y : P} (h : 2 ≤ dist x y) : 4 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_ge2 h

theorem os_of_le1 {x y : P} (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1) : dist x y ≤ 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_of_le1 h

/-- Two closed unit discs with centres at distance `≥ 2` share at most the midpoint. -/
theorem os_two_balls {z a b : P} (ha : dist z a ≤ 1) (hb : dist z b ≤ 1) (hab : 2 ≤ dist a b) :
    z 0 = (a 0 + b 0) / 2 ∧ z 1 = (a 1 + b 1) / 2 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_two_balls ha hb hab

/-- A unit disc at distance `≥ 2` from robot `d` containing the top point of `d` is centred
two units above `d`. -/
theorem os_top {p cd cl : P} (hp0 : p 0 = cd 0) (hp1 : p 1 = cd 1 + 1) (h : dist p cl ≤ 1)
    (hs : 2 ≤ dist cd cl) : cl 0 = cd 0 ∧ cl 1 = cd 1 + 2 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_top hp0 hp1 h hs


theorem os_strip_miss (u v w z : P) (τ δ s : ℝ)
    (high : u 1 + 5 < v 1) (same : w 1 = v 1) (gap : 14 ≤ |v 0 - w 0|)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδD : δ * (|u 0 - v 0| + 1) < 1)
    (hs : s ∈ Set.Icc 0 (δ / 2)) (hτI : τ ∈ Set.Icc (0 : ℝ) 1)
    (z0 : z 0 = u 0 + τ * (v 0 + s - u 0))
    (z1 : z 1 = u 1 + 1 + τ * ((v 1 - 1 + δ / 2) - (u 1 + 1)))
    (hze : dist z w ≤ 1) : False :=
  MobilityMatters.Survey.MutualVisibility.Shared.oac_strip_miss u v w z τ δ s high same gap hδ0 hδ1 hδD
    hs hτI z0 z1 hze

/-- Copy of `PhaseCertNoEntryPostMark.above_avoiding`. -/
theorem os_above_avoiding {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (d e0 i : Fin k) (high : c d 1 + 5 < c e0 1) (same : c i 1 = c e0 1)
    (gap : 14 ≤ |c e0 0 - c i 0|) :
    ∃ e, e ≠ d ∧ e ≠ i ∧ c d 1 < c e 1 ∧ SeesFatBoundary c d e :=
  MobilityMatters.Survey.MutualVisibility.Shared.oac_above_avoiding c hsep d e0 i high same gap

/-- The nearest start line-mate on a side is seen (shared: `Shared.ld_tb1_side`). -/
theorem os_tb1_side {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (l : Fin k) (Y : ℝ) (hc : ∀ j, r.posAt m j = inst.start j)
    (hlow : ∀ j, inst.start j 1 ≤ Y)
    (hsep : ∀ x y, x ≠ y → 2 ≤ dist (r.posAt m x) (r.posAt m y))
    (hlY : inst.start l 1 = Y) (e : ℝ) (he : e = 1 ∨ e = -1) (w : Fin k)
    (hwY : inst.start w 1 = Y) (hw : 0 < e * (inst.start w 0 - inst.start l 0)) :
    ∃ x ∈ lineS (r.posAt m l) (viewAt r m l), 0 < e * (x.1 0 - r.posAt m l 0) :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_tb1_side inst r m l Y hc hlow hsep hlY e he w hwY hw

/-- Copy of `PhaseCertNoEntryPostB4.post_b4`: after the first ready time an `off` robot never
sees the branch-4 view. -/
theorem os_post_b4 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (m : ℕ) (hInv : Inv r m) (l : Fin k) (hoff : colAt r m l = cOff)
    (hpost : PostQ r a b m) :
    ¬ EntryRule.Branch4 (r.posAt m l) (viewAt r m l) := by
  classical
  obtain ⟨x,y,t,_,ht,_,hw⟩ := hpost
  obtain ⟨_,hp,hr,hd,_⟩ := (hw m ht le_rfl).2
  have hx := hp.2.2.1
  have hy := hp.2.2.2.1
  have gap := hp.2.2.2.2.2.1
  have low : r.posAt m l 1 + 5 < lpY r x t := by
    rcases hd.1 l (.inl hoff) with h | h
    · linarith
    · exact h.1
  have sep := sep_of_inv r m hInv
  intro mark
  have seen (j i : Fin k) (hj : r.posAt m j 1 = lpY r x t)
      (hi : r.posAt m i 1 = lpY r x t) (hij : 14 ≤ |r.posAt m j 0 - r.posAt m i 0|) :
      ∃ e, e ≠ i ∧ (e = x ∨ e = y) ∧ (r.posAt m e, colAt r m e) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
    obtain ⟨e,hel,hei,hu,hs⟩ := os_above_avoiding _ sep l j i (hj.symm ▸ low) (hi.trans hj.symm) hij
    have hv : (r.posAt m e, colAt r m e) ∈ viewAt r m l :=
      (Bridge.fb_mem_gviewF _ l _).2 ⟨e, Or.inr ⟨hel, hs⟩, rfl⟩
    have ha : (r.posAt m e, colAt r m e) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
      simp only [aboveS, oth, Finset.mem_filter]
      refine ⟨⟨hv, ?_⟩, hu⟩
      intro he
      rw [he] at hu
      exact lt_irrefl _ hu
    refine ⟨e, hei, ?_, ha⟩
    have hm : colAt r m e = cPivot := mark.2.1 _ ha
    by_contra! hn
    have hrest := hr.1 e hn.1 hn.2
    rw [hm] at hrest
    exact absurd hrest (by decide)
  have vx : (r.posAt m x, colAt r m x) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
    obtain ⟨e,ne,h,hv⟩ := seen x y hx hy gap
    exact (h.resolve_right ne) ▸ hv
  have vy : (r.posAt m y, colAt r m y) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
    obtain ⟨e,ne,h,hv⟩ := seen y x hy hx (by rw [abs_sub_comm]; exact gap)
    exact (h.resolve_left ne) ▸ hv
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp mark.1
  rw [hz,Finset.mem_singleton] at vx vy
  have he := congrArg (fun w : P × Col => w.1 0) (vx.trans vy.symm)
  change r.posAt m x 0 = r.posAt m y 0 at he
  rw [he,sub_self,abs_zero] at gap
  linarith

/-- A point of the vertical segment from `a` up by `h ≥ 0`: same `x`, not lower, and `a` itself
when at the height of `a`. -/
theorem os_seg_up {a z : P} {h : ℝ} (hh : 0 ≤ h) (hz : z ∈ segment ℝ a !₂[a 0, a 1 + h]) :
    z 0 = a 0 ∧ a 1 ≤ z 1 ∧ (z 1 = a 1 → z = a) := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.OsSegUp.seg_up hh hz

/-- **A robot other than the ends keeps its target at its position** before the first ready time:
idle or moving to its start by `G`; holding a snapshot, its pending *Compute* stays (no two pivots
by `g_no_two`, no entering branch: `vDest` needs an empty view above and on its line, branch 4 is
refuted by `PhaseCertNoEntryPreB4.pre_b4`). -/
theorem os_ne_tgt (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (t : ℕ)
    (hcert : ∀ s ≤ t, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s)
    (hG : ∀ s ≤ t, G inst r Y a b s) (hn : ∀ s ≤ t, ¬ ReadyS1 r s)
    (j : Fin k) (hja : j ≠ a) (hjb : j ≠ b) :
    tgt r t j = r.posAt t j :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_ne_tgt k inst hk hinj hfat r d hadm Y a b hS t hcert hG hn j hja hjb

theorem second_s1 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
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
    (hb1 : ¬ (aboveS p O = ∅ ∧ (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)))
    (hb2 : ¬ ((aboveS p O).Nonempty ∧ (∀ x ∈ aboveS p O, x.2 ∈ moverS1) ∧
      (∃ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid)))
    (hb3 : (aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (pivs O).card = 1 ∧
      (∀ x ∈ O, x.2 ∉ candFam) ∧
      (∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|))
    (htgt : tgt r (t + 1) i = flipX σ (!₂[p 0, aboveY p O])) :
    ∀ j, j ≠ i → SepAt r (t + 1) i j := by
  classical
  have hinv : ∀ s ≤ t, Inv r s := fun s hs => (hcert s hs).1
  have hview : gviewF cf i = viewAt r t i := by
    rw [os_snap r t i hev hidle adv cf hph]
    rfl
  have hO2 : O = (viewAt r t i).image (fun x => (flipX σ x.1, x.2)) := by rw [hO, hview]
  have hb3' := hb3
  rw [hp, hO2] at hb3'
  have hB4 : EntryRule.Branch4 (r.posAt t i) (viewAt r t i) := EntryRule.er_branch4 hσ _ _ hb3'
  rcases (hcert t le_rfl).2.2 with ⟨hGt, hn⟩ | hpost
  swap
  · exact absurd hB4 (os_post_b4 r a b t (hinv t le_rfl) i hcol hpost)
  have hG : ∀ s ≤ t, G inst r Y a b s := by
    intro s hs
    rcases (hcert s hs).2.2 with ⟨h, -⟩ | ⟨x, y, t₀, -, ht₀, -, hW⟩
    · exact h
    · exact absurd (readyS1_of_readyW r x y t₀ (hW t₀ le_rfl ht₀).1) (hn t₀ (ht₀.trans hs))
  by_cases hiab : i = a ∨ i = b
  swap
  · push Not at hiab
    have hnot' := hnot
    have hb1' := hb1
    have hb2' := hb2
    rw [hp, hO2] at hnot' hb1' hb2'
    have hc := os_b4_col _ _ hnot' hb1' hb2' hb3'
    have hgc : (gRule σ (r.posAt t i) cOff (viewAt r t i)).1 = cVmove := by
      rw [gRule_eq]
      exact hc
    have hin : (gRule σ (r.posAt t i) cOff (viewAt r t i)).1 ∈ candFam ∪ pivFam := by
      rw [hgc]
      exact Finset.mem_union_left _ (by simp [candFam])
    exact absurd hB4 (PhaseCertNoEntryPreB4.pre_b4 k inst hk hinj hfat r d hadm Y a b hS t hcert
      i hiab.1 hiab.2 hev hidle hcol σ hσ hin hG hn)
  -- `i` is an end, still `off` at its start on the topmost line
  have hYi : inst.start i 1 = Y := by
    rcases hiab with h | h <;> rw [h]
    · exact hS.2.2.1
    · exact hS.2.2.2.1
  have hiS : r.posAt t i = inst.start i := by
    rcases (hGt i).2 hiab with ⟨-, hpe, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact hpe
    · rw [hcol] at h; exact absurd h (by decide)
    · rw [hcol] at h; rcases h with h | h | h <;> exact absurd h (by decide)
  have hpi : r.posAt t i 1 = Y := by rw [hiS, hYi]
  -- the robot seen above `i` is the other end, showing `pivot`
  obtain ⟨x, hx⟩ : (aboveS p O).Nonempty := Finset.card_pos.1 (by rw [hb3.1]; norm_num)
  have hxc := hb3.2.1 x hx
  rw [hp, hO2, EntryRule.er_above hσ] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨hyo, hy1⟩ := Finset.mem_filter.1 hy
  obtain ⟨c, hci, rfl⟩ := oth_view hyo
  change colAt r t c = cPivot at hxc
  change r.posAt t i 1 < r.posAt t c 1 at hy1
  have hcab : c = a ∨ c = b := by
    by_contra hc
    push Not at hc
    have h1 := g_unmoved hGt c hc.1 hc.2
    have h2 := hS.1 c
    rw [h1] at hy1
    linarith
  have hcpend : ∀ y : P, (r.state t).phase c = .moving y → y = r.posAt t c :=
    fun y hy => piv_pending inst r d hadm t c y hxc hy
  have xi := xi_all inst r d hadm Y hS.1 a b hS.2.1 (os_exta hinj hS) (os_extb hinj hS) t
    (fun s hs => ⟨hinv s hs, hG s hs⟩) (fun s hs => hn s hs.le) t le_rfl t le_rfl
  have hgap : 14 ≤ |r.posAt t c 0 - r.posAt t i 0| := by
    rcases hcab with hca | hcb
    · have hib : i = b := hiab.resolve_left (fun h => hci (hca.trans h.symm))
      have h := os_xb (c := a) (o := b) xi.1.2 (by rw [← hca]; exact hxc)
        (by rw [← hca]; exact hcpend)
      rw [← hca, ← hib] at h
      linarith [neg_le_abs (r.posAt t c 0 - r.posAt t i 0)]
    · have hia : i = a := hiab.resolve_right (fun h => hci (hcb.trans h.symm))
      have h := os_xb (c := b) (o := a) xi.2.2 (by rw [← hcb]; exact hxc)
        (by rw [← hcb]; exact hcpend)
      rw [← hcb, ← hia] at h
      linarith [le_abs_self (r.posAt t c 0 - r.posAt t i 0)]
  -- every other reservation is not above `i` or more than `2` off its vertical
  have hcl : ∀ j, j ≠ i → ∀ q ∈ res r t j,
      q 1 ≤ r.posAt t i 1 ∨ 2 < |q 0 - r.posAt t i 0| := by
    intro j hji q hq
    by_cases hjc : j = c
    · rw [hjc] at hq
      unfold res at hq
      rw [pivot_target inst r d hadm t c hxc, segment_same, Set.mem_singleton_iff] at hq
      right
      rw [hq]
      linarith
    · have hja : j ≠ a := by
        intro h
        have hi : i = b := hiab.resolve_left (fun h' => hji (h.trans h'.symm))
        have hc' : c = b := hcab.resolve_left (fun h' => hjc (h.trans h'.symm))
        exact hci (hc'.trans hi.symm)
      have hjb : j ≠ b := by
        intro h
        have hi : i = a := hiab.resolve_right (fun h' => hji (h.trans h'.symm))
        have hc' : c = a := hcab.resolve_right (fun h' => hjc (h.trans h'.symm))
        exact hci (hc'.trans hi.symm)
      have hNE := (hGt j).1 hja hjb
      have htj := os_ne_tgt k inst hk hinj hfat r d hadm Y a b hS t hcert hG hn j hja hjb
      unfold res at hq
      rw [htj, segment_same, Set.mem_singleton_iff] at hq
      left
      rw [hq, hNE.2.1, hpi]
      exact hS.1 j
  -- the geometry of the vertical move (as `SafetyOffSecond.look_off_second`)
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hne : (aboveS p O).Nonempty := Finset.card_pos.1 (by rw [hb3.1]; norm_num)
  have hY : p 1 < aboveY p O := by
    obtain ⟨x, hx⟩ := hne
    have hx1 : p 1 < x.1 1 := (Finset.mem_filter.1 hx).2
    unfold aboveY
    rw [dite_eq_left_of_eq_true (eq_true ⟨x, hx⟩)]
    exact lt_of_lt_of_le hx1 (Finset.le_sup' (fun x : P × Col => x.1 1) hx)
  have hp1 : p 1 = r.posAt t i 1 := by rw [hp]; simp [flipX]
  have hT : tgt r (t + 1) i =
      !₂[r.posAt t i 0, r.posAt t i 1 + (aboveY p O - r.posAt t i 1)] := by
    rw [htgt]
    ext m
    fin_cases m
    · simp [flipX, hp]
      linear_combination (r.posAt t i 0) * hσ2
    · simp [flipX]
  have hh : 0 ≤ aboveY p O - r.posAt t i 1 := by linarith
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
  rw [hpos1, hT] at hz
  obtain ⟨hz0, hz1, hzeq⟩ := os_seg_up hh hz
  rcases hcl j hji q hq' with hqy | hfar
  · have key : dist (r.posAt t i) q ^ 2 ≤ dist z q ^ 2 := by
      rw [os_dsq, os_dsq, hz0]
      nlinarith
    have hdle : dist (r.posAt t i) q ≤ dist z q := by
      nlinarith [dist_nonneg (x := r.posAt t i) (y := q), dist_nonneg (x := z) (y := q)]
    obtain ⟨h2, hor⟩ := hd
    refine ⟨le_trans h2 hdle, ?_⟩
    rcases hor with ⟨-, hqj⟩ | hlt
    · by_cases hzy : z 1 = r.posAt t i 1
      · left
        refine ⟨by rw [hpos1]; exact hzeq hzy, ?_⟩
        rw [hback (by rw [← hqj]; exact hq)]
        exact hqj
      · right
        have hzlt : r.posAt t i 1 < z 1 := lt_of_le_of_ne hz1 (Ne.symm hzy)
        have hstrict : dist (r.posAt t i) q ^ 2 < dist z q ^ 2 := by
          rw [os_dsq, os_dsq, hz0]
          nlinarith [mul_pos (sub_pos.2 hzlt) (by linarith : 0 < z 1 + r.posAt t i 1 - 2 * q 1)]
        nlinarith [dist_nonneg (x := r.posAt t i) (y := q), dist_nonneg (x := z) (y := q)]
    · right
      linarith
  · have hab : 2 < |r.posAt t i 0 - q 0| := by rw [abs_sub_comm]; exact hfar
    have h4 : (4 : ℝ) < (r.posAt t i 0 - q 0) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (r.posAt t i 0 - q 0)]
    have hsq : 4 < dist z q ^ 2 := by
      rw [os_dsq, hz0]
      nlinarith [sq_nonneg (z 1 - q 1)]
    have h2 : 2 < dist z q := by nlinarith only [hsq, dist_nonneg (x := z) (y := q)]
    exact ⟨le_of_lt h2, Or.inr h2⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1OffSecond
