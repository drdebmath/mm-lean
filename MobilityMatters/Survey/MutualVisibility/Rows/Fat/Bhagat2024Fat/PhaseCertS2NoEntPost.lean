module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryPostMark

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS2NoEntPost (piece of #3799)

**Non-entry after the first ready time.** The same at a time of the arranged clause `PostQ`.

Proof: `EntryRuleS1.entry_rule_s1` reduces an entering output to an `off` robot with a corner-mark
view (`MarkEntry`) or the branch-4 view; both are excluded by `PostQ` alone (ArrInvW: pivots on
`L_p` at least 14 apart, the others in `restFam`, an `off` robot more than 5 below `L_p`), by the
argument of #3805/#3806 (`above_avoiding`). `hfirst`, `htop` and `S2Pre` are not needed.

Common hypotheses: an admitted run from a legal start of case S2 (`i` the unique robot of the
topmost start line), and the second pivot `b ≠ i` chosen by the run as the robot with the **first
entering idle Look** among the robots other than `i` (`hfirst`: every idle *Look* of a robot
`l ≠ i` not showing a colour of `candFam ∪ pivFam` whose rule output (for `σ = ±1`) enters
`candFam ∪ pivFam` comes no earlier than such a *Look* of `b`; if no robot other than `i` ever has
an entering *Look*, `b` is any robot `≠ i`).  The choice is rule-level, not colour-level, so that a
robot that crashes between its entering *Look* and its *Compute* is still the second pivot.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.3–3.8 (after the first ready time; S2 analogue of #3805, #3806) | `noent_post` | PROVED |
| (helper, S2 copy of #3805) | `post_mark_s2` | PROVED |
| (helper, S2 copy of #3806) | `post_b4_s2` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2NoEntPost

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- S2 analogue of `PhaseCertNoEntryPostMark.post_mark`: the same argument, using only `PostQ`
and the separation at `m`. -/
theorem post_mark_s2 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (m : ℕ) (sep : ∀ a b, a ≠ b → 2 ≤ dist (r.posAt m a) (r.posAt m b))
    (l : Fin k) (hoff : colAt r m l = cOff) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hin : (gRule σ (r.posAt m l) cOff (viewAt r m l)).1 ∈ candFam ∪ pivFam)
    (hpost : PostQ r a b m) :
    ¬ EntryRuleS1.MarkEntry (r.posAt m l) (viewAt r m l) := by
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
  intro mark
  have seen (j i : Fin k) (hj : r.posAt m j 1 = lpY r x t)
      (hi : r.posAt m i 1 = lpY r x t) (hij : 14 ≤ |r.posAt m j 0 - r.posAt m i 0|) :
      ∃ e, e ≠ i ∧ (e = x ∨ e = y) ∧ (r.posAt m e, colAt r m e) ∈ viewAt r m l := by
    obtain ⟨e,hel,hei,hu,hs⟩ := PhaseCertNoEntryPostMark.above_avoiding _ sep l j i
      (hj.symm ▸ low) (hi.trans hj.symm) hij
    have hv : (r.posAt m e, colAt r m e) ∈ viewAt r m l :=
      (Bridge.fb_mem_gviewF _ l _).2 ⟨e, Or.inr ⟨hel, hs⟩, rfl⟩
    have ha : (r.posAt m e, colAt r m e) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
      simp only [aboveS, oth, Finset.mem_filter]
      refine ⟨⟨hv, ?_⟩, hu⟩
      intro he
      rw [he] at hu
      exact lt_irrefl _ hu
    refine ⟨e, hei, ?_, hv⟩
    rcases mark with h | h
    · rw [h.1] at ha
      exact absurd ha (Finset.notMem_empty _)
    · have hm : colAt r m e ∈ moverS1 := h.2.1 _ ha
      by_contra! hn
      exact (show ∀ c ∈ restFam, c ∉ moverS1 by decide) _ (hr.1 e hn.1 hn.2) hm
  have vx : (r.posAt m x, colAt r m x) ∈ viewAt r m l := by
    obtain ⟨e,ne,h,hv⟩ := seen x y hx hy gap
    exact (h.resolve_right ne) ▸ hv
  have vy : (r.posAt m y, colAt r m y) ∈ viewAt r m l := by
    obtain ⟨e,ne,h,hv⟩ := seen y x hy hx (by rw [abs_sub_comm]; exact gap)
    exact (h.resolve_left ne) ▸ hv
  let F := fun z : P × Col => (flipX σ z.1, z.2)
  let O := (viewAt r m l).image F
  let v := fun j => F (r.posAt m j, colAt r m j)
  have heq : pivs O = {v x, v y} := by
    ext z
    simp only [pivs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz,hc⟩
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨j,_,rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).mp hw
      by_cases h : j = x
      · subst j; exact .inl rfl
      by_cases h' : j = y
      · subst j; exact .inr rfl
      exact absurd hc ((show ∀ c ∈ restFam, c ∉ pivFam by decide) _ (hr.1 j h h'))
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_image_of_mem F vx,hp.1⟩
      · exact ⟨Finset.mem_image_of_mem F vy,hp.2.1⟩
  have ne : v x ≠ v y := by
    intro h
    have he := congrArg (fun z : P × Col => z.1 0) h
    simp only [v,F,flipX] at he
    have eq : r.posAt m x 0 = r.posAt m y 0 := by
      rcases hσ with hσ | hσ <;> simpa [hσ] using he
    rw [eq,sub_self,abs_zero] at gap
    linarith
  have hn : (pivs O).Nonempty := by rw [heq]; simp
  have hmax : pY O = lpY r x t := by
    unfold pY; rw [dite_eq_left hn]; simp [heq,v,F,flipX,hx,hy]
  have hmin : pyMin O = lpY r x t := by
    unfold pyMin; rw [dite_eq_left hn]; simp [heq,v,F,flipX,hx,hy]
  have guard : TwoPiv O ∧ flipX σ (r.posAt m l) 1 < pY O := by
    refine ⟨⟨by rw [heq, Finset.card_pair ne],hmin.trans hmax.symm⟩, ?_⟩
    rw [hmax]; simp [flipX]; linarith
  change (bRule (flipX σ (r.posAt m l)) cOff O).1 ∈ candFam ∪ pivFam at hin
  unfold bRule at hin
  rw [ite_eq_left (Or.inl rfl : cOff = cOff ∨ cOff = cMid)] at hin
  unfold offRule at hin
  rw [ite_eq_left guard] at hin
  unfold interRule at hin
  split_ifs at hin <;> first | exact absurd hin EntryRule.er_nOff
                             | exact absurd hin EntryRule.er_nMv1
                             | exact absurd hin EntryRule.er_nAlign1
                             | exact absurd hin (show cAlign1o ∉ candFam ∪ pivFam by decide)

/-- S2 analogue of `PhaseCertNoEntryPostB4.post_b4`: the same argument, using only `PostQ`
and the separation at `m`. -/
theorem post_b4_s2 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (m : ℕ) (sep : ∀ a b, a ≠ b → 2 ≤ dist (r.posAt m a) (r.posAt m b))
    (l : Fin k) (hoff : colAt r m l = cOff) (hpost : PostQ r a b m) :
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
  intro mark
  have seen (j i : Fin k) (hj : r.posAt m j 1 = lpY r x t)
      (hi : r.posAt m i 1 = lpY r x t) (hij : 14 ≤ |r.posAt m j 0 - r.posAt m i 0|) :
      ∃ e, e ≠ i ∧ (e = x ∨ e = y) ∧
        (r.posAt m e, colAt r m e) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
    obtain ⟨e,hel,hei,hu,hs⟩ := PhaseCertNoEntryPostMark.above_avoiding _ sep l j i
      (hj.symm ▸ low) (hi.trans hj.symm) hij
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

/-- post-ready non-entry. -/
theorem noent_post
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
    (hpost : PostQ r i b m) :
    (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∉ candFam ∪ pivFam := by
  intro hin
  obtain ⟨hoff, hcase⟩ := EntryRuleS1.entry_rule_s1 σ hσ _ _ _ hcol hin
  rw [hoff] at hin
  have sep := sep_of_inv r m (hP m le_rfl).1
  rcases hcase with h | h
  · exact post_mark_s2 r i b m sep l hoff σ hσ hin hpost h
  · exact post_b4_s2 r i b m sep l hoff hpost h

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2NoEntPost
