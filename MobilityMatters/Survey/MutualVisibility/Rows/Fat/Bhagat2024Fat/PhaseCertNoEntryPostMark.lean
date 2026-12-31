module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2SeesAbove
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS1Rule
public import MobilityMatters.Survey.MutualVisibility.Shared.OsAboveAvoidingCommon

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertNoEntryPostMark (piece of #3796, `no_entry_s1`)

[Bhagat2024Fat] Lemma 3.1 (two entrants), case S1, pp. 87–88: after the first ready time (PostQ), an `off` robot other than the pivots whose rule outputs a colour of candFam ∪ pivFam never sees a corner-mark view (MarkEntry).
Consumer: `PhaseCertNoEntry.no_entry_s1` (hub task #3796), which supplies every hypothesis:
the certificate `hP` on the prefix up to the *Look* time `m`, the idle *Look* of `l ∉ {a, b}`
showing `off`, and the entering rule output `hin` (`EntryRuleS1.entry_rule_s1` reduces it to
MarkEntry or EntryRule.Branch4 of the global view).

`hin` excludes the interRule case (TwoPiv seen with l below pY), so l does not see both pivots. ArrInvW at m: pivots on L_p, other robots in restFam, off/mid below L_p. Branch 1 dies (l sees a robot above it); branch 2 needs every seen robot above to be in moverS1, i.e. a `pivot`-coloured pivot (cand/vmove/hmove/amove are not in restFam), so l sees exactly one pivot above and nothing else: exclude it from the geometry of ArrInv (or find a counterexample: post it).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1, §3.2–3.4 (case S1) | `post_mark` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryPostMark

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

private theorem strip_miss (u v w z : P) (τ δ s : ℝ)
    (high : u 1 + 5 < v 1) (same : w 1 = v 1) (gap : 14 ≤ |v 0 - w 0|)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδD : δ * (|u 0 - v 0| + 1) < 1)
    (hs : s ∈ Set.Icc 0 (δ / 2)) (hτI : τ ∈ Set.Icc (0 : ℝ) 1)
    (z0 : z 0 = u 0 + τ * (v 0 + s - u 0))
    (z1 : z 1 = u 1 + 1 + τ * ((v 1 - 1 + δ / 2) - (u 1 + 1)))
    (hze : dist z w ≤ 1) : False :=
  MobilityMatters.Survey.MutualVisibility.Shared.oac_strip_miss u v w z τ δ s high same gap hδ0 hδ1 hδD
    hs hτI z0 z1 hze

/-- Aim at a narrow strip on the lower arc of the target (shared: `Shared.oac_above_avoiding`). -/
theorem above_avoiding {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (d e0 i : Fin k) (high : c d 1 + 5 < c e0 1) (same : c i 1 = c e0 1)
    (gap : 14 ≤ |c e0 0 - c i 0|) :
    ∃ e, e ≠ d ∧ e ≠ i ∧ c d 1 < c e 1 ∧ SeesFatBoundary c d e :=
  MobilityMatters.Survey.MutualVisibility.Shared.oac_above_avoiding c hsep d e0 i high same gap

/-- After the first ready time (PostQ), an `off` robot other than the pivots whose rule outputs a colour of candFam ∪ pivFam never sees a corner-mark view (MarkEntry). -/
theorem post_mark
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (m : ℕ)
    (hP : ∀ s ≤ m, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s)
    (l : Fin k) (hla : l ≠ a) (hlb : l ≠ b) (hev : r.ev m = .look l)
    (hidle : (r.state m).phase l = .idle) (hoff : colAt r m l = cOff)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hin : (gRule σ (r.posAt m l) cOff (viewAt r m l)).1 ∈ candFam ∪ pivFam)
    (hpost : PostQ r a b m)
    :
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
  have sep := sep_of_inv r m (hP m le_rfl).1
  intro mark
  have seen (j i : Fin k) (hj : r.posAt m j 1 = lpY r x t)
      (hi : r.posAt m i 1 = lpY r x t) (hij : 14 ≤ |r.posAt m j 0 - r.posAt m i 0|) :
      ∃ e, e ≠ i ∧ (e = x ∨ e = y) ∧ (r.posAt m e, colAt r m e) ∈ viewAt r m l := by
    obtain ⟨e,hel,hei,hu,hs⟩ := above_avoiding _ sep l j i (hj.symm ▸ low) (hi.trans hj.symm) hij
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


end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryPostMark
