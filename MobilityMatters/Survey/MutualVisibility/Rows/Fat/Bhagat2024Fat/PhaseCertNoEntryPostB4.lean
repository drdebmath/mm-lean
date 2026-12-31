module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryPostMark
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS1Rule

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertNoEntryPostB4 (piece of #3796, `no_entry_s1`)

[Bhagat2024Fat] Lemma 3.1 (two entrants), case S1, pp. 87–88: after the first ready time (PostQ), no `off` robot other than the pivots sees the branch-4 view.
Consumer: `PhaseCertNoEntry.no_entry_s1` (hub task #3796), which supplies every hypothesis:
the certificate `hP` on the prefix up to the *Look* time `m`, the idle *Look* of `l ∉ {a, b}`
showing `off`, and the entering rule output `hin` (`EntryRuleS1.entry_rule_s1` reduces it to
MarkEntry or EntryRule.Branch4 of the global view).

Branch 4 needs aboveS = {one pivot}, pivs card 1 and no candFam seen: l sees only one of the two pivots on L_p and nothing else above. Exclude it from ArrInvW at m (pivots far apart, ≥ 14, robots below L_p, semicircle robots above L_p) and plane geometry (sees_line, al_sight style), or post a counterexample.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1, §3.2–3.4 (case S1) | `post_b4` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryPostB4

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- After the first ready time (PostQ), no `off` robot other than the pivots sees the branch-4 view. -/
theorem post_b4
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
  have sep := sep_of_inv r m (hP m le_rfl).1
  intro mark
  have seen (j i : Fin k) (hj : r.posAt m j 1 = lpY r x t)
      (hi : r.posAt m i 1 = lpY r x t) (hij : 14 ≤ |r.posAt m j 0 - r.posAt m i 0|) :
      ∃ e, e ≠ i ∧ (e = x ∨ e = y) ∧ (r.posAt m e, colAt r m e) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
    obtain ⟨e,hel,hei,hu,hs⟩ := PhaseCertNoEntryPostMark.above_avoiding _ sep l j i (hj.symm ▸ low) (hi.trans hj.symm) hij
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

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryPostB4
