module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificate

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the phase certificate for the S2 consumers (#6200)

Migration of the case-S2 pieces of hub task #924 to the proved phase certificate (#3721): same model,
same program `bhagatProg`, same admitted runs.  [Bhagat2024Fat] §3.2-3.5 case S2, Lemma 3.1
(pp. 87-92).  `i` is the robot alone on the topmost start line.  The proofs of this file use only
`PhaseCertificate` and its pieces.  Both replacement statements are global in time, with exactly the
hypotheses of the replaced ones, so no caller owes a new premise.

| source / replaced declaration | Lean name | status |
|---|---|---|
| `OffAbove.off_sees_above` (#3993), exact statement | `off_sees_above_cert` | PROVED |
| `Branch4Once.branch4_once` (#3444), [Bhagat2024Fat] Lemma 3.1 case S2, exact statement | `branch4_once_cert` | PROVED |
| case-S2 certificate whose second pivot is the robot of the first entering *Look* | `cert_s2_first` | PROVED |
| a branch-4 view without marked robots enters the leader colours (rule level) | `branch4_enters` | PROVED |

Proof of `off_sees_above_cert`.  Before the first ready time an `off` robot other than `i` is at its
start (`S2Pre`, or clause `SQ` for the second pivot) and `i` is not below its own start.  From the first
ready time on, `off` robots are more than 5 below the pivotal line and a pivot is on it.  In both cases
some robot is strictly higher, and `SeesAbove.sees_above` gives a seen one.

Proof of `branch4_once_cert`.  `cert_s2` does not say how its second pivot `b` was chosen, and a robot
may crash between a branch-4 *Look* and its *Compute*, so its colours alone do not identify it.
`cert_s2_first` compares `b` with the robot `b₀` of the first entering *Look* (`PhaseCertS2.first_b`).  If
they differ, `b` never enters the leader colours, so the run is never ready and `S2Pre` holds for
`b₀` as well.  Then a branch-4 *Look* before the first ready time is one of `b₀` (`noent_pre`), and after
it there is none (`post_b4_s2`).

Consumers (not edited here): in `PivotsS2Horiz`, `PivotsS2Select` and `PivotsS2Second` import this
file in place of `EntrantsS2OffAboveGlobal` and `EntrantsS2Branch4`, and replace the names
`OffAbove.off_sees_above` and `Branch4Once.branch4_once`; the arguments stay the same.
`PivotsS2Select` and `PivotsS2Second` also need their local induction `key`, which calls
`PivotsS2Vert.sv_stepL` without its `PosI` premise, replaced by `PivotsS2Vert.sv_history`.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertUseS2

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- **An `off` robot other than `i` always sees a robot above it** (case S2, every time): the
statement of `OffAbove.off_sees_above` (#3993). -/
theorem off_sees_above_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) :
    ∀ s l, l ≠ i → colAt r s l = cOff →
      (aboveS (r.posAt s l) (gviewF (fun j => (r.posAt s j, colAt r s j)) l)).Nonempty := by
  intro s l hli hoff
  obtain ⟨b, hbi, hc⟩ := cert_s2 k inst hk hinj hfat r d hadm i hi
  have hup : ∃ e, r.posAt s l 1 < r.posAt s e 1 := by
    rcases (hc s).2.2 with ⟨-, hnr⟩ | ⟨x, y, t₀, -, ht₀, -, hw⟩
    · have hS2 := PhaseCertS2LookPre.lp_s2 r i b s (fun u _ => hc u) hnr
      have hQ := PhaseCertS2Step.s2_q_all inst r d hadm i b hi hbi s hS2
        (fun u _ => sep_of_inv r u (hc u).1) hnr s le_rfl
      have hpos : r.posAt s l = inst.start l := by
        by_cases hlb : l = b
        · exact ((hQ l).2.2.2.1 (Or.inr hlb) (Or.inl hoff)).1
        · exact (hS2 s le_rfl l hli hlb).2.1
      have h6 := ((hQ i).2.2.2.2.2 rfl).1
      exact ⟨i, by rw [hpos]; linarith [hi l hli]⟩
    · obtain ⟨-, hp, -, hd, -⟩ := (hw s ht₀ le_rfl).2
      refine ⟨x, ?_⟩
      rw [hp.2.2.1]
      rcases hd.1 l (Or.inl hoff) with h | h
      · linarith
      · linarith [h.1]
  obtain ⟨e, hel, hlt, hse⟩ := SeesAbove.sees_above (r.posAt s) (sep_of_inv r s (hc s).1) l hup
  exact ⟨(r.posAt s e, colAt r s e), PhaseCertS1Step.p1_mem_above
    ((Bridge.fb_mem_gviewF _ l _).2 ⟨e, Or.inr ⟨hel, hse⟩, rfl⟩) hlt⟩

/-- **The certificate, case S2, with the robot of the first entering *Look* as second pivot**: `b`
also satisfies the choice clause of `PhaseCertS2.first_b`. -/
theorem cert_s2_first (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) :
    ∃ b, b ≠ i ∧
      (∀ m l, l ≠ i → r.ev m = .look l → (r.state m).phase l = .idle →
        colAt r m l ∉ candFam ∪ pivFam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∈ candFam ∪ pivFam →
        ∃ m' ≤ m, r.ev m' = .look b ∧ (r.state m').phase b = .idle ∧
          colAt r m' b ∉ candFam ∪ pivFam ∧ ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧
          (gRule σ' (r.posAt m' b) (colAt r m' b) (viewAt r m' b)).1 ∈ candFam ∪ pivFam) ∧
      ∀ t, Inv r t ∧ PhaseQ (S2Pre inst r i b) r i b t := by
  obtain ⟨b₀, hb₀, hf⟩ := PhaseCertS2.first_b k inst hk r i
  obtain ⟨b, hbi, hc⟩ := cert_s2 k inst hk hinj hfat r d hadm i htop
  by_cases e : b₀ = b
  · rw [← e] at hc
    exact ⟨b₀, hb₀, hf, hc⟩
  -- while `b` has not entered, no time is ready
  have hnr : ∀ t, (∀ s ≤ t, colAt r s b ∉ candFam ∪ pivFam) → ∀ s ≤ t, ¬ ReadyS1 r s := by
    rintro t hn s hs ⟨x, y, hxy, hx, hy, -⟩
    have key : ∀ z, colAt r s z = cPivot → z = i := by
      intro z hz
      by_contra hzi
      have hin : colAt r s z ∈ candFam ∪ pivFam := by rw [hz]; decide
      by_cases hzb : z = b
      · exact hn s hs (hzb ▸ hin)
      · exact (hc s).2.1 s le_rfl z (by simp [hzi, hzb]) hin
    exact hxy ((key x hx).trans (key y hy).symm)
  -- and the pre-ready clause holds for `b₀`
  have hpre : ∀ t, (∀ s ≤ t, colAt r s b ∉ candFam ∪ pivFam) → ∀ s ≤ t, S2Pre inst r i b₀ s := by
    intro t hn s hs l hli _
    have hS2 := PhaseCertS2LookPre.lp_s2 r i b t (fun u _ => hc u) (hnr t hn)
    by_cases hlb : l = b
    · subst hlb
      have hQ := PhaseCertS2Step.s2_q_all inst r d hadm i l htop hbi t hS2
        (fun u _ => sep_of_inv r u (hc u).1) (hnr t hn) s hs l
      have h5 := hQ.2.2.2.2.1 hbi
      have hoff : colAt r s l = cOff := by
        rcases PhaseCertS2Step.s2_cases hQ.1 with h | h | h | h | h | h | h
        · exact h
        · exact absurd h h5.2
        · exact absurd h h5.1
        all_goals exact absurd (by rw [h]; decide) (hn s hs)
      exact ⟨Or.inl hoff, hQ.2.2.2.1 (Or.inr rfl) (Or.inl hoff)⟩
    · exact hS2 s hs l hli hlb
  have hcert : ∀ t, (∀ s ≤ t, colAt r s b ∉ candFam ∪ pivFam) →
      Inv r t ∧ PhaseQ (S2Pre inst r i b₀) r i b₀ t := fun t hn =>
    ⟨(hc t).1, PhaseCertS2.ent_of_pre (hpre t hn), Or.inl ⟨hpre t hn t le_rfl, hnr t hn⟩⟩
  have never : ∀ t, colAt r t b ∉ candFam ∪ pivFam := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases t with _ | t
      · rw [col_zero inst r d hadm b]; decide
      by_cases hne : colAt r (t + 1) b = colAt r t b
      · rw [hne]; exact ih t (Nat.lt_succ_self t)
      obtain ⟨m, hm, hev, hid, hcm, σ, hσ, hcol⟩ := EntryLook.entry_look inst r d hadm t b hne
      have hn : ∀ s ≤ m, colAt r s b ∉ candFam ∪ pivFam := fun s hs => ih s (by omega)
      rw [hcol]
      exact PhaseCertS2NoEntPre.noent_pre k inst hk hinj hfat r d hadm i htop b₀ hb₀ hf m
        (fun s hs => hcert s (fun u hu => hn u (hu.trans hs))) b hbi (Ne.symm e) hev hid
        (hn m le_rfl) σ hσ ⟨hpre m hn m le_rfl, hnr m hn⟩
  exact ⟨b₀, hb₀, hf, fun t => hcert t (fun s _ => never s)⟩

/-- **Branch 4 of the selection enters the leader colours** (rule level), if no seen robot shows
`cand` or `mid`. -/
theorem branch4_enters (p : P) (O : Finset (P × Col)) (h : EntryRule.Branch4 p O)
    (hcm : ∀ x ∈ O, x.2 ≠ cCand ∧ x.2 ≠ cMid) :
    (gRule 1 p cOff O).1 ∈ candFam ∪ pivFam := by
  have hO : O.image (fun x => (flipX 1 x.1, x.2)) = O := by
    simp only [flip_one, Prod.mk.eta, Finset.image_id']
  have hT : ¬ TwoPiv O := by
    rintro ⟨hc, -⟩
    have := h.2.2.1
    omega
  have hne : aboveS p O ≠ ∅ := fun e => by
    have := h.1
    rw [e] at this
    exact absurd this (by decide)
  have h' := h
  unfold EntryRule.Branch4 at h'
  unfold gRule
  dsimp only
  rw [hO, flip_one, b_off_eq p cOff O (Or.inl rfl) hT]
  unfold selectRule
  rw [ite_eq_right (not_not.2 rfl), ite_eq_right (fun h1 => hne h1.1), ite_eq_right ?_,
    ite_eq_left h']
  · dsimp only; decide
  · rintro ⟨-, -, x, hx, hxc⟩
    have hxO : x ∈ O := by
      simp only [lineS, oth, Finset.mem_filter] at hx
      exact hx.1.1
    exact hxc.elim (hcm x hxO).1 (hcm x hxO).2

/-- **Only one robot ever selects itself as the second pivot** (case S2, whole run): the statement of
`Branch4Once.branch4_once` (#3444). -/
theorem branch4_once_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) :
    ∃ b, b ≠ i ∧ ∀ s l, l ≠ i → r.ev s = .look l → (r.state s).phase l = .idle →
      colAt r s l = cOff →
      EntryRule.Branch4 (r.posAt s l) (gviewF (fun j => (r.posAt s j, colAt r s j)) l) → l = b := by
  obtain ⟨b, hbi, hf, hc⟩ := cert_s2_first k inst hk hinj hfat r d hadm i hi
  refine ⟨b, hbi, fun s l hli hev hidle hoff hB => ?_⟩
  by_contra hlb
  rcases (hc s).2.2 with ⟨hpre, hnr⟩ | hpost
  · have hS2 := PhaseCertS2LookPre.lp_s2 r i b s (fun u _ => hc u) hnr
    have hQ := PhaseCertS2Step.s2_q_all inst r d hadm i b hi hbi s hS2
      (fun u _ => sep_of_inv r u (hc u).1) hnr
    have hNI := PhaseCertS2NoEntPre.nep_ni inst r d hadm i b hi s hS2 hQ s le_rfl
    refine PhaseCertS2NoEntPre.noent_pre k inst hk hinj hfat r d hadm i hi b hbi hf s
      (fun u _ => hc u) l hli hlb hev hidle (by rw [hoff]; decide) 1 (Or.inl rfl) ⟨hpre, hnr⟩ ?_
    rw [hoff]
    refine branch4_enters _ _ hB fun x hx => ?_
    obtain ⟨e, -, rfl⟩ := (Bridge.fb_mem_gviewF _ l x).1 hx
    by_cases hei : e = i
    · rw [hei]; exact hNI
    · exact (hQ s le_rfl e).2.2.2.2.1 hei
  · exact PhaseCertS2NoEntPost.post_b4_s2 r i b s (sep_of_inv r s (hc s).1) l hoff hpost hB

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertUseS2
