module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrStep
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Step
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Cut
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2NoEntPre
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2NoEntPost
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2LookPre
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2LookPost

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS2 (piece of #3721)

[Bhagat2024Fat] §3.2 case S2 (a unique robot `i` on the topmost start line), Lemma 3.1, §3.3–3.8.
**To prove** `cert_s2_run`: on every admitted run from a legal start of case S2 there is a robot
`b ≠ i` (the second pivot; which robot it is depends on the run, so it is existential: take the
first robot other than `i` to show a colour of `candFam ∪ pivFam`, or any `b ≠ i` if none does) such
that at every time `Inv r t ∧ PhaseQ (S2Pre inst r i b) r i b t`.  `S2Pre` (core): every robot
other than `i`, `b` shows `off`/`mid`, is at its start point and any pending move targets it.
Route: `cert_phase` with `Pre := S2Pre inst r i b`; owe `hpreStep` (the S2 pieces #3431–#3434,
#3637–#3642 in prefix form), `hready` (the S2 cut: `readyW_cut` with the S2 gap), `NoEntryObl`
(#3407, #3443, #3444 in prefix form) and the S2 *Look* pieces; `ArrStepObl` is piece P3
(`PhaseCertArrStep.arr_step`), which you may import.  Split wide if needed.  If `S2Pre` is false
on an admitted run, post the minimal trace and give up as blocked.

**Choice of `b`** (`first_b`): the robot other than `i` with the first *entering* idle *Look*
(rule level: its rule output enters `candFam ∪ pivFam`), found by `Nat.find`; any `b ≠ i` if there
is none.  This refines the colour-level choice of the brief: a robot that *Look*s with the
branch-4 view and crashes before its *Compute* never shows a leader colour, and the colour-level
choice would then break the rule-level `NoEntryRule r {i, b}`.  Every colour entry is preceded by
an entering *Look* (`EntryLook.entry_look`), so the rule-level first is never later.

Assembly: `pre_zero` (from `g_zero`), `hpreStep` = `PhaseCertS2Step.s2_step` with the non-entry
rule from `NoEntryObl` (the prefix `PhaseQ` is rebuilt from `S2Pre`, `ent_of_pre`); `hready` =
`readyW_cut` for `i`, `b` (the `ReadyS1` pivots are `i`, `b` by `S2Pre`) with
`PhaseCertS2Cut.s2_gap`, `s2_plain`, `s2_single`; `NoEntryObl` = `PhaseCertS2NoEntPre.noent_pre`
and `PhaseCertS2NoEntPost.noent_post`; the *Look* premise = `PhaseCertS2LookPre`,
`PhaseCertS2LookPost`; `ArrStepObl` = `PhaseCertArrStep.arr_step`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 (case S2), Lemma 3.1, §3.3–3.8 | `cert_s2_run` | PROVED (from the pieces #3816–#3821 and P3 `arr_step`, #3797) |
| choice of the second pivot | `first_b` | PROVED |
| `S2Pre` at time `0` | `pre_zero` | PROVED |
| entrants from `S2Pre` | `ent_of_pre` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- **The run-chosen second pivot**: the robot other than `i` with the first entering idle
*Look* (rule level), or any robot `≠ i` if there is none. -/
theorem first_b (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (r : Stmts.Run bhagatProg k inst) (i : Fin k) :
    ∃ b, b ≠ i ∧ ∀ m l, l ≠ i → r.ev m = .look l → (r.state m).phase l = .idle →
      colAt r m l ∉ candFam ∪ pivFam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∈ candFam ∪ pivFam →
      ∃ m' ≤ m, r.ev m' = .look b ∧ (r.state m').phase b = .idle ∧
        colAt r m' b ∉ candFam ∪ pivFam ∧ ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧
        (gRule σ' (r.posAt m' b) (colAt r m' b) (viewAt r m' b)).1 ∈ candFam ∪ pivFam := by
  classical
  by_cases h : ∃ m l, l ≠ i ∧ r.ev m = .look l ∧ (r.state m).phase l = .idle ∧
      colAt r m l ∉ candFam ∪ pivFam ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∈ candFam ∪ pivFam
  · obtain ⟨l₀, hl₀, hrest⟩ := Nat.find_spec h
    refine ⟨l₀, hl₀, fun m l hli hev hid hc σ hσ hin => ⟨Nat.find h, ?_, hrest⟩⟩
    exact Nat.find_min' h ⟨l, hli, hev, hid, hc, σ, hσ, hin⟩
  · have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨b, hb⟩ := exists_ne i
    exact ⟨b, hb, fun m l hli hev hid hc σ hσ hin =>
      (h ⟨m, l, hli, hev, hid, hc, σ, hσ, hin⟩).elim⟩

/-- `S2Pre` on the prefix gives the entrant clause for `{i, b}`. -/
theorem ent_of_pre {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {i b : Fin k} {t : ℕ} (h : ∀ s ≤ t, S2Pre inst r i b s) : Entrants r {i, b} t := by
  intro s hs l hl
  have hli : l ≠ i := fun e => hl (by simp [e])
  have hlb : l ≠ b := fun e => hl (by simp [e])
  rcases (h s hs l hli hlb).1 with e | e <;> rw [e] <;> decide

/-- `S2Pre` holds at time `0`. -/
theorem pre_zero {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k) :
    S2Pre inst r i b 0 := by
  intro l hli hlb
  obtain ⟨h1, h2, _, h4⟩ := (g_zero inst r d hadm 0 i b l).1 hli hlb
  exact ⟨h1, h2, h4⟩

/-- **P5**: case S2, the certificate with the run-chosen second pivot. -/
theorem cert_s2_run (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) :
    ∃ b, b ≠ i ∧ ∀ t, Inv r t ∧ PhaseQ (S2Pre inst r i b) r i b t := by
  obtain ⟨b, hbi, hfirst⟩ := first_b k inst hk r i
  have hNoEnt : NoEntryObl (S2Pre inst r i b) r i b := by
    intro t hP m hm l hl hev hidle hcol σ hσ
    have hli : l ≠ i := fun e => hl (by simp [e])
    have hlb : l ≠ b := fun e => hl (by simp [e])
    have hPm : ∀ s ≤ m, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s :=
      fun s hs => hP s (le_trans hs hm)
    rcases (hP m hm).2.2 with hpre | hpost
    · exact PhaseCertS2NoEntPre.noent_pre k inst hk hinj hfat r d hadm i htop b hbi hfirst
        m hPm l hli hlb hev hidle hcol σ hσ hpre
    · exact PhaseCertS2NoEntPost.noent_post k inst hk hinj hfat r d hadm i htop b hbi hfirst
        m hPm l hli hlb hev hidle hcol σ hσ hpost
  refine ⟨b, hbi, cert_phase inst hinj hfat r d hadm (S2Pre inst r i b) i b
    (pre_zero inst r d hadm i b) ?_ ?_ hNoEnt
    (PhaseCertArrStep.arr_step k inst hk hinj hfat r d hadm i b) ?_⟩
  · intro t hp hnr hinv
    have hq : ∀ s ≤ t, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s := fun s hs =>
      ⟨(hp s hs).1, ent_of_pre (fun u hu => (hp u (le_trans hu hs)).2),
        Or.inl ⟨(hp s hs).2, fun u hu => hnr u (le_trans hu hs)⟩⟩
    exact PhaseCertS2Step.s2_step k inst hk hinj hfat r d hadm i htop b hbi hfirst
      t hp hnr hinv (hNoEnt t hq)
  · intro T hP hnr hR hno
    have hR0 := hR
    obtain ⟨x, y, hxy, hcx, hcy, hyy, hrest⟩ := hR
    have hmem : ∀ z, colAt r T z = cPivot → z = i ∨ z = b := by
      intro z hz
      by_contra hc
      push Not at hc
      rcases ((hP T le_rfl).2 z hc.1 hc.2).1 with e | e
      · exact absurd (e.symm.trans hz) (by decide)
      · exact absurd (e.symm.trans hz) (by decide)
    have key : colAt r T i = cPivot ∧ colAt r T b = cPivot ∧ r.posAt T i 1 = r.posAt T b 1 ∧
        ∀ l, l ≠ i → l ≠ b → (colAt r T l = cOff ∨ colAt r T l = cMid) ∧
          r.posAt T l 1 + 8 < r.posAt T i 1 := by
      rcases hmem x hcx with hx | hx <;> rcases hmem y hcy with hy | hy <;>
        rw [hx] at hxy hcx hyy hrest <;> rw [hy] at hxy hcy hyy hrest
      · exact absurd rfl hxy
      · exact ⟨hcx, hcy, hyy, hrest⟩
      · refine ⟨hcy, hcx, hyy.symm, fun l h1 h2 => ?_⟩
        obtain ⟨h, h'⟩ := hrest l h2 h1
        exact ⟨h, by rw [← hyy]; exact h'⟩
      · exact absurd rfl hxy
    obtain ⟨hci, hcb, hy, hr⟩ := key
    have gap := PhaseCertS2Cut.s2_gap k inst hk hinj hfat r d hadm i htop b hbi hfirst
      T hP hnr hR0 hno hci hcb hy
    have plain := PhaseCertS2Cut.s2_plain k inst hk hinj hfat r d hadm i htop b hbi hfirst
      T hP hnr hR0 hno hci hcb hy
    have single := PhaseCertS2Cut.s2_single k inst hk hinj hfat r d hadm i htop b hbi hfirst
      T hP hnr hR0 hno hci hcb hy
    exact ⟨i, b, rfl, readyW_cut inst r d hadm i b T hbi.symm hci hcb hy hr gap plain single hno⟩
  · intro t j hP hev hidle
    rcases (hP t le_rfl).2.2 with hpre | hpost
    · by_cases hc : colAt r t j = cOff ∨ colAt r t j = cMid
      · exact PhaseCertS2LookPre.look_pre_off k inst hk hinj hfat r d hadm i htop b hbi hfirst
          t j hP hev hidle hc hpre
      · exact PhaseCertS2LookPre.look_pre_lead k inst hk hinj hfat r d hadm i htop b hbi hfirst
          t j hP hev hidle hc hpre
    · by_cases hc : colAt r t j = cOff ∨ colAt r t j = cMid
      · exact PhaseCertS2LookPost.look_post_off k inst hk hinj hfat r d hadm i htop b hbi hfirst
          t j hP hev hidle hc hpost
      · exact PhaseCertS2LookPost.look_post_rest k inst hk hinj hfat r d hadm i htop b hbi
          hfirst t j hP hev hidle hc hpost

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2
