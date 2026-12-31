module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyStay
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertPostLookOff
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertPostLookAlign1
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertPostLookMv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertPostLookExp
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertPostLookVertex

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS2LookPost (piece of #3799)

**Post-ready Looks are safe.** An idle *Look* at a time of the arranged clause `PostQ` keeps the
reservations separated: of an `off`/`mid` robot (`look_post_off`), of any other robot
(`look_post_rest`).

Common hypotheses: an admitted run from a legal start of case S2 (`i` the unique robot of the
topmost start line), and the second pivot `b ≠ i` chosen by the run as the robot with the **first
entering idle Look** among the robots other than `i` (`hfirst`: every idle *Look* of a robot
`l ≠ i` not showing a colour of `candFam ∪ pivFam` whose rule output (for `σ = ±1`) enters
`candFam ∪ pivFam` comes no earlier than such a *Look* of `b`; if no robot other than `i` ever has
an entering *Look*, `b` is any robot `≠ i`).  The choice is rule-level, not colour-level, so that a
robot that crashes between its entering *Look* and its *Compute* is still the second pivot.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.3–3.8 (after the first ready time; S2 analogue of #3812–#3815) | `look_post_off` | PROVED here from the case-free piece `PhaseCertPostLookOff.post_look_off` (#3987, proved) |
| [Bhagat2024Fat] §3.3–3.8 (after the first ready time; S2 analogue of #3812–#3815) | `look_post_rest` | PROVED here: colours that never move by `SafetyStay.look_stay`; `cand`/`vmove`/`hmove` cannot occur after the ready time (`post_no_lead`, from `PivPart`/`RestPart`); `align1`, `move1`–`move3`, `expansion`, `vertex` from the case-free pieces #3988–#3991 (proved) |
| no robot shows `cand`, `vmove` or `hmove` at a `PostQ` time | `post_no_lead` | PROVED |

The pieces are stated case-free (`Inv` prefix, `Entrants`, `PostQ` only), so that case S1 can use
them as well (coordinator ruling: one shared post-ready argument).
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2LookPost

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- Every colour lies in one of the move classes (as `PhaseCertLookS1.col_cases_s1`). -/
theorem post_col_cases (c : Col) :
    (c = cOff ∨ c = cMid) ∨ (c = cCand ∨ c = cVmove ∨ c = cHmove) ∨
      (c = cAlign1 ∨ c = cAlign1o) ∨ (c = cMv1 ∨ c = cMv2 ∨ c = cMv3) ∨ c = cExpansion ∨ c = cVertex ∨
      (c = cAmove ∨ c = cPivot ∨ c = cPrefree ∨ c = cFree ∨ c = cPemove ∨ c = cExpanded ∨
        c = cEmove ∨ c = cAlign2 ∨ c = cMv4) := by
  revert c
  decide

/-- **No leader colour after the ready time**: at a `PostQ` time the pivots show `pivFam` and the
other robots `restFam`, neither of which contains `cand`, `vmove` or `hmove`. -/
theorem post_no_lead {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t : ℕ) (hpost : PostQ r a b t) (j : Fin k) :
    ¬ (colAt r t j = cCand ∨ colAt r t j = cVmove ∨ colAt r t j = cHmove) := by
  obtain ⟨x, y, t₀, -, ht0, -, harr⟩ := hpost
  obtain ⟨-, -, hPiv, hRest, -⟩ := harr t ht0 le_rfl
  have hc : colAt r t j ∈ pivFam ∨ colAt r t j ∈ restFam := by
    by_cases hx : j = x
    · subst hx; exact Or.inl hPiv.1
    by_cases hy : j = y
    · subst hy; exact Or.inl hPiv.2.1
    exact Or.inr (hRest.1 j hx hy)
  rintro (h | h | h) <;> rw [h] at hc <;> revert hc <;> decide

/-- post-ready Look of an `off`/`mid` robot. -/
theorem look_post_off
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
    (t : ℕ) (j : Fin k) (hP : ∀ s ≤ t, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s)
    (hev : r.ev t = .look j) (hidle : (r.state t).phase j = .idle)
    (hcol : (colAt r t j = cOff ∨ colAt r t j = cMid)) (hpost : PostQ r i b t) :
    ∀ l, l ≠ j → SepAt r (t + 1) j l := by
  exact PhaseCertPostLookOff.post_look_off k inst hk hinj hfat r d hadm i b t j
    (fun s hs => (hP s hs).1) (hP t le_rfl).2.1 hpost hev hidle hcol

/-- post-ready Look of any other robot. -/
theorem look_post_rest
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
    (t : ℕ) (j : Fin k) (hP : ∀ s ≤ t, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s)
    (hev : r.ev t = .look j) (hidle : (r.state t).phase j = .idle)
    (hcol : ¬ (colAt r t j = cOff ∨ colAt r t j = cMid)) (hpost : PostQ r i b t) :
    ∀ l, l ≠ j → SepAt r (t + 1) j l := by
  have hinv : ∀ s ≤ t, Inv r s := fun s hs => (hP s hs).1
  have hent : Entrants r {i, b} t := (hP t le_rfl).2.1
  rcases post_col_cases (colAt r t j) with hc | hc | hc | hc | hc | hc | hc
  · exact absurd hc hcol
  · exact absurd hc (post_no_lead r i b t hpost j)
  · exact PhaseCertPostLookAlign1.post_look_align1 k inst hk hinj hfat r d hadm i b t j hinv hent
      hpost hev hidle hc
  · exact PhaseCertPostLookMv.post_look_mv k inst hk hinj hfat r d hadm i b t j hinv hent hpost
      hev hidle hc
  · exact PhaseCertPostLookExp.post_look_exp k inst hk hinj hfat r d hadm i b t j hinv hent hpost
      hev hidle hc
  · exact PhaseCertPostLookVertex.post_look_vertex k inst hk hinj hfat r d hadm i b t j hinv hent
      hpost hev hidle hc
  · exact SafetyStay.look_stay k inst hk hinj hfat r d hadm t j hinv hev hidle hc

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2LookPost
