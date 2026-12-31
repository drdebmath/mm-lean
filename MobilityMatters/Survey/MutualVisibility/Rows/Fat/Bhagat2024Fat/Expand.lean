module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandRun
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandPlacing
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandQuiet

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): an expansion makes free space (S4)

Piece S4 of hub task #3401 (plan of #3395/#924), [Bhagat2024Fat] §3.5, Lemmas 3.10-3.14
(pp. 92-93).  **Proved** `expand_step`: after the pivots are ready at `t₀`, at a time `t` at
which some robot is not yet placed and FreeSpaceChecking fails on both sides, within `20` epochs
one more robot is placed or FreeSpaceChecking succeeds on some side: both pivots turn
`expansion`, the `vertex` robots move horizontally to the circle of twice the radius
(`expand moving`, then `vertex`), the pivots move along `L_p` to it (`pivot expand moving`,
`expanded`, `pivot`).  The radius is at least `5` (`ArrangedAt`), so after doubling both arcs have
`a_l ≥ 5` and `b_l ≥ 4` (every robot of `S_s(t)` is at most `rad` above `L_p`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.10-3.14 (an expansion in O(1) rounds frees space) | `expand_step` | PROVED |

Status (hub task #3418, 23 Dec 2026): `expand_step` PROVED by cases on the colours at `t`
(the pivots in `pivFam` by `Arranged.arranged_holds`): an expansion under way
(`ExpandRun.expand_running`, #3505), else a placement under way
(`ExpandPlacing.expand_placing`, #3506), else both pivots `pivot` or `prefree` with no moving colour
(`ExpandQuiet.expand_quiet`, #3504).  The helpers `ex_piv`, `ex_mov` are PROVED (`decide`).
No `sorry` in the import chain.  The import closure is over 60 files, as is that of `Arranged`,
which the statement imports.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Expand

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- Helper: a pivot colour outside the expansion colours and `free` is `pivot` or `prefree`. -/
theorem ex_piv : ∀ c : Col, c ∈ pivFam → c ∉ ({cExpansion, cPemove, cExpanded} : Finset Col) →
    c ≠ cFree → c = cPivot ∨ c = cPrefree := by decide

/-- Helper: a colour that is neither `expand moving` nor a placing colour is not moving. -/
theorem ex_mov : ∀ c : Col, c ≠ cEmove →
    c ∉ ({cAlign1, cAlign1o, cAlign2, cMv1, cMv2, cMv3, cMv4} : Finset Col) → c ∉ movingS := by decide

/-- **Free space (or one more placed robot) within 20 epochs** ([Bhagat2024Fat]
Lemmas 3.10-3.14). -/
theorem expand_step
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placed r t < k - 2) (hnf : ¬ FreeAt r t) :
    ∀ T, r.EpochsOn d.crashedᶜ 20 t T →
      ∃ t', t ≤ t' ∧ t' ≤ T ∧ (placed r t < placed r t' ∨ FreeAt r t') := by
  by_cases hE : colAt r t a ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨
      colAt r t b ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨ ∃ l, colAt r t l = cEmove
  · exact ExpandRun.expand_running k inst hk hinj hfat r d hadm a b hU t₀ hR t ht hlt hnf hE
  by_cases hP : colAt r t a = cFree ∨ colAt r t b = cFree ∨
      ∃ l, colAt r t l ∈ ({cAlign1, cAlign1o, cAlign2, cMv1, cMv2, cMv3, cMv4} : Finset Col)
  · exact ExpandPlacing.expand_placing k inst hk hinj hfat r d hadm a b hU t₀ hR t ht hlt hnf hE hP
  have hA := Arranged.arranged_holds k inst hk hinj hfat r d hadm a b hU t₀ hR t ht
  push Not at hE hP
  obtain ⟨hEa, hEb, hEl⟩ := hE
  obtain ⟨hPa, hPb, hPl⟩ := hP
  exact ExpandQuiet.expand_quiet k inst hk hinj hfat r d hadm a b hU t₀ hR t ht hlt hnf
    ⟨ex_piv _ hA.2.1 hEa hPa, ex_piv _ hA.2.2.1 hEb hPb, fun l => ex_mov _ (hEl l) (hPl l)⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Expand
