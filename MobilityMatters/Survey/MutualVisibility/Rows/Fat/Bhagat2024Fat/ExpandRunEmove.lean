module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLiveAux

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): an `expand moving` robot only during an expansion (S4)

Piece of hub task #3505 (`ExpandRun.expand_running`, [Bhagat2024Fat] §3.5, Lemmas 3.11-3.12,
pp. 92-93).  `emove_exp`: from the ready time on, whenever some robot shows `expand moving`, a
pivot shows `expansion`, `pivot expand moving` or `expanded`.

Proof: `PhaseCertLiveAux.emove_exp_cert` (hub task #6240), which reads the clause on `expand moving`
robots off the auxiliary expansion invariant kept over the whole arranged window by the phase
certificate (#3721).  `Arranged.ArrangedReady` is `ArrangedInv.ReadyAt` unfolded (`Arranged.ar_ready`).
`ArrangedInv.ArrInv` alone does not give the statement: a pivot must have seen every `vertex` robot
that still holds a snapshot on which `vertexRule` fires.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.11-3.12 (`expand moving` only during an expansion) | `emove_exp` | PROVED (from the phase certificate, #6240) |

Import closure over 60 files: waived by the coordinator (22 Dec 2026).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandRunEmove

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- **An `expand moving` robot only during an expansion** ([Bhagat2024Fat] Lemmas 3.11-3.12). -/
theorem emove_exp
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (l : Fin k) (hl : colAt r t l = cEmove) :
    colAt r t a ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨
      colAt r t b ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) := by
  exact PhaseCertLiveAux.emove_exp_cert k inst hk hinj hfat r d hadm a b hU t₀
    (Arranged.ar_ready r a b t₀ hR) t ht l hl

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandRunEmove
