module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLiveAux

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a free pivot without free space (S4)

Piece of hub task #3506 (`ExpandPlacing.expand_placing`, [Bhagat2024Fat] §3.4, §3.7, Lemmas 3.7-3.9).
**Proved** `placing_free`: no expansion colour and no dodging colour (`mv1`-`mv4`) at `t`, a pivot
shows `free`, FreeSpaceChecking fails on the whole configuration (`¬ FreeAt`); within 20 epochs one
more robot is placed or `FreeAt` holds.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.7 (a free pivot saw free space) | `placing_free` | PROVED |

The proof is `PhaseCertLiveAux.placing_free_cert` (hub task #6240), from the phase certificate, with
`ArrangedReady`, `placed`, `fullView` and `FreeAt` unfolded.  The hypotheses exclude each other: a pivot
showing `free` after the ready time implies `FreeAt` (`PhaseCertLiveAux.free_pivot_freeS`), which
contradicts `¬ FreeAt`.  So no robot is placed in the proof and the bound of 20 epochs is not used.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandPlacingFree

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- **A free pivot without free space: a robot is placed or space is free within 20 epochs**
([Bhagat2024Fat] §3.7, Lemmas 3.7-3.9). -/
theorem placing_free
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placed r t < k - 2) (hnf : ¬ FreeAt r t)
    (hNE : ¬ (colAt r t a ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨
      colAt r t b ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨ ∃ l, colAt r t l = cEmove))
    (hmv : ∀ l, colAt r t l ∉ ({cMv1, cMv2, cMv3, cMv4} : Finset Col))
    (hF : colAt r t a = cFree ∨ colAt r t b = cFree) :
    ∀ T, r.EpochsOn d.crashedᶜ 20 t T →
      ∃ t', t ≤ t' ∧ t' ≤ T ∧ (placed r t < placed r t' ∨ FreeAt r t') := by
  exact PhaseCertLiveAux.placing_free_cert k inst hk hinj hfat r d hadm a b hU t₀ hR t ht hlt hnf
    hNE hmv hF

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandPlacingFree
