module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLiveEpoch

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a started expansion frees space within 16 epochs (S4)

Piece of hub task #3504 (`ExpandQuiet.expand_quiet`, [Bhagat2024Fat] §3.5, Lemmas 3.10-3.14,
pp. 92-93).  `expand_quiet` (20 epochs) is proved from two stages: `ExpandQuietTurn.turn_step`
(4 epochs) and `ExpandQuietGrow.grow_step` (16 epochs).  `grow_step`: at `t` a pivot shows
`expansion`, `pivot expand moving` or `expanded`, FreeSpaceChecking fails on both sides and some
robot is not placed; for every `u ≥ t`, within 16 epochs from `u` one more robot is placed or
`FreeAt` holds (at some time between `t` and the end).

Proof: `PhaseCertLiveEpoch.expansion_progress` (hub task #6241, from the phase certificate) gives,
from any expansion colour, a time within 7 epochs at which `FreeAt` holds; 7 ≤ 16, so the second
outcome always occurs.  The hypotheses `hU`, `hlt` and `hnf` are not used.  The import closure is
over 60 files (waived by the coordinator on hub task #3630, 22 Dec 2026).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.11-3.14 (the expansion completes) | `grow_step` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandQuietGrow

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- **A started expansion frees space within 16 epochs** ([Bhagat2024Fat] Lemmas 3.11-3.14). -/
theorem grow_step
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placed r t < k - 2) (hnf : ¬ FreeAt r t)
    (hE : colAt r t a ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨
      colAt r t b ∈ ({cExpansion, cPemove, cExpanded} : Finset Col)) :
    ∀ u T, t ≤ u → r.EpochsOn d.crashedᶜ 16 u T →
      ∃ t', t ≤ t' ∧ t' ≤ T ∧ (placed r t < placed r t' ∨ FreeAt r t') := by
  intro u T hu hep
  obtain ⟨t', h1, h2, h3, -⟩ := PhaseCertLiveEpoch.expansion_progress k inst hk hinj hfat r d hadm
    a b t₀ hR.1 t ht hE u T hu (hep.mono (by norm_num))
  exact ⟨t', h1, h2, Or.inr h3⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandQuietGrow
