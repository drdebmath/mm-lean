module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceHBlockDesign
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.AlignSelDesign

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a selected robot aligns into a half window (S3, stage 1c)

Piece of hub task #3497 (`PlaceAlign.align_step`), [Bhagat2024Fat] §3.4, Lemma 3.7 and the robot
selection of pp. 90-91, program `bhagatProg` with deviations (viii)-(xv).  Statement of 22 Dec 2026
(design #6243).  `go_step`: from a quiet time `t₁` (`QuietAB`, `NoAl`) with `FreeAt`, a robot not yet
placed and a pivot showing `free`, within `7` epochs a robot dodges (`Mv`), or at a quiet time `HBlock`
holds on one side `s = 1` or `s = -1`.

The proof is `AlignSelDesign.goStep` (#6304, #6387): at a quiet time without `HBlock` some robot of the
highest waiting line is selected in every frame, and it lands on a half window within seven epochs.  It
needs no premise on what the selected robot sees of a full arc (`PlaceHBlockDesign.SelSight` is not used).
It is about the program with the repaired selection rule `Program.AlignSel` (deviation (xv), #6387).  For
the rule before that repair the statement failed on a run with 1029 robots (numerical, notes of #3599).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.6-3.7 | `go_step` | PROVED (one step of the lemmas, for `bhagatProg`) |

No survey row is stated here.  Import closure over 60 files: waived on 22 Dec 2026 for importers of
`PhaseCertificate`.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceAlignGo

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveEpoch

theorem go_step
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t₁ : ℕ) (ht₁ : t₀ ≤ t₁)
    (hlt : placed r t₁ < k - 2) (hfree : FreeAt r t₁) (hq : QuietAB r a b t₁) (hal : NoAl r t₁)
    (hfp : colAt r t₁ a = cFree ∨ colAt r t₁ b = cFree) :
    ∀ u T, t₁ ≤ u → r.EpochsOn d.crashedᶜ 7 u T →
      ∃ t', t₁ ≤ t' ∧ t' ≤ T ∧ (Mv r t' ∨
        (QuietAB r a b t' ∧ NoAl r t' ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HBlock (fullView r t') s)) :=
  AlignSelDesign.goStep k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ hlt hfree hq hal hfp

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceAlignGo
