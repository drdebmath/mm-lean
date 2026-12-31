module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceAlignGo
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceHBlockDesign

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the alignment process (S3, stage 1)

Piece of hub task #3417 (`Place.place_step`), [Bhagat2024Fat] §3.4 (alignment process) and §3.7
(FreeSpaceChecking), Lemmas 3.6-3.7 (pp. 89-91), program `bhagatProg` with deviations (viii)-(xv).
`align_step`: after the pivots are ready at `t₀`, at a time `t₁` at which some robot is not yet placed
and FreeSpaceChecking succeeds on some side (`FreeAt`), within `17` epochs one more robot is placed,
or some robot dodges (`Mv`), or at a quiet time `HBlock` holds on one side `s = 1` or `s = -1`.
Form of design #6243 (22 Dec 2026): stages `PlaceHBlockDesign.settle` (7 epochs), `free_step` (3)
and `PlaceAlignGo.go_step` (7, #3599), all three proved.  `go_step` is about the program with the repaired
selection rule `Program.AlignSel` (deviation (xv), #6387).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.6-3.7 (pivot `free`, a robot of `L_s` aligns into the half window) | `align_step` | PROVED (one step of the lemmas, for `bhagatProg`) |

No survey row is stated here.  Import closure over 60 files: waived on 22 Dec 2026 for importers of
`PhaseCertificate`.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceAlign

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveEpoch

/-- **The alignment process blocks a half window within 17 epochs** ([Bhagat2024Fat] Lemmas 3.6-3.7). -/
theorem align_step
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t₁ : ℕ) (ht₁ : t₀ ≤ t₁)
    (hlt : placed r t₁ < k - 2) (hfree : FreeAt r t₁) :
    ∀ u T, t₁ ≤ u → r.EpochsOn d.crashedᶜ 17 u T →
      ∃ t', t₁ ≤ t' ∧ t' ≤ T ∧ (placed r t₁ < placed r t' ∨ Mv r t' ∨
        (QuietAB r a b t' ∧ NoAl r t' ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HBlock (fullView r t') s)) :=
  PlaceHBlockDesign.align_step_of PlaceHBlockDesign.settle PlaceHBlockDesign.free_step
    (fun k inst hk hinj hfat r d hadm a b t₀ hR => PlaceAlignGo.go_step k inst hk hinj hfat r d hadm a b
      (by
        obtain ⟨x, y, _, _, h, ho⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hR.1
        intro t l hl
        rcases h.only t l hl with rfl | rfl <;> rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) t₀ hR)
    k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ hlt hfree

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceAlign
