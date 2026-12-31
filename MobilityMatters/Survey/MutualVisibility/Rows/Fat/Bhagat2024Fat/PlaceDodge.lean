module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceHBlockDesign

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): an aligned robot starts dodging (S3, stage 2)

Piece of hub task #3417 (`Place.place_step`), [Bhagat2024Fat] §3.4 and §3.7, Lemmas 3.7-3.8
(pp. 90-92), program `bhagatProg` with deviations (viii)-(xiv).  `dodge_start`: after the pivots are
ready at `t₀`, if at a quiet time `t₁` (`QuietAB`, `NoAl`) `HBlock` holds on one side `s = 1` or `s = -1`,
then within `5` epochs some robot dodges (`Mv`).  Form of design #6243 (22 Dec 2026).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.7-3.8 (pivot back to `pivot`, the robot nearest `v_s` dodges to `h1`) | `dodge_start` | PROVED (`PlaceHBlockDesign.dodge_start`) |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceDodge

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveEpoch

/-- **An aligned robot starts dodging within 5 epochs** ([Bhagat2024Fat] Lemmas 3.7-3.8). -/
theorem dodge_start
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t₁ : ℕ) (ht₁ : t₀ ≤ t₁)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (hB : HBlock (fullView r t₁) s)
    (hq : QuietAB r a b t₁) (hal : NoAl r t₁) :
    ∀ u T, t₁ ≤ u → r.EpochsOn d.crashedᶜ 5 u T →
      ∃ t', t₁ ≤ t' ∧ t' ≤ T ∧ Mv r t' :=
  PlaceHBlockDesign.dodge_start k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ s hs hB hq hal

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceDodge
