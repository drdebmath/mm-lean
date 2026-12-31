module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceMvSeesDesign

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a dodging robot turns `vertex` (S3, stage 3)

Piece of hub task #3417 (`Place.place_step`), [Bhagat2024Fat] §3.7, Lemmas 3.8-3.9 (pp. 91-92). After
the pivots are ready at `t₀`, if a robot shows a dodging colour (`cMv1`..`cMv4`) at `t₁`, the number
of placed robots grows within `10` epochs (`8` suffice, `PlaceMvSeesDesign.mv_finish`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.8-3.9 (dodging through `h2`, `h3` to `u_k`, then `vertex`) | `mv_finish` | PROVED (`PlaceMvSeesDesign.mvFinish`) |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceMv

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- **A dodging robot is placed** ([Bhagat2024Fat] Lemmas 3.8-3.9): within `10` epochs the number of
placed robots grows. -/
theorem mv_finish
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t₁ : ℕ) (ht₁ : t₀ ≤ t₁)
    (l : Fin k) (hl : colAt r t₁ l = cMv1 ∨ colAt r t₁ l = cMv2 ∨ colAt r t₁ l = cMv3 ∨
      colAt r t₁ l = cMv4) :
    ∀ u T, t₁ ≤ u → r.EpochsOn d.crashedᶜ 10 u T →
      ∃ t', t₁ ≤ t' ∧ t' ≤ T ∧ placed r t₁ < placed r t' :=
  PlaceMvSeesDesign.mvFinish k inst hk hinj hfat r d hadm a b hU t₀ hR t₁ ht₁ l hl

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceMv
