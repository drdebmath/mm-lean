module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificate
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ArrangedInv

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the snapshot clause is kept by one step (`step_snap`)

Piece of hub task #3416 (`Arranged.arranged_holds`, route of 12 Dec 2026), over the auxiliary
invariant `ArrangedInv.ArrInv`.  **Proved** `step_snap`.  Hypotheses: the run hypotheses of `Arranged.arranged_holds`, `hU` (only `a`, `b` ever show a pivot colour, `PivotsUnique.pivots_unique`), `hR : ReadyAt` (= `Arranged.ArrangedReady` unfolded).

| source | Lean name | status |
|---|---|---|
| (engine) snapshots of looked robots | `step_snap` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedStepSnap

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv

/-- **The snapshot clause is kept by one step.** -/
theorem step_snap_bounded
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k)
    (t₀ : ℕ) (hR : ReadyAt r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInv r a b t₀ s)
    (hU' : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = a ∨ l = b) :
    SnapPart r t₀ (t + 1) := by
  exact MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate.snap_since r t₀ (t + 1) (Nat.le_succ_of_le ht)

/-- Specialization for callers with uniqueness throughout the run. -/
theorem step_snap
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : ReadyAt r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInv r a b t₀ s) :
    SnapPart r t₀ (t + 1) := by
  exact step_snap_bounded k inst hk hinj hfat r d hadm a b t₀ hR t ht hH (fun s _ l => hU s l)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedStepSnap
