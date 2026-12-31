module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificate
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ArrangedInv

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the invariant holds at the ready time (`inv_init`)

Piece of hub task #3416 (`Arranged.arranged_holds`, route of 12 Dec 2026), over the auxiliary
invariant `ArrangedInv.ArrInv`.  **Proved** `inv_init`.  Hypotheses: the run hypotheses of `Arranged.arranged_holds`, `hU` (only `a`, `b` ever show a pivot colour, `PivotsUnique.pivots_unique`), `hR : ReadyAt` (= `Arranged.ArrangedReady` unfolded).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.3, Lemma 3.2 (the arranged configuration at the ready time) | `inv_init` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInvInit

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv

/-- **The invariant holds at the ready time.** -/
theorem inv_init_bounded
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k)
    (t₀ : ℕ) (hR : ReadyAt r a b t₀)
    (hU' : ∀ s ≤ t₀, ∀ l, colAt r s l ∈ pivFam → l = a ∨ l = b) :
    ArrInv r a b t₀ t₀ := by
  clear hk hinj hfat hU'
  exact (MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate.arr_init_w inst r d hadm a b t₀
    (MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate.readyW_of_readyAt r a b t₀ hR)).2

/-- Specialization for callers with uniqueness throughout the run. -/
theorem inv_init
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : ReadyAt r a b t₀) :
    ArrInv r a b t₀ t₀ := by
  exact inv_init_bounded k inst hk hinj hfat r d hadm a b t₀ hR (fun s _ l => hU s l)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInvInit
