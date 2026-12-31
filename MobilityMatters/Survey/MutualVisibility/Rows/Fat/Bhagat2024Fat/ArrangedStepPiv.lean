module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ArrangedInv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrPiv

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the pivot clauses are kept by one step (`step_piv`)

Piece of hub task #3416 (`Arranged.arranged_holds`, route of 12 Dec 2026), over the auxiliary
invariant `ArrangedInv.ArrInv`.  **Proved** `step_piv`.  Hypotheses: the run hypotheses of `Arranged.arranged_holds`, `hU` (only `a`, `b` ever show a pivot colour, `PivotsUnique.pivots_unique`), `hR : ReadyAt` (= `Arranged.ArrangedReady` unfolded).

Proof.  `ReadyAt` gives `ReadyW` (`PhaseCertificate.readyW_of_readyAt`: the four
clauses agree and the stale-Look clause is the left disjunct), and
`PhaseCertArrPiv.arr_piv_core` proves the pivot step from `ReadyW`; so
`step_piv_bounded` is that application, with the same statement, name and
visibility.  The former `sp_*` helpers were thin wrappers of the `ap_*` lemmas
already used by `arr_piv_core`, and nothing outside this file used them, so
they are removed.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.1, 3.10-3.15 (pivots keep `L_p`, colours, sides and gap) | `step_piv_bounded`, `step_piv` | PROVED |
| (wrapper) `ReadyAt` gives `ReadyW`, pivot step via `arr_piv_core` | `step_piv_bounded` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedStepPiv

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv

/-- **The pivot clauses are kept by one step.** -/
theorem step_piv_bounded
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k)
    (t₀ : ℕ) (hR : ReadyAt r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInv r a b t₀ s)
    (hU' : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = a ∨ l = b) :
    PivPart r a b t₀ (t + 1) :=
  PhaseCertArrPiv.arr_piv_core inst r d hadm a b t₀
    (PhaseCertificate.readyW_of_readyAt r a b t₀ hR) t ht hH hU'

/-- Specialization for callers with uniqueness throughout the run. -/
theorem step_piv
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : ReadyAt r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInv r a b t₀ s) :
    PivPart r a b t₀ (t + 1) := by
  exact step_piv_bounded k inst hk hinj hfat r d hadm a b t₀ hR t ht hH (fun s _ l => hU s l)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedStepPiv
