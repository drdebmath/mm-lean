module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ArrangedInv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLiveAux

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): pivot symmetry and monotone expansion radius (S4)

Piece of hub task #3636 (`ExpandPlacingAlign.placing_align`, [Bhagat2024Fat] §3.4-3.5).
`piv_sym`: from `PhaseCertificate.ReadyW` at `t₀`, the minimum half-span `minR` around the initial
centre `cxAt r a b t₀` is non-decreasing, and whenever both pivots are in `{cPivot, cPrefree, cFree}`
(or either pivot is `cFree`), `cxAt r a b u = cxAt r a b t₀` and `radAt r a b u = minR`.

The proof is `PhaseCertLiveAux.piv_sym_cert` (hub task #6240), the same statement proved from the
phase certificate: the auxiliary expansion invariant is run over the whole arranged window with one
centre for all expansions.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.5 (pivot symmetry and monotone radius across expansions) | `piv_sym` | PROVED (by `PhaseCertLiveAux.piv_sym_cert`) |

Import closure: 146 files, through `PhaseCertLiveAux` (limit 60 waived by the coordinator, 22 Dec 2026).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandPlacingAlignSym

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv

/-- **Pivot symmetry and monotone radius**: around `cx0 = cxAt r a b t₀`, the minimum half-span
is non-decreasing, and whenever both pivots are in `{cPivot, cFree}` (or one is `cFree`),
`cxAt` equals `cx0` and `radAt` equals that half-span. -/
theorem piv_sym
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀) :
    let cx0 := cxAt r a b t₀
    let e₀ : ℝ := if r.posAt t₀ b 0 < r.posAt t₀ a 0 then 1 else -1
    (∀ u, t₀ ≤ u →
      min (e₀ * (r.posAt u a 0 - cx0)) ((-e₀) * (r.posAt u b 0 - cx0)) ≤
      min (e₀ * (r.posAt (u + 1) a 0 - cx0)) ((-e₀) * (r.posAt (u + 1) b 0 - cx0))) ∧
    (∀ u, t₀ ≤ u →
      (((colAt r u a = cPivot ∨ colAt r u a = cPrefree ∨ colAt r u a = cFree) ∧
        (colAt r u b = cPivot ∨ colAt r u b = cPrefree ∨ colAt r u b = cFree)) ∨
        colAt r u a = cFree ∨ colAt r u b = cFree) →
      cxAt r a b u = cx0 ∧
      radAt r a b u = min (e₀ * (r.posAt u a 0 - cx0)) ((-e₀) * (r.posAt u b 0 - cx0))) := by
  exact PhaseCertLiveAux.piv_sym_cert k inst hk hinj hfat r d hadm a b hU t₀ hR

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandPlacingAlignSym
