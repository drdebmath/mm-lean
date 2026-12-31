module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ArrangedInv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertConsumers

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): an idle `cAlign1` robot sees both pivots (S4)

Piece of hub task #3636 (`ExpandPlacingAlign.placing_align`, [Bhagat2024Fat] §3.4).
**Statement** of `align1_sees_pivs`: given the pivot-symmetry / monotone-radius facts `hSym` (from
`ExpandPlacingAlignSym.piv_sym`), at any time `u ≥ t₀` where both pivots are in
`{cPivot, cPrefree, cFree}`
and no robot shows `cMv1..cMv4` or `cEmove`, every idle `cAlign1` or `cAlign1o` robot `l` sees both pivots
`a` and `b` (`SeesFatBoundary`).
Route: the statement is `PhaseCertConsumers.align1_sees_pivs_cert` (#6197).  The phase certificate
(#3721) gives `ArrInv` from `t₀` and, by its selection history, bounds the height of every waiting robot
by that of an idle `cAlign1` robot, so no robot lies between that robot and `L_p`, and the boundary
segments to the pivots are clear.  `hSym` is not needed (it is kept in the statement for the caller).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4 (an idle `align1` robot sees both pivots) | `align1_sees_pivs` | PROVED (hub task #3774; from the phase certificate, #6197, #6239) |

No `sorry` in the import chain.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandPlacingAlignSees

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv

/-- The colours of a robot waiting below `L_p`: `off`, `mid` and the aligning colours. -/
def epas_waitingCol : Finset Col := {cOff, cMid, cAlign1, cAlign2, cAlign1o}

/-- **An idle `cAlign1` robot sees both pivots** ([Bhagat2024Fat] §3.4). -/
theorem align1_sees_pivs
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (hSym :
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
        radAt r a b u = min (e₀ * (r.posAt u a 0 - cx0)) ((-e₀) * (r.posAt u b 0 - cx0))))
    (u : ℕ) (hu : t₀ ≤ u)
    (ha : colAt r u a = cPivot ∨ colAt r u a = cPrefree ∨ colAt r u a = cFree)
    (hb : colAt r u b = cPivot ∨ colAt r u b = cPrefree ∨ colAt r u b = cFree)
    (hnomv : ∀ j, colAt r u j ∉ ({cMv1, cMv2, cMv3, cMv4, cEmove} : Finset Col))
    (l : Fin k) (hl : colAt r u l = cAlign1 ∨ colAt r u l = cAlign1o) (hidle : (r.state u).phase l = .idle) :
    SeesFatBoundary (r.posAt u) l a ∧ SeesFatBoundary (r.posAt u) l b := by
  exact PhaseCertConsumers.align1_sees_pivs_cert k inst hk hinj hfat r d hadm a b hU t₀ hR hSym u hu
    ha hb hnomv l hl hidle

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandPlacingAlignSees
