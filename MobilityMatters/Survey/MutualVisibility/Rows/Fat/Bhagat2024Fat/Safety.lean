module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificate

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): no collision under `.touchAtRest` (S5)

Piece S5 of hub task #3395 (plan of hub task #924).  **Proved here:** `safety : SafetyStmt bhagatProg`:
on every admitted event run from a start of `k ≥ 3` unit discs on distinct points (they may touch),
every step is `SweptFree .touchAtRest` ([Bhagat2024Fat] Lemmas 3.5, 3.8, 3.11; §3.7 pp. 92-93).
Under `.touchAtRest` the common start pair of two robots touching at the start of a step is exempt
(a robot may leave a contact, `Fat.leave_contact_sweptFree`); every other pair of points of the two
swept segments must be more than 2 apart when either robot moves, so **contact at arrival is a
collision** (fidelity item (a)): check every move class of `bRule` (vertical / inclined, horizontal,
alignment, `h1`-`h3`, `u_k`, expansion) keeps the source's clearance.  The moves are read through
`Bridge.compute_gRule`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Thm 1 "collision free", Lemmas 3.5, 3.8, 3.11 | `safety` | PROVED (hub task #6196, from `PhaseCertificate.safety_cert`) |
| the 21 colours by move class (rule level) | `col_cases` | PROVED |

Proof (hub task #6196): the phase certificate `PhaseCertificate.cert_run` (hub task #3721) gives the
reservation invariant `SafetyInv.Inv` at every time of every admitted run, hence every swept check
(`SafetyInv.swept_of_inv`).  The earlier route, one lemma `look_*` per move class (#3422-#3430), is
no longer used.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Safety

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- Every colour lies in one of the nine move classes. -/
theorem col_cases (c : Col) :
    (c = cOff ∨ c = cMid) ∨ c = cCand ∨ c = cVmove ∨ c = cHmove ∨ (c = cAlign1 ∨ c = cAlign1o) ∨
      (c = cMv1 ∨ c = cMv2 ∨ c = cMv3) ∨ c = cExpansion ∨ c = cVertex ∨
      (c = cAmove ∨ c = cPivot ∨ c = cPrefree ∨ c = cFree ∨ c = cPemove ∨ c = cExpanded ∨ c = cEmove ∨
        c = cAlign2 ∨ c = cMv4) := by
  revert c
  decide

/-- **No collision** ([Bhagat2024Fat] Lemmas 3.5, 3.8, 3.11) at the variant's contact rule. -/
theorem safety : SafetyStmt bhagatProg :=
  PhaseCertificate.safety_cert

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Safety
