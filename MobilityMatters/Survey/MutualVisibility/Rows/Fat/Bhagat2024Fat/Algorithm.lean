module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Stmts
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Safety
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Progress

@[expose] public section

/-!
# Mutual visibility, fat robots, ASYNC, rigid, one axis: the algorithm of [Bhagat2024Fat]

Hub task #3395 (piece of #924).  **PROVED**: `bhagat_solver`, a team-free program of the variant's
axes (`axes_fat`: ASYNC event runs, rigid, one signed axis, lights, known unit, no halt) that is
safe under `.touchAtRest` and reaches mutual visibility (boundary sight) within `A k + B` epochs,
from every start of `k ≥ 3` unit discs on distinct points that may touch.  The witnesses are
`Program.bhagatProg` (21 colours), `A = 65` and `B = 64`.

The program follows [Bhagat2024Fat] §3 (pivots selection and adjustment §3.2-3.3, intermediate
adjustment §3.4 with FreeSpaceChecking §3.7, expansion §3.5; Lemmas 3.7-3.17, Theorem 1 p. 93).
The proof is in the pieces (plan of hub task #924):
* `Program`: S1, the program, with explicit points for the paper's "suitable points";
* `Bridge.compute_gRule`: S6, the *Compute* of an admitted run in global coordinates;
* `Safety.safety : SafetyStmt bhagatProg`: S5, from the phase certificate
  (`PhaseCertificate.safety_cert`);
* `Progress.progress : ProgressStmt bhagatProg 65 64`: S2 (pivots), S3 (placing), S4 (expansion),
  S7 (final semicircle) and S8 (the epochs).

Fidelity (coordinator rulings of 11 and 23 Dec 2026):
* (a) contact at arrival is a collision in the model (`.touchAtRest`), not in the source: the
  Lean statement asks for more;
* (b) sight uses closed discs including endpoint contact (`SeesFatBoundary`), stricter than the
  source's circumferences (p. 86): the Lean statement asks for more;
* (c) the model has no halt: the goal asks for complete sight once and for collision-freedom at
  all times.  The source's detection of completion and termination (§3.6) is NOT FORMALISED;
* (d) `bhagatProg` is a repaired version of the algorithm, not a transcription: the deviations
  (i)-(xv) are listed in `Program.lean`.  `bhagat_solver` says that some program exists, not that
  the algorithm as printed is correct.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Thm 1, Lemma 3.17 p. 93 (safety and O(n) rounds) | `bhagat_solver` | PROVED, in the reading (a)-(d) |
| [Bhagat2024Fat] §3.6, detection of completion and termination | none | NOT FORMALISED |

No `sorry` in the import chain.  Import closure over 60 files: waived on 22 Dec 2026.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Algorithm

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts

/-- **[Bhagat2024Fat] Theorem 1 at the variant's axes, per run**: the algorithm of §3 is safe
under `.touchAtRest` and reaches mutual visibility within `A k + B` epochs. -/
theorem bhagat_solver :
    ∃ (p : PlaneUniformProgram axes_fat) (A B : ℕ), SafetyStmt p ∧ ProgressStmt p A B := by
  exact ⟨Program.bhagatProg, 65, 64, Safety.safety, Progress.progress⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Algorithm
