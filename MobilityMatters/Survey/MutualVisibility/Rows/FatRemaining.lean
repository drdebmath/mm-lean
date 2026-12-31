module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Assemble
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Algorithm

@[expose] public section

/-!
# Mutual visibility, fat robots, ASYNC, rigid, one axis: the outstanding rows (hub task #924)

Source: [Bhagat2024Fat] Theorem 1 with Lemma 3.17 (p. 93 of the proceedings, p. 10 of the PDF):
n ≥ 3 fat robots (unit discs), ASYNC, rigid, one-axis agreement, lights, from any stationary start
in which discs may touch (§2 p. 86), reach mutual visibility with no collision in O(n) rounds with
O(1) colours.  Both rows are the same proposition `ClaimT model_fat (atLeast 3) (bigO 1) finite
(bigO size)` (the colour optimality's lower half is not stated), so one term proves both.

The earlier refutation `not_solves_w3` (three touching discs) is void since the engine change
445968cca (`ContactRule.separated` exempts the common start pair: a robot may leave a contact)
and has been removed.

Structure (Step 2 of the approved contract, coordinator ruling 11 Dec 2026): the rows follow from
three modules of `Rows/Fat/Bhagat2024Fat/`:
* `Stmts.epochs_exist` (hub #3393): epochs exist in admitted event runs of `model_fat`;
* `Assemble.row_of_stmts` (hub #3394): any program that is safe (`SafetyStmt`) and reaches
  mutual visibility in `A k + B` epochs (`ProgressStmt`) solves the row;
* `Algorithm.bhagat_solver` (hub #3395): `Program.bhagatProg` (21 colours) is such a program, with
  `A = 65` and `B = 64`.

**Model fidelity** (coordinator rulings of 11 and 23 Dec 2026):
* (a) contact at arrival counts as a collision in the model (`.touchAtRest`), not in the source:
  the Lean statement asks for more;
* (b) sight is the closed-disc boundary check (`SeesFatBoundary`): contact at an endpoint blocks,
  stricter than the source's circumferences (p. 86): the Lean statement asks for more;
* (c) the goal asks for complete sight at one time and for collision-freedom at all times.  The
  source's robots also detect completion and terminate (§3.6): NOT FORMALISED, so in this point the
  Lean statement asks for less than the source;
* (d) `bhagatProg` is a repaired version of the algorithm of [Bhagat2024Fat] §3, not a
  transcription: the deviations (i)-(xv) are listed in the docstring of `Program.lean`.  The rows
  assert that some program exists, so they do not say that the algorithm as printed is correct;
* (e) both rows are the same proposition; no colour lower bound is stated.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Thm 1, Lemma 3.17 p. 93 (row `obligation_Bhagat2024Fat_fat_0`) | `obligation_Bhagat2024Fat_fat_0` | PROVED, in the reading (a)-(d) |
| survey colour optimality Θ(1) (row `obligation_optimal_colours_fat`, same proposition) | `obligation_optimal_colours_fat` | PROVED (upper half; lower half NOT STATED) |
| [Bhagat2024Fat] §3.6, detection of completion and termination | none | NOT FORMALISED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Rows.FatRemaining

open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat

/-- **Row `obligation_Bhagat2024Fat_fat_0`** ([Bhagat2024Fat] Theorem 1 with Lemma 3.17 p. 93) at
the variant's model. -/
theorem obligation_Bhagat2024Fat_fat_0 :
    Claims.mutual_visibility.obligation_Bhagat2024Fat_fat_0_at_model := by
  obtain ⟨p, A, B, hS, hP⟩ := Algorithm.bhagat_solver
  exact Assemble.row_of_stmts p A B Stmts.epochs_exist hS hP

/-- **Row `obligation_optimal_colours_fat`** (the survey's `Θ(1)` colours; its lower half is not
stated, so it is the same proposition as row `obligation_Bhagat2024Fat_fat_0`). -/
theorem obligation_optimal_colours_fat :
    Claims.mutual_visibility.obligation_optimal_colours_fat_at_model :=
  obligation_Bhagat2024Fat_fat_0

end MobilityMatters.Survey.MutualVisibility.Rows.FatRemaining
