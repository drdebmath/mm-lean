module

public import MobilityMatters.Survey.Gathering.Bridge

@[expose] public section

/-!
# Gathering, variant `homonymous`: what the generated model can and cannot state

The row `obligation_lb_Asahiro2025MAS_homonymous_0` is the generated `Question` over
`(assemble axes_homonymous goal_homonymous)`, and it is discharged as generated (`Bridge.homonymous_question`,
re-exported as `Proofs.obligation_lb_Asahiro2025MAS_homonymous_0_discharged`).  The survey
gives the lower bound two preconditions:

1. "with one identifier (anonymous robots)": [Asahiro2025MAS], the lower half of
   Theorem 3 (the MAS of gathering is `2`);
2. "with one crash fault, for any number of identifiers": [Asahiro2025MAS], Theorem 10 (the
   problem *FGP*, gathering **all** robots, the crashed one included, is unsolvable).

**What the model states.**  The plane engine runs **one** program for all the robots: the
`ids` axis is recorded but not assembled (`Assemble/Plane.lean`, "the axes that are not
assembled yet").  The generator sets `ids := .homonymous 1`, and with one identifier the
robots are anonymous (`Plane.anonymous_iff_homonymous_one`), so the model states
precondition 1 exactly.

**What it cannot state** (`engine_ignores_ids`).  The impossibility holds in the engine for
**every** value of the `ids` axis, `.unique` included: the engine never reads the axis.  For
two identifiers the true problem is solvable -- two robots, one target function that stays
and one that moves towards the other occupied point, gather under SSYNC with non-rigid moves
-- so for `ℓ ≥ 2` the engine's impossibility is an artefact of the model's shape, not a
result.  Hence:

* precondition 2 needs crash faults (the variant records `faults = none`), the goal "every
  robot, crashed or not, at one point" (no generated gathering model has it: `crash` reads
  `CorrectGathers`, `two-lights-crash` reads `ReachesCrashed`), and several programs;
* the variant's positive result (row 9, `obligation_Asahiro2025MAS_homonymous_0`: two
  identifiers suffice) is false in `(assemble axes_homonymous goal_homonymous)` by the theorem above, for the same
  shape reason, and stays STATED ONLY.

The assembler fix: an algorithm of the plane model with `ids = homonymous ℓ` is a family of
`ℓ` programs, and an instance carries a surjective assignment of the programs to the robots,
chosen by the adversary ([Asahiro2025MAS], §1: "We call Φ an algorithm of R ... no matter
which assignment A that R takes").
-/

namespace MobilityMatters.Survey.Gathering.HomonymousScope

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.Bridge

/-- **The generated model is the anonymous case**: the axes of `homonymous` are the axes of
`no-multiplicity` with `ids := .homonymous 1`. -/
theorem axes_homonymous_eq : axes_homonymous = axesI (.homonymous 1) := rfl

/-- **The engine does not read the `ids` axis**: with the goal of the variant `homonymous`,
no algorithm of any team gathers from every admitted start, **whatever the value of the
`ids` axis** -- `.unique` and `.homonymous ℓ` for every `ℓ` included.  For `ℓ ≥ 2` this is
false of the survey's problem (see the module docstring), so it is a statement about the
shape of the model and not a result: it is why precondition 2 and row 9 need the assembler
fix, and why the discharge of row 10 is the anonymous case only. -/
theorem engine_ignores_ids (i : PlaneIds) :
    Question (Compose.compose (axesI i) goal_homonymous
      (SplitCheck.partsOf (axesI i) goal_homonymous)) Bound.finite Bound.finite Bound.finite
      Bound.finite :=
  ssync_question (ids := i) goal_homonymous rfl (fun k hk => by
    have : 2 ≤ k := hk
    omega)

end MobilityMatters.Survey.Gathering.HomonymousScope
