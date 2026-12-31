module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_lights_crash` of the family `gathering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Gathering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering
-- The survey's problem `gathering`: Gathering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section two_lights_crash
-- Variant "Rendezvous, full lights, a crash, SSYNC".

/-- The variant's assumptions, as the survey records them: body = point, faults = crash, frames = compass, memory = lights, movement = rigid, opacity = transparent, scheduler = ssync, team = two, visibility = unlimited. -/
def assumptions_two_lights_crash : Assumptions :=
  [("body", "point"), ("faults", "crash"), ("frames", "compass"), ("memory", "lights"), ("movement", "rigid"), ("opacity", "transparent"), ("scheduler", "ssync"), ("team", "two"), ("visibility", "unlimited")]

/-- **Survey lower bound [Bramas2023Indulgent]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable crashes.   -/
-- The precondition: Theorem 1: SSYNC.
-- The precondition: holds with full lights of infinitely many colours, rigid moves and a common coordinate system.
-- The precondition: indulgent goal: meet at the faulty robot's position.
-- Reviewed result-specific claim scope: only admitted instances with team = 2 are in scope;
-- the scope is fixed by `SCOPED_QUESTION` in `scripts/formalize.py`, not supplied by the program.
-- This is a scoped form of the same survey impossibility, not a new independent result.
-- The team class is the exact team of the source, in the agent slot.
def obligation_lb_Bramas2023Indulgent_two_lights_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_lights_crash) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 2) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Rendezvous, full lights, a crash, SSYNC" is impossible.  Unsolvable for any number of colours. -/
-- Reviewed result-specific claim scope: only admitted instances with team = 2 are in scope;
-- the scope is fixed by `SCOPED_QUESTION` in `scripts/formalize.py`, not supplied by the program.
-- This is a scoped form of the same survey impossibility, not a new independent result.
-- The team class is the exact team of the source, in the agent slot.
def obligation_optimal_colours_two_lights_crash (M : Model) (hassumptions : M.assumptions = assumptions_two_lights_crash) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 2) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Rendezvous, full lights, a crash, SSYNC" is impossible.  Unsolvable. -/
-- Reviewed result-specific claim scope: only admitted instances with team = 2 are in scope;
-- the scope is fixed by `SCOPED_QUESTION` in `scripts/formalize.py`, not supplied by the program.
-- This is a scoped form of the same survey impossibility, not a new independent result.
-- The team class is the exact team of the source, in the agent slot.
def obligation_optimal_time_two_lights_crash (M : Model) (hassumptions : M.assumptions = assumptions_two_lights_crash) : Prop :=
  QuestionOnT M (fun _ => True) (Bound.exact 2) Bound.finite Bound.finite Bound.finite

end two_lights_crash

end gathering

end Claims
