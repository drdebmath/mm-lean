module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fsta_ssync` of the family `mutual-visibility`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MutualVisibility.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace mutual_visibility
-- The survey's problem `mutual-visibility`: Mutual visibility
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section fsta_ssync
-- Variant "Finite state, SSYNC, non-rigid".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = fsta, scheduler = ssync, visibility = unlimited. -/
def assumptions_fsta_ssync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "fsta"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [Bhagat2019Visibility]** (role "best"), on the variant "Finite state, SSYNC, non-rigid", under the assumptions body = point, faults = none, memory = fsta, scheduler = ssync, visibility = unlimited: - agents, 2 colours, memory -, time \\text{finite}.  Introductory and current best (Theorem 1): two internal states (one bit), collision-free, without chirality or knowledge of $n$ or $\\delta$; the robots terminate. The colours column counts internal states here. -/
def obligation_Bhagat2019Visibility_fsta_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_fsta_ssync) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

-- **Survey lower bound [DiLuna2017Mutual]** on the measure `colours`: at least 2.  Bottleneck: memory.  
-- NOT STATED (hub task 291 C2, ruling of 25 Nov 2026, review contract-291.md finding 5;
-- engine finding PE-weak-termination, as hub tasks 293 F1 and 294): a robot with one
-- internal state is oblivious, and [DiLuna2017Mutual] Section 7, p. 55, shows that oblivious
-- robots fail when they must terminate, "(recall that the termination operation cannot be
-- undone)".  Footnote 1, p. 55: "if robots are only required to remain still forever after
-- they have all become mutually visible (as opposed to terminating their execution), then this
-- argument is no longer valid".  The round runs of the plane engine have no halt
-- (`terminate` is read in the event runs only, `Assemble/Plane/Core.lean`), and the goal
-- `.terminating` reads `StoppedFrom` (`Survey/MutualVisibility/Goal.lean`), so the generated
-- proposition (no one-state program stands still for ever in mutual visibility, uniformly
-- over the teams) is the question the source calls open, not its bound.  Restated over the
-- round-based halt of engine task #1405.

/-- **Survey optimality**: the measure `colours` of the variant "Finite state, SSYNC, non-rigid" is tight.  Exactly 2 states. -/
-- The colour lower bound the tightness would read (`obligation_lb_DiLuna2017Mutual_fsta_ssync_0`) is NOT STATED
-- (`RESULT_NOT_STATED`), so only the upper half is stated: some program
-- with at most 2 colours meets the goal in every instance it admits.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_colours_fsta_ssync_upper`; the lower half is NOT STATED: the one-state lower bound ([DiLuna2017Mutual] Section 7, p. 55, for oblivious robots) needs irrevocable termination, and the round model reads weak termination (`StoppedFrom`), under which [DiLuna2017Mutual] fn. 1, p. 55, calls the question open (hub task 291 C2, finding PE-weak-termination); restated after engine task #1405.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_colours_fsta_ssync_upper (M : Model) (hassumptions : M.assumptions = assumptions_fsta_ssync) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

-- **Survey optimality**: the measure `time` of the variant "Finite state, SSYNC, non-rigid" is unknown.  Not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Solve mutual visibility with finite-state robots under ASYNC [Bhagat2019Visibility].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end fsta_ssync

end mutual_visibility

end Claims
