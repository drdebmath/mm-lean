module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `lights` of the family `mutual-visibility`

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

section lights
-- Variant "Lights, SSYNC, rigid".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = lights, movement = rigid, scheduler = ssync, visibility = unlimited. -/
def assumptions_lights : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "lights"), ("movement", "rigid"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [DiLuna2017Mutual]** (role "best"), on the variant "Lights, SSYNC, rigid", under the assumptions body = point, faults = none, memory = lights, movement = rigid, scheduler = ssync, visibility = unlimited: - agents, 2 colours, memory -, time \\text{finite}.  Introductory and current best (Theorem 1.1(b)); first announced at SSS 2014 [DiLuna2014Robots]. With $n$ known, oblivious robots (no colours) suffice. -/
def obligation_DiLuna2017Mutual_lights_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey result [Sharma2016Complete]** (role "other"), on the variant "Lights, SSYNC, rigid", under the assumptions body = point, faults = none, memory = lights, movement = rigid, scheduler = ssync, visibility = unlimited: - agents, 12 colours, memory -, time O(1).  $O(1)$ time with 12 colours in SSYNC with rigid moves, as reported by [Sharma2017Logarithmic] (Table I) and [Poudel2021FaultTolerant]; the paper itself is not available locally and was not read. -/
def obligation_Sharma2016Complete_lights_1 (M : Model) (hassumptions : M.assumptions = assumptions_lights) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 12)) (Bound.finite) (Bound.bigO (fun w => 1))

-- **Survey lower bound [DiLuna2017Mutual]** on the measure `colours`: at least 2.  Bottleneck: memory.  
-- NOT STATED (hub task 292 row 3, ruling of 25 Nov 2026; engine finding PE-weak-termination,
-- as hub task 293 F1): the model reads weak termination.  [DiLuna2017Mutual] Section 7,
-- p. 55: one colour fails because a robot cannot distinguish a start in which it does not
-- see every robot from one in which it is safe to terminate, "(recall that the termination
-- operation cannot be undone)".  Footnote 1, p. 55: "if robots are only required to remain
-- still forever after they have all become mutually visible (as opposed to terminating their
-- execution), then this argument is no longer valid".  [Sharma2015Optimal] Theorem 1, p. 197,
-- repeats the bound citing [DiLuna2017Mutual].  The round runs of the plane engine have no
-- halt (`terminate` is read in the event runs only, `Assemble/Plane/Core.lean`), and the goal
-- `.terminating` reads `StoppedFrom` (`Survey/MutualVisibility/Goal.lean`), so the generated
-- proposition (no one-colour program stands still for ever in mutual visibility, uniformly
-- over the teams) is the question the source calls open, not its bound.  Restated over the
-- round-based halt of engine task #1405.

/-- **Survey optimality**: the measure `colours` of the variant "Lights, SSYNC, rigid" is tight.  Exactly 2 colours. -/
-- The colour lower bound the tightness would read (`obligation_lb_DiLuna2017Mutual_lights_0`) is NOT STATED
-- (`RESULT_NOT_STATED`), so only the upper half is stated: some program
-- with at most 2 colours meets the goal in every instance it admits.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_colours_lights_upper`; the lower half is NOT STATED: the one-colour lower bound ([DiLuna2017Mutual] Section 7, p. 55; [Sharma2015Optimal] Theorem 1, p. 197) needs irrevocable termination, and the round model reads weak termination (`StoppedFrom`), under which [DiLuna2017Mutual] fn. 1, p. 55, calls the question open (hub task 292 row 4, finding PE-weak-termination); restated after engine task #1405.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_colours_lights_upper (M : Model) (hassumptions : M.assumptions = assumptions_lights) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `time` of the variant "Lights, SSYNC, rigid" is tight.  $O(1)$ rounds with 12 colours [Sharma2016Complete]. -/
-- The O(1) result in this note uses 12 colours, not the two-colour result.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_time_lights_upper`; the lower half is NOT STATED: the survey records no lower bound on the measure `time` that the model can state.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_time_lights_upper (M : Model) (hassumptions : M.assumptions = assumptions_lights) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 12)) (Bound.finite) (Bound.bigO (fun w => 1))

end lights

end mutual_visibility

end Claims
