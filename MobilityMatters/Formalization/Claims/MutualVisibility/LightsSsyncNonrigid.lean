module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `lights_ssync_nonrigid` of the family `mutual-visibility`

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

section lights_ssync_nonrigid
-- Variant "Lights, SSYNC, non-rigid".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = lights, scheduler = ssync, visibility = unlimited. -/
def assumptions_lights_ssync_nonrigid : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "lights"), ("scheduler", "ssync"), ("visibility", "unlimited")]

/-- **Survey result [DiLuna2017Mutual]** (role "introductory"), on the variant "Lights, SSYNC, non-rigid", under the assumptions body = point, faults = none, memory = lights, scheduler = ssync, visibility = unlimited: - agents, 3 colours, memory -, time \\text{finite}.  Introductory (Theorem 1.2): 3 colours; 2 colours if $\\delta$ or $n$ is known. -/
def obligation_DiLuna2017Mutual_lights_ssync_nonrigid_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_ssync_nonrigid) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey result [Sharma2015Optimal]** (role "best"), on the variant "Lights, SSYNC, non-rigid", under the assumptions body = point, faults = none, memory = lights, scheduler = ssync, visibility = unlimited: - agents, 2 colours, memory -, time \\text{finite}.  Current best (Theorem 6, part of Theorem 3(a)): 2 colours without knowing $\\delta$ or $n$, collision-free. Many proofs are omitted in this conference version. -/
def obligation_Sharma2015Optimal_lights_ssync_nonrigid_1 (M : Model) (hassumptions : M.assumptions = assumptions_lights_ssync_nonrigid) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

-- **Survey lower bound [DiLuna2017Mutual]** on the measure `colours`: at least 2.  Bottleneck: memory.  
-- NOT STATED (hub task 294 C-a, ruling of 25 Nov 2026; engine finding PE-weak-termination,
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

/-- **Survey optimality**: the measure `colours` of the variant "Lights, SSYNC, non-rigid" is tight.  Exactly 2 colours [Sharma2015Optimal]. -/
-- The colour lower bound the tightness would read (`obligation_lb_DiLuna2017Mutual_lights_ssync_nonrigid_0`) is NOT STATED
-- (`RESULT_NOT_STATED`), so only the upper half is stated: some program
-- with at most 2 colours meets the goal in every instance it admits.
-- **One half only** (repair 6, `TightnessLedger.json`): the upper half of the
-- tightness is stated, under the name `obligation_optimal_colours_lights_ssync_nonrigid_upper`; the lower half is NOT STATED: the one-colour lower bound ([DiLuna2017Mutual] Section 7, p. 55; [Sharma2015Optimal] Theorem 1, p. 197) needs irrevocable termination, and the round model reads weak termination (`StoppedFrom`), under which [DiLuna2017Mutual] fn. 1, p. 55, calls the question open (hub task 294 C-a, finding PE-weak-termination); restated after engine task #1405.
-- The survey's "tight" is therefore not a proposition of this file.
def obligation_optimal_colours_lights_ssync_nonrigid_upper (M : Model) (hassumptions : M.assumptions = assumptions_lights_ssync_nonrigid) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

-- **Survey optimality**: the measure `time` of the variant "Lights, SSYNC, non-rigid" is unknown.  Not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end lights_ssync_nonrigid

end mutual_visibility

end Claims
