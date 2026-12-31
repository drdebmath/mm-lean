module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_lights` of the family `gathering`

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

section two_lights
-- Variant "Rendezvous, full lights (LUMI), ASYNC, non-rigid".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, memory = lights, opacity = transparent, team = two, visibility = unlimited. -/
def assumptions_two_lights : Assumptions :=
  [("body", "point"), ("faults", "none"), ("memory", "lights"), ("opacity", "transparent"), ("team", "two"), ("visibility", "unlimited")]

/-- **Survey result [Das2016Lights]** (role "introductory"), on the variant "Rendezvous, full lights (LUMI), ASYNC, non-rigid", under the assumptions body = point, faults = none, memory = lights, opacity = transparent, team = two, visibility = unlimited: - agents, 4 colours, memory -, time \\text{finite}.  Theorem 3.3; the authors call it self-stabilizing. -/
def obligation_Das2016Lights_two_lights_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_lights) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 4)) (Bound.finite) (Bound.finite)

/-- **Survey result [Viglietta2013Rendezvous]** (role "other"), on the variant "Rendezvous, full lights (LUMI), ASYNC, non-rigid", under the assumptions body = point, faults = none, memory = lights, opacity = transparent, team = two, visibility = unlimited: - agents, 3 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: class L: the destination is a point on the segment to the other robot and depends only on the colours.  Theorem 2.7: self-stabilizing, colours only; 3 colours are optimal among such algorithms (Theorems 4.10 and 4.11). -/
def obligation_Viglietta2013Rendezvous_two_lights_1 (M : Model) (hassumptions : M.assumptions = assumptions_two_lights) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey result [Heriban2018Optimally]** (role "best"), on the variant "Rendezvous, full lights (LUMI), ASYNC, non-rigid", under the assumptions body = point, faults = none, memory = lights, opacity = transparent, team = two, visibility = unlimited: - agents, 2 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: a robot can tell whether the other robot is at its position.  Theorem 1: self-stabilizing; a robot only tests whether the other robot is at its own position. -/
def obligation_Heriban2018Optimally_two_lights_2 (M : Model) (hassumptions : M.assumptions = assumptions_two_lights) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Viglietta2013Rendezvous]** on the measure `colours`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: Proposition 1.1: one colour is an oblivious robot, which cannot meet in SSYNC already with rigid moves (Suzuki and Yamashita).
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant.
-- The survey's record: bound "2"; preconditions "Proposition 1.1: one colour is an oblivious robot, which cannot meet in SSYNC already with rigid moves (Suzuki and Yamashita)".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Viglietta2013Rendezvous_two_lights_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_lights) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Rendezvous, full lights (LUMI), ASYNC, non-rigid" is tight.  Exactly 2 colours. -/
def obligation_optimal_colours_two_lights (M : Model) (hassumptions : M.assumptions = assumptions_two_lights) : Prop :=
  ColourComplexityIsT M 2 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Rendezvous, full lights (LUMI), ASYNC, non-rigid" is unknown.  Time is not analysed; only solvability.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end two_lights

end gathering

end Claims
