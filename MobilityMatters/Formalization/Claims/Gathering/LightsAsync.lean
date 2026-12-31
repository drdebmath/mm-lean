module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `lights_async` of the family `gathering`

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

section lights_async
-- Variant "Gathering, full lights, ASYNC, no multiplicity detection".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = chirality, memory = lights, opacity = transparent, team = three-plus, visibility = unlimited. -/
def assumptions_lights_async : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "chirality"), ("memory", "lights"), ("opacity", "transparent"), ("team", "three-plus"), ("visibility", "unlimited")]

/-- **Survey result [Terai2023Gathering]** (role "introductory"), on the variant "Gathering, full lights, ASYNC, no multiplicity detection", under the assumptions body = point, faults = none, frames = chirality, memory = lights, opacity = transparent, team = three-plus, visibility = unlimited: - agents, 10 colours, memory -, time \\text{finite}.  Concluding remarks: the SSYNC algorithm through the $5c$-colour simulation of a $c$-colour algorithm [Das2016Lights]. -/
def obligation_Terai2023Gathering_lights_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 10)) (Bound.finite) (Bound.finite)

/-- **Survey result [Nakai2021Asynchronous]** (role "best"), on the variant "Gathering, full lights, ASYNC, no multiplicity detection", under the assumptions body = point, faults = none, frames = chirality, memory = lights, opacity = transparent, team = three-plus, visibility = unlimited: - agents, 3 colours, memory -, time \\text{finite}.  Theorem 6; 6 colours by a new $3c$-colour simulation (for a $c$-colour algorithm) of unfair SSYNC (Theorem 4). The authors conjecture that 3 is optimal. -/
def obligation_Nakai2021Asynchronous_lights_async_1 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Prencipe2007Impossibility]** on the measure `colours`: at least 2.  Bottleneck: indistinguishable multiplicities.   -/
-- The precondition: inherited: one colour is an oblivious robot.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 2` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant.
-- The survey's record: bound "2"; preconditions "inherited: one colour is an oblivious robot".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Prencipe2007Impossibility_lights_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Gathering, full lights, ASYNC, no multiplicity detection" is tight.  $\\Theta(1)$; the exact number is 2 or 3. -/
-- The survey records "2 or 3": 3 colours suffice and one does not; whether 2 suffice is open
-- ([Nakai2021Asynchronous], p. 32, conjecture that 3 are necessary).  Upper half:
-- [Nakai2021Asynchronous], Theorem 6, p. 32 (ASYNC, 3 colours, non-rigid, chirality; no time
-- bound).  Lower half: [Prencipe2007Impossibility], Theorem 2, p. 15 (no oblivious algorithm
-- gathers, n ≥ 2; one colour is an oblivious robot), uniform over the starts of the variant.
-- The statement is the conjunction of: `obligation_Nakai2021Asynchronous_lights_async_1`, `obligation_lb_Prencipe2007Impossibility_lights_async_0`.
def obligation_optimal_colours_lights_async (M : Model) (hassumptions : M.assumptions = assumptions_lights_async) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) ∧ QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Gathering, full lights, ASYNC, no multiplicity detection" is unknown.  Time is not analysed; only solvability.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Is 3 the minimum number of colours for ASYNC gathering with lights, and can chirality be dropped [Nakai2021Asynchronous]? -/
-- Reviewed (hub task 259, `OPEN_STATED` of `scripts/formalize.py`): [Nakai2021Asynchronous]
-- §5 p. 32 conjectures that three colours are necessary for ASYNC gathering with lights; Theorem 6
-- (p. 32) gives three colours with chirality.  The statement is that conjecture: the colour
-- complexity of the model is exactly 3.  The earlier statement `∃ c, ColourComplexityIsT M c` followed
-- from the proved <= 10 row.  The question's second half (can chirality be dropped) is NOT STATED:
-- it needs `frames = none`, another variant.
def open_lights_async_gathering_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async) : Prop :=
  ColourComplexityIsT M 3 Bound.finite

-- **Open question of the survey**: Self-stabilizing gathering of $n$ robots with lights [Heriban2018Optimally].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end lights_async

end gathering

end Claims
