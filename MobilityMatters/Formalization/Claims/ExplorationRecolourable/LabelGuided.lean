module

public import MobilityMatters.Formalization.Framework.Omega
public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `label_guided` of the family `exploration-recolourable`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ExplorationRecolourable.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration_recolourable
-- The survey's problem `exploration-recolourable`: Exploration of recolourable graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section label_guided
-- Variant "Label-guided: colours fixed by a designer".

/-- The variant's assumptions, as the survey records them: colouring = designer, direction = undirected, dynamics = static, memory = finite, ports = inport, recolouring = fixed, termination = stop, view = own. -/
def assumptions_label_guided : Assumptions :=
  [("colouring", "designer"), ("direction", "undirected"), ("dynamics", "static"), ("memory", "finite"), ("ports", "inport"), ("recolouring", "fixed"), ("termination", "stop"), ("view", "own")]

/-- **Survey result [Cohen2008Label]** (role "best"), on the variant "Label-guided: colours fixed by a designer", under the assumptions colouring = designer, direction = undirected, dynamics = static, memory = finite, ports = inport, recolouring = fixed, termination = stop, view = own: - agents, 3 colours, memory O(1), time O(m).  Conditions the survey records for this result: fewer than 25 states; labels computed in linear time: colour = depth mod 3 from a root.  Introductory and current best (Theorem 2.1): at most $20m$ moves. With 1-bit (two-colour) labels, $O(\\log\\Delta)$ bits of memory and $O(\\Delta^{O(1)}m)$ moves (Theorem 3.1). -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Cohen2008Label_label_guided_0 (M : Model) (hassumptions : M.assumptions = assumptions_label_guided) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.bigO (fun w => M.edges w))

/-- **Survey lower bound [Cohen2008Label]** on the measure `colours`: at least 2.  Bottleneck: trap graphs.   -/
-- The precondition: with one colour the labels carry nothing, and no finite automaton explores all graphs [Fraigniaud2005Automaton] (Section 5 of [Cohen2008Label]).
-- The precondition: holds even for bounded-degree graphs.
-- [Cohen2008Label] Section 1.3, p. 114, and Section 5: with one colour the labels carry
-- nothing, and no finite automaton explores all graphs.  Read uniformly: no robot of constant
-- memory with one colour explores every graph.
-- The per-instance shape is false: one instance alone may need fewer colours
-- (`lb_colours_false`, `Survey/ExplorationRecolourable/LabelGuided.lean`).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 6797).
def obligation_lb_Cohen2008Label_label_guided_0 (M : Model) (hassumptions : M.assumptions = assumptions_label_guided) : Prop :=
  QuestionT M Bound.finite (Bound.atMost (fun _ => 1)) (Bound.bigO (fun w => 1)) Bound.finite

/-- **Survey lower bound [Bojko2022Dual]** on the measure `time`: at least \\Omega(n).  Bottleneck: every node visited.   -/
-- The precondition: trivial: any agent must visit all $n$ nodes (stated for trees in [Bojko2022Dual]).
def obligation_lb_Bojko2022Dual_label_guided_1 (M : Model) (hassumptions : M.assumptions = assumptions_label_guided) : Prop :=
  NeedsOmegaTime M (fun w => M.size w)

/-- **Survey optimality**: the measure `colours` of the variant "Label-guided: colours fixed by a designer" is tight.  Constant: 2 versus 3; whether two colours suffice for arbitrary graphs is open [Cohen2008Label]. -/
-- The survey records "2 versus 3": three colours suffice for a robot of constant
-- memory and one colour does not; whether two suffice on arbitrary graphs is open
-- ([Cohen2008Label], Section 5, p. 18).  Upper half: [Cohen2008Label], Theorem 2.1,
-- p. 4 (fewer than 25 states, at most 20m moves).  Lower half: [Cohen2008Label],
-- Section 5, p. 18 ("there is no 0-bit exploration-labeling scheme, even for bounded
-- degree graphs": with one colour the labels carry nothing, and no finite automaton
-- explores all graphs, [Fraigniaud2005Automaton]), stated uniformly for the robots
-- of constant memory: none with one colour meets the goal on every instance.
-- The statement is the conjunction of: `obligation_Cohen2008Label_label_guided_0`, the uniform lower half written here.
def obligation_optimal_colours_label_guided (M : Model) (hassumptions : M.assumptions = assumptions_label_guided) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.bigO (fun w => M.edges w)) ∧ QuestionT M Bound.finite (Bound.atMost (fun _ => 1)) (Bound.bigO (fun w => 1)) Bound.finite

/-- **Survey optimality**: the measure `memory` of the variant "Label-guided: colours fixed by a designer" is tight.  Constant. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_optimal_memory_label_guided (M : Model) (hassumptions : M.assumptions = assumptions_label_guided) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 3)) (Bound.bigO (fun w => 1)) (Bound.bigO (fun w => M.edges w))

-- **Survey optimality**: the measure `time` of the variant "Label-guided: colours fixed by a designer" is unknown.  Only the trivial $\\Omega(n)$ against $O(m)$.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is there a 1-bit (two-colour) labeling with which a finite automaton explores every graph [Cohen2008Label]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end label_guided

end exploration_recolourable

end Claims
