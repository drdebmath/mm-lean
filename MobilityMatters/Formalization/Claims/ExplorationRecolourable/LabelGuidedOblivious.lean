module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `label_guided_oblivious` of the family `exploration-recolourable`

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

section label_guided_oblivious
-- Variant "Label-guided, oblivious agent".

/-- The variant's assumptions, as the survey records them: colouring = designer, direction = undirected, dynamics = static, memory = oblivious, ports = inport, recolouring = fixed, termination = perpetual, view = own. -/
def assumptions_label_guided_oblivious : Assumptions :=
  [("colouring", "designer"), ("direction", "undirected"), ("dynamics", "static"), ("memory", "oblivious"), ("ports", "inport"), ("recolouring", "fixed"), ("termination", "perpetual"), ("view", "own")]

/-- **Survey lower bound [Cohen2008Label]** on the measure `colours`: at least \\lfloor\\log\\Delta\\rfloor-1.  Bottleneck: port addressing.   -/
-- The precondition: for every $\\Delta > 4$ and every one-state agent with at most $\\lfloor\\log\\Delta\\rfloor - 2$ colours there is a simple graph of maximum degree $\\Delta$ it does not explore (Theorem 4.5).
-- The precondition: with self-loops allowed the bound rises to $\\Delta/2$ colours (Theorem 4.2).
-- The precondition: star-like graphs whose central node is entered and left by ports the agent's colour functions cannot cover; applies to visiting all nodes, so to every termination requirement.
-- [Cohen2008Label] Theorem 4.5, p. 127: for every d > 4 and every one-state robot with at most
-- ⌊log d⌋ - 2 colours there is a simple graph of maximum degree d that it does not explore.
-- The per-instance shape is false: one instance alone may need fewer colours
-- (`lb_Cohen2008Label_label_guided_oblivious_0_false`).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 6815).
def obligation_lb_Cohen2008Label_label_guided_oblivious_0 (M : Model) (hassumptions : M.assumptions = assumptions_label_guided_oblivious) : Prop :=
  ∀ d : ℕ, 4 < d → QuestionOnT M (fun w => M.degree w = d) Bound.finite (Bound.atMost (fun _ => Nat.log2 d - 2)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `colours` of the variant "Label-guided, oblivious agent" is unknown.  No algorithm is catalogued for an oblivious agent with designer colours.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `memory` of the variant "Label-guided, oblivious agent" is tight.  Zero bits.
-- Not stated.  The survey lists no algorithm for the variant, so "zero bits" is the assumption
-- of an oblivious agent and not a result.  The earlier row asked for one algorithm that explores
-- every graph; by [Cohen2008Label] Theorem 4.5 no fixed finite palette does, and its negation is
-- proved (`optimal_memory_label_guided_oblivious_false`,
-- `Survey/ExplorationRecolourable/LabelGuidedOblivious.lean`).

-- **Survey optimality**: the measure `time` of the variant "Label-guided, oblivious agent" is unknown.  No algorithm catalogued.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: How many designer colours does an oblivious agent need to explore all graphs of maximum degree $\\Delta$ [Cohen2008Label]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end label_guided_oblivious

end exploration_recolourable

end Claims
