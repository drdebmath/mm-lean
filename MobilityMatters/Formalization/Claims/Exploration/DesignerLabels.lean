module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `designer_labels` of the family `exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Exploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration
-- The survey's problem `exploration`: Graph exploration by a single agent
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section designer_labels
-- Variant "Node labels chosen by the designer".

/-- The variant's assumptions, as the survey records them: advice = labels, direction = undirected, dynamics = static, termination = stop. -/
def assumptions_designer_labels : Assumptions :=
  [("advice", "labels"), ("direction", "undirected"), ("dynamics", "static"), ("termination", "stop")]

-- **Survey result [Cohen2008Label]** (role "best"), on the variant "Node labels chosen by the designer", under the assumptions advice = labels, direction = undirected, dynamics = static, termination = stop: - agents, memory O(1), time O(m).  Conditions the survey records for this result: labels of 2 bits (3 values), computed in linear time.  Introductory and current best (Theorem 2.1): fewer than 25 states, at most $20m$ edge traversals, stops at a node chosen by the designer. Labelling while exploring gives $O(Dm)$.
-- Not stated (hub task 232, ruling of 19 Nov 2026): the variant has no model.  The graph-agent
-- engine gives no advice, so the designer's node labels would not be seen (scripts/generate_models.py
-- l. 205-206, ("advice", "labels")); [Cohen2008Label] (TALG, papers/Cohen2008Label.pdf) lets the
-- transition function read the label of the current node, (s', i') = f(s, i, d, l), with the port
-- numbering given as part of the input.  Restated after an advice = labels engine reading.
-- In content the row matches [Cohen2008Label] Thm 2.1 ("less than 25 states", "at most 20m" edge
-- traversals, "terminating at the root").

-- **Survey result [Cohen2008Label]** (role "other"), on the variant "Node labels chosen by the designer", under the assumptions advice = labels, direction = undirected, dynamics = static, termination = stop: - agents, memory O(\\log\\Delta), time O(\\Delta^{10}m).  Conditions the survey records for this result: labels of 1 bit.  Theorem 3.1.
-- Not stated (hub task 232, ruling of 19 Nov 2026): the variant has no model.  The graph-agent
-- engine gives no advice, so the designer's node labels would not be seen (scripts/generate_models.py
-- l. 205-206, ("advice", "labels")); [Cohen2008Label] (TALG, papers/Cohen2008Label.pdf) lets the
-- transition function read the label of the current node, (s', i') = f(s, i, d, l), with the port
-- numbering given as part of the input.  Restated after an advice = labels engine reading.
-- [Cohen2008Label] Thm 3.1: "For any integer Δ ... O(log Δ) bits ... O(Δ^10 m)": one robot per Δ.
-- When restated, the row needs a robot per Δ and must read the maximum degree Δ, not the
-- adversary's bound D (engine finding D-vs-Delta: `M.degree w = w.D`).

-- **Survey optimality**: the measure `memory` of the variant "Node labels chosen by the designer" is tight.  Constant memory.
-- Not stated (hub task 232, ruling of 19 Nov 2026): the variant has no model.  The graph-agent
-- engine gives no advice, so the designer's node labels would not be seen (scripts/generate_models.py
-- l. 205-206, ("advice", "labels")); [Cohen2008Label] (TALG, papers/Cohen2008Label.pdf) lets the
-- transition function read the label of the current node, (s', i') = f(s, i, d, l), with the port
-- numbering given as part of the input.  Restated after an advice = labels engine reading.
-- The optimality is the statement of result 0 ([Cohen2008Label] Thm 2.1); constant memory cannot be
-- improved asymptotically.

-- **Survey optimality**: the measure `time` of the variant "Node labels chosen by the designer" is unknown.  Only the trivial $\\Omega(n)$ is known against $O(m)$.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end designer_labels

end exploration

end Claims
