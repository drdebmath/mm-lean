module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `directed_pebble` of the family `exploration`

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

section directed_pebble
-- Variant "Directed graphs, one pebble".

/-- The variant's assumptions, as the survey records them: direction = directed, dynamics = static, markers = one-pebble, termination = stop. -/
def assumptions_directed_pebble : Assumptions :=
  [("direction", "directed"), ("dynamics", "static"), ("markers", "one-pebble"), ("termination", "stop")]

-- **Survey result [Fraigniaud2004Digraphs]** (role "best"), on the variant "Directed graphs, one pebble", under the assumptions direction = directed, dynamics = static, markers = one-pebble, termination = stop: - agents, memory O(n\\Delta_{out}\\log n), time \\text{exponential}.  Introductory and current best (Algorithm Test-all-maps, Theorem 2). The agent needs no knowledge of $n$: it tries $n = 1, 2, \\dots$ and every map of order $n$ in turn, checking each with its pebble, so the time is exponential in the worst case. With whiteboards instead of a pebble, constant agent memory and $O(\\log\\Delta_{out})$ bits per node suffice.
-- Not stated (hub task 233, ruling of 20 Nov 2026): the variant has no model.  The graph-agent
-- engine has no pebble (scripts/generate_models.py l. 201-202, ("markers", "one-pebble")), and
-- it reads digraphs as bidirected (engine finding GA-bidirected; see the directed-labelled rows),
-- giving the entry port, whereas the robot of [Fraigniaud2004Digraphs] reads only the out-degree
-- and the pebble: "There is no access to the input port number" (p. 5).  Thm 2 p. 7: Test-all-maps,
-- one pebble, O(n d log n) bits (d = maximum out-degree).  Restated after the directed exploration
-- builder with a pebble slot (planned hub task 393).

-- **Survey lower bound [Fraigniaud2004Digraphs]** on the measure `memory`: at least \\Omega(n\\log\\Delta_{out}).  Bottleneck: no backtracking.  
-- The precondition: strongly connected digraphs, maximum out-degree $\\Delta_{out}$; the agent is a deterministic finite automaton.
-- The precondition: a combination lock (Definition 1): nodes $u_0, \\dots, u_{n-1}$, all of out-degree $\\Delta_{out}$; each $u_i$ with $i < n-1$ has one arc to $u_{i+1}$ and its other arcs to $u_0$, and every arc of $u_{n-1}$ leads to $u_0$.
-- The precondition: proved for perpetual exploration (Theorem 1), so it holds for exploration with stop.
-- The precondition: holds even with up to $n$ pebbles when $\\Delta_{out} > 2$, and with up to $n/2$ pebbles when $\\Delta_{out} = 2$.
-- The bound \\Omega(n\\log\\Delta_{out}) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `memory` of the variant "Directed graphs, one pebble" is gap.  Factor $\\Delta_{out}\\log n/\\log\\Delta_{out}$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Directed graphs, one pebble" is unknown.  The one-pebble algorithm takes exponential time; there is no lower bound on time beyond the trivial one.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close $\\Omega(n\\log\\Delta_{out})$ versus $O(n\\Delta_{out}\\log n)$ bits for exploring digraphs with one pebble.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Determine the trade-off between time and memory: polynomial-time exploration with stop is known only with $O(n^2\\Delta_{out}\\log n)$ bits and $O(\\log\\log n)$ pebbles, far from the $\\Omega(n\\log\\Delta_{out})$ lower bound (Section 5 of [Fraigniaud2004Digraphs]).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end directed_pebble

end exploration

end Claims
