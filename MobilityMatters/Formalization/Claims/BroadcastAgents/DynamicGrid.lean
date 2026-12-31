module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_grid` of the family `broadcast-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BroadcastAgents.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace broadcast_agents
-- The survey's problem `broadcast-agents`: Broadcast by agents in dynamic graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section dynamic_grid
-- Variant "Dynamic grids".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = 1-interval, ids = unique, initial = dispersed, timing = sync, topology = grid. -/
def assumptions_dynamic_grid : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "1-interval"), ("ids", "unique"), ("initial", "dispersed"), ("timing", "sync"), ("topology", "grid")]

/-- **Survey result [Das2026Broadcast]** (role "best"), on the variant "Dynamic grids", under the assumptions communication = local, direction = undirected, dynamics = 1-interval, ids = unique, initial = dispersed, timing = sync, topology = grid: n-3 agents, memory -, time -.  Grids are bipartite, so the bipartite bound applies (Lemma 6.2 with Observation 3.3); on a $2 \\times b$ grid $b + 1$ agents suffice (Theorem 5.2). Introductory and current best. -/
def obligation_Das2026Broadcast_dynamic_grid_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_grid) : Prop :=
  ClaimT M (Bound.atLeast (fun w => (M.size w - 3))) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Das2026Broadcast]** on the measure `agents`: at least (\\sqrt n-1)^2+1.  Bottleneck: adversarial edge changes.  Lemma 5.5 and Theorem 5.3: fewer than $(a - 1)(b - 1)$ ignorant agents cannot solve broadcast; on a $2 \\times b$ grid, $b$ agents (Theorem 5.1). -/
-- The precondition: an $a \\times b$ grid with $a, b \\ge 2$ needs $(a - 1)(b - 1) + 1$ agents; the square grid is the case $a = b = \\sqrt n$.
-- The precondition: the adversary puts the source agent in the two bottom rows with too few ignorant agents, $b - 1$ ignorant agents on every other row, and opens an edge between the two parts only at an empty node (Lemmas 5.4–5.5).
-- Reviewed (6 Nov 2026, `BROADCAST_WORST_CASE` of `scripts/formalize.py`): the
-- bound is the **worst case over the graphs with `n` nodes**, the adversary
-- choosing the graph and the start (Lemmas 5.4-5.5 and Theorem 5.3: the square grid, the source agent in the two bottom rows and `b - 1` ignorant agents on every other row).
-- Read on every instance it was false: the generated per-instance statement
-- dropped the graph and start classes of the source's argument.  Stated
-- team by team (`NeedsAgentsWorst`): at sizes as large as one likes, every
-- team below the bound has an admitted instance that defeats every program.
def obligation_lb_Das2026Broadcast_dynamic_grid_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_grid) : Prop :=
  NeedsAgentsWorst M (fun w => (((Nat.sqrt (M.size w) - 1) ^ 2) + 1))

-- **Survey optimality**: the measure `agents` of the variant "Dynamic grids" is tight.  $\\Theta(n)$ both; the difference is $2\\sqrt n - 5$ agents on the square grid, and one agent on a $2 \\times b$ grid.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Dynamic grids" is unknown.  Not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap between $(\\sqrt n - 1)^2 + 1$ and $n - 3$ agents on the $\\sqrt n \\times \\sqrt n$ grid [Das2026Broadcast].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end dynamic_grid

end broadcast_agents

end Claims
