module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic` of the family `broadcast-agents`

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

section dynamic
-- Variant "Dynamic graph, any topology".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = 1-interval, ids = unique, initial = dispersed, timing = sync. -/
def assumptions_dynamic : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "1-interval"), ("ids", "unique"), ("initial", "dispersed"), ("timing", "sync")]

/-- **Survey result [Das2026Broadcast]** (role "best"), on the variant "Dynamic graph, any topology", under the assumptions communication = local, direction = undirected, dynamics = 1-interval, ids = unique, initial = dispersed, timing = sync: n-1 agents, memory -, time -.  Observation 3.4: with at most one empty node some source agent and ignorant agent are within two edges in every snapshot, so one meeting happens per round. Introductory and current best in the worst case. -/
def obligation_Das2026Broadcast_dynamic_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic) : Prop :=
  ClaimT M (Bound.atLeast (fun w => (M.size w - 1))) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Das2026Broadcast]** on the measure `agents`: at least n-1.  Bottleneck: adversarial edge changes.  Theorem 6.1 (their $k = n - 2$ ignorant agents is $k = n - 1$ agents here). -/
-- The precondition: the complete graph $K_n$.
-- The precondition: with at most $n - 2$ agents (their $n - 3$ ignorant agents) two nodes stay empty, and the adversary keeps open a spanning tree in which every ignorant agent is at least three edges from every source agent (Lemma 6.1).
-- Reviewed (6 Nov 2026, `BROADCAST_WORST_CASE` of `scripts/formalize.py`): the
-- bound is the **worst case over the graphs with `n` nodes**, the adversary
-- choosing the graph and the start (Theorem 6.1: `n - 1` in the worst case over graphs with `n` nodes, attained by `K_n`; a path is a static tree and two agents solve it).
-- Read on every instance it was false: the generated per-instance statement
-- dropped the graph and start classes of the source's argument.  Stated
-- team by team (`NeedsAgentsWorst`): at sizes as large as one likes, every
-- team below the bound has an admitted instance that defeats every program.
def obligation_lb_Das2026Broadcast_dynamic_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic) : Prop :=
  NeedsAgentsWorst M (fun w => (M.size w - 1))

-- **Survey lower bound [Moses2025Broadcast]** on the measure `agents`: at least \\min_v \\deg(v).  Bottleneck: adversarial edge changes.  Theorem 11: $\\min_v \\deg(v) - 2$ ignorant agents fail (their $\\delta$ is $\\min_v \\deg(v)$ here).
-- The precondition: a 3-vertex-connected graph.
-- The precondition: in every round the adversary connects the source agent's node to the rest only through a path of two empty nodes $u$, $r$ and a spanning tree of the graph without $u$ and the source agent's node, so every ignorant agent is at least three edges away.
-- The bound \\min_v \\deg(v) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey lower bound [Moses2025Broadcast]** on the measure `agents`: at least |B|.  Bottleneck: adversarial edge changes.  Theorem 12 and Corollary 13 (their $k \\le |B| - 2$ ignorant agents fail).
-- The precondition: $B$ a bond of pairwise disjoint edges (a minimal cut that is a matching).
-- The precondition: ignorant agents on one side, the source agent on the other; the adversary removes every edge of $B$ with an agent at an endpoint.
-- The bound |B| mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey lower bound [Moses2026Broadcasting]** on the measure `time`: at least \\lceil D/2 \\rceil.  Bottleneck: distance.  Lemma 22; Theorem 25 replaces $D$ by the largest distance between a node and a set of nodes holding the source agents.
-- The precondition: the adversary places a source agent and an ignorant agent at distance $D$.
-- The precondition: holds whenever the agents win.
-- The bound \\lceil D/2 \\rceil mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `agents` of the variant "Dynamic graph, any topology" is tight.  $n - 1$ in the worst case over graphs with $n$ nodes; for a given graph the least number lies between 2 and $n - 1$ and no characterisation is known.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Dynamic graph, any topology" is unknown.  No time bound is stated for general graphs.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Which graph property determines the least number of agents that solve broadcast on a graph $G$? Edge density, edge connectivity and the number of redundant edges do not [Moses2025Broadcast]; is there an analogue of dismantlability, which characterises cop-win graphs? [Moses2026Broadcasting]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: How many rounds do the agents need when they win, as a function of $n$ and $D$? Only lower bounds of order $D$ are known [Moses2026Broadcasting].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Can broadcast be solved with weaker agents than global visibility, for example agents that see only the source agent? [Das2026Broadcast]
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end dynamic

end broadcast_agents

end Claims
