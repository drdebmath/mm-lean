module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_hypercube` of the family `broadcast-agents`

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

section dynamic_hypercube
-- Variant "Dynamic hypercubes".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = 1-interval, ids = unique, initial = dispersed, timing = sync, topology = hypercube. -/
def assumptions_dynamic_hypercube : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "1-interval"), ("ids", "unique"), ("initial", "dispersed"), ("timing", "sync"), ("topology", "hypercube")]

/-- **Survey result [Das2026Broadcast]** (role "best"), on the variant "Dynamic hypercubes", under the assumptions communication = local, direction = undirected, dynamics = 1-interval, ids = unique, initial = dispersed, timing = sync, topology = hypercube: n-3 agents, memory -, time -.  Hypercubes are bipartite, so the bipartite bound applies (Lemma 6.2 with Observation 3.3); on $Q_3$ it gives 5 agents, which is tight (Theorem 6.5). Introductory and current best. -/
def obligation_Das2026Broadcast_dynamic_hypercube_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_hypercube) : Prop :=
  ClaimT M (Bound.atLeast (fun w => (M.size w - 3))) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Das2026Broadcast]** on the measure `agents`: at least n/2.  Bottleneck: adversarial edge changes.  Theorem 6.4 (their $n/2 - 1$ ignorant agents); on $Q_3$ Lemma 6.4 raises it to 5 agents. -/
-- The precondition: $Q_j$ with $j \\ge 3$.
-- The precondition: the adversary places all ignorant agents in the half of the hypercube opposite the source agent.
-- Reviewed (6 Nov 2026, `BROADCAST_WORST_CASE` of `scripts/formalize.py`): the
-- bound is the **worst case over the graphs with `n` nodes**, the adversary
-- choosing the graph and the start (Theorem 6.4: `Q_j` with the source agent separated from every ignorant agent by one coordinate).
-- Read on every instance it was false: the generated per-instance statement
-- dropped the graph and start classes of the source's argument.  Stated
-- team by team (`NeedsAgentsWorst`): at sizes as large as one likes, every
-- team below the bound has an admitted instance that defeats every program.
def obligation_lb_Das2026Broadcast_dynamic_hypercube_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_hypercube) : Prop :=
  NeedsAgentsWorst M (fun w => (M.size w / 2))

-- **Survey optimality**: the measure `agents` of the variant "Dynamic hypercubes" is tight.  $\\Theta(n)$ both, but the exact number is open for $j \\ge 4$: between $n/2$ and $n - 3$.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Dynamic hypercubes" is unknown.  Not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: How many agents are needed on $Q_j$ for $j \\ge 4$: $n/2$, $n - 3$, or in between? [Das2026Broadcast]
-- Reviewed (6 Nov 2026, `BROADCAST_TEXT_ONLY` of `scripts/formalize.py`): the question asks for the least team on `Q_j` as a **function** of `n` (`n/2`, `n - 3`, or between, for `j ≥ 4`); `∃ c, AgentComplexityIsT M c` asked for one constant team for every hypercube, which the lower bound `n/2` refutes for a shape reason.
-- The question is recorded as text only.

end dynamic_hypercube

end broadcast_agents

end Claims
