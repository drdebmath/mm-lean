# Minimal dominating set by agents (`mds-agents`): the status of the obligations

Family: "Minimal dominating set by agents"
(`../MobilityMatters/data/problems/mds-agents.json`), model
`mobile-agents-on-graphs`.  One variant: `no-knowledge` (the survey's *standard*
one).  The two measures of the family are **time** (rounds until the agents have
marked a minimal dominating set) and **memory** (bits per agent).

**The goals and the measures are formalised**, once, in
`MobilityMatters/Survey/MdsAgents/Goal.lean`:

* the goal variants, one definition each:
  * `Marks` -- the family goal: in some round the nodes of the black agents form
    a **minimal dominating set** of the graph, and every agent declares
    correctly whether the node it stands on is in it ("every agent (or node)
    learns its part of the output").  It is read in one configuration by
    `MarksAt`;
  * `MarksAndCovers` -- the goal of [Chand2023Cover], Definition 1: the agents
    mark a minimal dominating set **and** there is an agent at each node of the
    graph;
  * `AllKnow` -- the stronger reading of "learns its part of the output": every
    agent knows the whole set, not only whether its own node is in it;
  all three are on top of `MobilityMatters/Common/Goals.lean` and
  `MobilityMatters/Common/Round.lean`, and all three **reuse** the spec
  predicate of the family, `MobilityMatters.Specs.IsMinimalDominating` (the one
  tagged `-- problem: mds-agents`), together with `Specs.IsDominating` and
  `Specs.IsMaximalIndependent`;
* the measures: the **time** (`MdsTime`, built on `MobilityMatters.Goals.FirstTime`)
  and the **memory** (`MemoryBits`, the measure of the shared layer
  `MobilityMatters.Common.bits`);
* the assumptions of the variant and the defaults of the family
  (`NoKnowledgeAssumptions`, `LocalCommunication`, `variant_assumptions`), and
  the sanity lemmas: each goal variant is met on the trivial instance (one node,
  one agent, declaring itself black) and can fail (`silent_not_marks`,
  `bothBlack_not_marks`, `wrongBelief_not_allKnow`), the mathematical content is
  proved (`independent_dominating_isMinimalDominating`,
  `maximalIndependent_isMinimalDominating`), and the measures are proved to be
  measures (`MdsTime_spec`, `MdsTime_le_iff`, `MemoryBits_le`, `MemoryBits_min`,
  `memoryBits_fin`).

**The model of the variant is missing.**  Every obligation of the survey is a
statement over a `Formalization.Model` of one variant
(`MobilityMatters/Formalization/Framework.lean`), and no such model exists yet:
it is PENDING, in `MobilityMatters/Survey/MdsAgents/NoKnowledge.lean`.  So every
obligation below is **PENDING model**: the goal it is about is stated and
machine-checked, but the model that would make the obligation a proposition about
algorithms is not written yet.  (The status `STATED ONLY` is not used in this
file: no variant of the family has a model yet, so no obligation of the family is
discharged here.)

(The module `MobilityMatters/Survey/MdsAgents/Goal.lean` is *not* yet imported by
`MobilityMatters.lean`, which this task is not allowed to edit; it builds on its
own with `lake build MobilityMatters.Survey.MdsAgents.Goal`.)

## The components of the variant and the defaults of the family

| assumption value | the Lean component | file |
|---|---|---|
| dynamics = static | `Graphs.Static` | `Graphs/Dynamics.lean` |
| direction = undirected | `Graphs.Undirected` | `Graphs/Dynamics.lean` |
| ids = unique | `Graphs.UniqueIds` | `Graphs/Agents.lean` |
| communication = local | `Survey.MdsAgents.LocalCommunication` (with `Graphs.localReadable`) | `Survey/MdsAgents/Goal.lean`, `Graphs/Agents.lean` |
| timing = sync | `Schedule.AgentSync` | `Common/Schedule.lean` |
| knowledge = none (the default) | `Problems.KnowsNothing` | `Problems/Exploration.lean` |
| knowledge = n-delta (the other value of the axis, not used by this variant) | `Problems.KnowsNDelta` | `Problems/Exploration.lean` |
| initial = arbitrary (the default) | `Graphs.ArbitraryStart` | `Graphs/Agents.lean` |
| initial = rooted (a precondition of [Chand2023Cover]) | `Graphs.Rooted` | `Graphs/Agents.lean` |
| initial = dispersed | `Graphs.Dispersed` | `Graphs/Agents.lean` |
| topology = arbitrary (the default) | `Graphs.ArbitraryTopology` | `Graphs/Dynamics.lean` |
| the Look–Compute–Move system of the agents | `Survey.MdsAgents.mdsSystem` (no ports yet) | `Survey/MdsAgents/Goal.lean` |
| the agents' system with ports and the view of an agent | PENDING | `Graphs/AgentsRound.lean` |
| the port-labelled graphs | PENDING | `Graphs/Topology.lean` |
| the memory axis | `Common.bits` | `Common/Memory.lean` |

The axes the family **ignores** (`count`, `faults`, `node-memory`, `node-ids`,
`algorithm`) are those of the model `mobile-agents-on-graphs` that the family
does not vary.

## The obligations

| obligation | the Lean name | the paper | the bounds of the survey | the goal it is about | status |
|---|---|---|---|---|---|
| A minimal dominating set in `O(m)` rounds with `O(log n)` bits per agent, from a rooted start (introductory) | `Claims.mds_agents.obligation_Chand2023Cover_no_knowledge_0` | [Chand2023Cover] | memory `O(log n)`; time `O(m)` | `Marks`; `MarksAndCovers` for the "a robot at each node" part | PENDING model |
| A minimal dominating set in `O(n)` rounds with `O(log n)` bits per agent, from a rooted or an arbitrary start (best) | `Claims.mds_agents.obligation_Chand2026MDS_no_knowledge_1` | [Chand2026MDS] | memory `O(log n)`; time `O(n)` | `Marks` | PENDING model |

Two further points, for the reader of this file:

* The **rooted start** of [Chand2023Cover] is a *precondition* of that result,
  not an assumption of the variant: the family covers the rooted, the dispersed
  and the arbitrary start, and the goal does not depend on the start.  The
  `initial` axis is nevertheless not vacuous -- `rooted_not_covered` shows that
  with all the agents on one node the extra requirement of [Chand2023Cover]
  ("there is a robot at each node of `G`") cannot be met in the first round.
* The survey records **no lower bound and no optimality** for this family
  ("No lower bound stated", and the optimality of both measures is *unknown*), so
  `Claims.mds_agents` states no proposition for them: they are not rows of the
  table above.  The survey's own remark -- that some agent must walk almost the
  whole diameter when the agents start at one end of a path -- is an idea of the
  primer, not a catalogued obligation.

[Chand2023Cover]: https://arxiv.org/abs/2309.02200
[Chand2026MDS]: https://arxiv.org/abs/2511.19880

## Generator switch (6 Nov 2026): the team comes from the instance

The models are now `Assemble.GraphAgentsTeam.assembleT` (`scripts/generate_models.py`, `GRAPH_AGENTS_TEAM_FAMILIES`): an algorithm is one index-free program, run by the team of the instance (`model_<variant>_teamAt`), admitted on every well-formed instance. The generated obligations are `∃ alg C, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) …`, i.e. `ClaimT` with the precondition `k = n` as an
instance predicate (`scripts/formalize.py`, `agents_k_eq_n_team_shape`): the survey's statement
of the family, and its sources, place exactly `n` agents on the `n` nodes, so one program must
meet the goal, within the bounds, on every admitted instance with as many agents as nodes. Every row of the family is STATED ONLY before and after the switch; no row changes status.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Chand2023Cover_no_knowledge_0` | `no-knowledge` | The survey records mds agents [Chand2023Cover] with $O(\log n)$ memory, $O(m)$ time. | PROVED (`RowsNoKnowledge.obligation_Chand2023Cover_no_knowledge_0`) — hub task 446, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Chand2026MDS_no_knowledge_1` | `no-knowledge` | The survey records mds agents [Chand2026MDS] with $O(\log n)$ memory, $O(n)$ time. | STATED ONLY — no proof found for the generated obligation. NOT FORMALISED (coordinator ruling on hub task 446, 21 Nov 2026): the proof needs linear-time dispersion from arbitrary starts ([Chand2026MDS] §4.1.1), which failed on hub tasks 589 and 639. |

## Audit #280: `no-knowledge` (18-19 Nov 2026)

Hub task 280 (tirthankar), contract approved with changes 18 Nov 2026; coordinator step 2b 19 Nov 2026 (MODEL_NOTES of the model: stabilisation time, inert termination axis, identifier charge E7).
Chand2023Cover O(m), O(log n): PROVED (`RowsNoKnowledge.obligation_Chand2023Cover_no_knowledge_0`, hub task 446, accepting commit 22b101a0), rooted class via INSTANCE_CLASS (#127 F1), by an own program (group DFS with a neighbourhood check, not the paper's algorithm); identifier charge at most 2 log2 n + 3 at k = n. Chand2026MDS Thm 4.7 O(n), O(log n), arbitrary start, no knowledge: STATED ONLY (NOT FORMALISED, ruling on #446), FAITHFUL modulo engine findings (degree bound D given; stabilisation time). Optimality memory/time: unknown, no source lower bound (#280). Omega(n) time follows from the dispersion bound of Augustine2018Tradeoffs §3.1 through the agent-on-every-node goal (no MDS source states it).
