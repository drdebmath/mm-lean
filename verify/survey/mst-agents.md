# Minimum spanning tree by agents (`mst-agents`): the status of the obligations

Family: "Minimum spanning tree by agents"
(`../MobilityMatters/data/problems/mst-agents.json`), model
`mobile-agents-on-graphs`.  **One** variant, `dispersed` ("Dispersed start", the
standard one of the family), and **two** measures: **time** (rounds) and **memory**
(bits per agent).

**Status.**  The goal of the family, its measures and its defaults are formalised,
once, in `MobilityMatters/Survey/MstAgents/Goal.lean`; the two obligations of the
family are stated over the survey's generic interface
(`MobilityMatters/Formalization/Claims.lean`, namespace `Claims.mst_agents`), and
nothing is proved of them: the family has no concrete model yet, so every
obligation below is **PENDING model**.

* **PENDING model** -- the obligation is recorded in `Claims.lean` over the
  survey's generic interface (`Formalization.Model`), or the survey records a claim
  for which the generator states no proposition; in either case it cannot be
  discharged until the **model of its variant** exists
  (`MobilityMatters/Survey/MstAgents/Dispersed.lean`).

The goal the obligations are about is the family's own: the **agents** must **build
a minimum spanning tree** of the edge-weighted graph, "each agent knowing which
incident edges belong to it" (`mst-agents.json`, `statement`).  The goal is the
spec predicate of the family, `MobilityMatters.Specs.IsMST` (tagged
`-- problem: mst-agents`), read on what the agents know.

## The goal of the family, once

| goal variant | the Lean definition | where it is used |
| --- | --- | --- |
| the agents build a minimum spanning tree | `Survey.MstAgents.Goal` (= `Eventually` of `Common/Goals.lean`, read on `BuildsMSTIn`, which is `Specs.IsMST` read on the agents' output) | every variant |
| the same goal, for the variant `dispersed` | `Survey.MstAgents.GoalDispersed`; the two coincide, `goalDispersed_iff_goal` | `dispersed` |
| the goal, and the agents stop for good | `Survey.MstAgents.TerminatingGoal` (= `Common.Goals.Terminating` read on the same predicate); it implies the goal, `terminatingGoal_imp_goal` | the algorithms of the literature |
| the goal on an execution of the Look–Compute–Move engine | `Survey.MstAgents.ExecutionBuildsMST`, `ExecutionBuildsMSTEventually` | the model of the variant (PENDING) |

The **agents' part of the output** is `Survey.MstAgents.AgentOutput` (the edges of
the tree that one agent recognises); a **run** of the problem is
`Survey.MstAgents.Run` (one `Conf` per round: the node of every agent and what
every agent knows).

The measures: `Survey.MstAgents.BuildTime` (the round at which the tree is first
complete, on `Goals.FirstTime`) and `Survey.MstAgents.MemoryBits` (the bits an
agent needs for a memory with `S` states, which is the general measure
`MobilityMatters.Common.bits` of the shared layer).

The **defaults** of the family -- the axes the family ignores (`count`, `faults`,
`node-memory`, `node-ids`, `algorithm`) and the values they take -- are
`Survey.MstAgents.DefaultAssumptions`, `DefaultNodeMemory`, `DefaultAlgorithm`;
they are checked against the survey's own record in
`Survey.MstAgents.dispersedAssumptions_eq` (`Claims.mst_agents.assumptions_dispersed`).

## The components of the variant

| assumption value | the Lean component | file |
| --- | --- | --- |
| dynamics = static | `Graphs.Static` | `Graphs/Dynamics.lean` |
| direction = undirected | `Graphs.Undirected` | `Graphs/Dynamics.lean` |
| ids = unique | `Graphs.UniqueIds` | `Graphs/Agents.lean` |
| communication = local | `Graphs.localReadable` | `Graphs/Agents.lean` |
| timing = sync | `Schedule.AgentSync` | `Common/Schedule.lean` |
| initial = dispersed | `Graphs.Dispersed` | `Graphs/Agents.lean` |
| knowledge = none (the level-0 value, not recorded for the variant) | `Problems.KnowsNothing` | `Problems/Exploration.lean` |
| knowledge = n-delta (the other value of the axis) | `Problems.KnowsNDelta` | `Problems/Exploration.lean` |
| count = k-le-n (ignored axis, standard value) | `Graphs.AtMostNodes` | `Graphs/Agents.lean` |
| faults = none (ignored axis, standard value) | `Graphs.NoFaults` | `Graphs/Agents.lean` |
| node-memory = none (ignored axis, standard value) | `Graphs.NoWhiteboard` | `Graphs/Agents.lean` |
| node-ids = anonymous (ignored axis, standard value) | `Graphs.PortNumbering` | `Graphs/Agents.lean` |
| algorithm = deterministic (ignored axis, standard value) | `Graphs.DeterministicStep` | `Graphs/Agents.lean` |
| topology = arbitrary (the level-0 value, not recorded for the variant) | `Graphs.ArbitraryTopology` | `Graphs/Dynamics.lean` |
| the assumptions of the variant, read together | `Survey.MstAgents.DispersedAssumptions` | `Survey/MstAgents/Goal.lean` |

## The obligations

| variant | the obligation of the survey | the Lean name | status |
| --- | --- | --- | --- |
| `dispersed` | result [Kshemkalyani2024AgentLE] (introductory): memory `O(n log n)`, time `O(m + n log n)`; precondition: the agents know no graph parameter, neither `n` nor `Δ` (Theorem 3 of that paper; §4 "MST Construction") | `Claims.mst_agents.obligation_Kshemkalyani2024AgentLE_dispersed_0` | PENDING model |
| `dispersed` | result [Chand2025Trees] (best): memory `O(log n)`, time `O(n log n + Δ log² n)`; precondition: the agents know only `λ`, the largest identifier, and the weights are distinct (Theorem 4.6 of that paper) | `Claims.mst_agents.obligation_Chand2025Trees_dispersed_1` | PENDING model |
| `dispersed` | optimality of `memory`: unknown (the survey records no lower bound) | -- | PENDING model |
| `dispersed` | optimality of `time`: unknown (no lower bound stated) | -- | PENDING model |

Two further points, for the reader of this file:

* The generator could not read off the time bound `O(n log n + Δ log² n)` of
  [Chand2025Trees] automatically, so `obligation_Chand2025Trees_dispersed_1` leaves
  the *time* measure unconstrained (`Bound.finite`); the survey's own bound is in
  the text of the obligation.  The *memory* bound `O(log n)` is stated.
* The **lower bound** the survey's primer records (`Ω(n)` rounds on a ring, `Ω(D)`
  rounds in general, by the argument that information moves at most one edge per
  round) is one of the primer's *ideas*, and not one of the results the catalogue
  records, so it is not an obligation of `Claims.mst_agents` and has no row above.

## What the goal file gives, and what is still missing

| piece | where it is | state |
| --- | --- | --- |
| the goal of the family, and of the variant `dispersed` | `Survey.MstAgents.Goal`, `GoalDispersed` | done |
| the terminating reading of the goal | `Survey.MstAgents.TerminatingGoal` | done |
| the goal on an execution of the engine | `Survey.MstAgents.ExecutionBuildsMST` | done |
| the time measure | `Survey.MstAgents.BuildTime` (on `Goals.FirstTime`) | done |
| the memory measure | `Survey.MstAgents.MemoryBits` (= `Common.bits`) | done |
| the defaults of the family | `Survey.MstAgents.DefaultAssumptions` and the two type-valued defaults | done |
| the assumptions of the variant `dispersed` | `Survey.MstAgents.DispersedAssumptions`, checked against `Claims.mst_agents.assumptions_dispersed` | done |
| sanity: the goal is satisfiable on a trivial instance, and it is not true of every run | `buildsMST_trivial`, `buildsMST_oneNode`, `not_buildsMST_of_nothing`, `not_buildsMST_of_loop`, `goal_not_trivial`, `terminatingGoal_trivial`, `not_terminatingGoal_of_restless` | done |
| the model of the variant `dispersed` | `MobilityMatters/Survey/MstAgents/Dispersed.lean` | PENDING model |
| the assembler of the model `mobile-agents-on-graphs` | `MobilityMatters/Assemble/GraphAgents.lean` | PENDING model |
| the **port-labelled graph** the agents move on, and the **weights** the agents read at their node | `MobilityMatters/Graphs/AgentsRound.lean`, `MobilityMatters/Graphs/Topology.lean` | PENDING model |

[Kshemkalyani2024AgentLE]: https://arxiv.org/abs/2403.13716
[Chand2025Trees]: https://arxiv.org/abs/2506.19365

## Generator switch (6 Nov 2026): the team comes from the instance

The models are now `Assemble.GraphAgentsTeam.assembleT` (`scripts/generate_models.py`, `GRAPH_AGENTS_TEAM_FAMILIES`): an algorithm is one index-free program, run by the team of the instance (`model_<variant>_teamAt`), admitted on every well-formed instance. The generated obligations are `∃ alg C, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) …`, i.e. `ClaimT` with the precondition `k = n` as an
instance predicate (`scripts/formalize.py`, `agents_k_eq_n_team_shape`): the survey's statement
of the family, and its sources, place exactly `n` agents on the `n` nodes, so one program must
meet the goal, within the bounds, on every admitted instance with as many agents as nodes. Every booked row keeps its status: the placeholder row stays VACUOUS; the other rows stay STATED ONLY.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Chand2025Trees_dispersed_1` | `dispersed` | The survey records mst agents [Chand2025Trees] with $O(\log n)$ memory, $O(n\log n+\Delta\log^2 n)$ time. | NOT STATED (hub task 126, APPROVAL #126): false in the current model (output by node index D1, weights not in the view D2); also needs distinct weights (D3) and λ, the largest identifier, known (D4; follow-up shared with #127); restated by planned #142. Earlier: STATED ONLY. |
| `obligation_Kshemkalyani2024AgentLE_arbitrary_0` | `arbitrary` | The survey records mst agents [Kshemkalyani2024AgentLE] with $O(n\log n)$ memory, $O(m+n\log n)$ time. | NOT STATED (hub task 126, APPROVAL #126): false in the current model (output by node index D1, weights not in the view D2); restated by planned #142. Earlier: STATED ONLY. |
| `obligation_Kshemkalyani2024AgentLE_dispersed_0` | `dispersed` | The survey records mst agents [Kshemkalyani2024AgentLE] with $O(\log n\cdot\min\{\Delta,\log n\})$ memory, $O(m+n\log n)$ time. | NOT STATED (hub task 126, APPROVAL #126): false in the current model (D1/D2); restated by planned #142. D8: Thm 3 states O(log n · min{Δ, log n}) bits, the proof (p. 21) supports O(Δ log n + log² n); the row follows the statement. Earlier: STATED ONLY. |
| `obligation_Kshemkalyani2025NearLinear_arbitrary_1` | `arbitrary` | The survey records mst agents [Kshemkalyani2025NearLinear] with $O(\Delta\log n)$ memory, $O(m+n\log^2 n)$ time. | NOT STATED (hub task 126, APPROVAL #126): false in the current model (D1/D2); restated by planned #142. Earlier: STATED ONLY. |
| `open_arbitrary_mst_agents_0` | `arbitrary` | An MST from an arbitrary start in $O(m + n\log n)$ rounds, or fewer, with $O(\log n)$ bits per agent and no knowledge of graph parameters. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |

## Audit #126: `arbitrary`, `dispersed` (16-19 Nov 2026)

The four positive rows are NOT STATED (`RESULT_NOT_STATED`, coordinator 2b of #126): false in the current models, because the
goal `mstAgentsRead` reads the output as node indices the anonymous agents cannot know (D1) and the view does not show the edge
weights the sources' agents see (D2). Planned #142 (weights in the view, output by ports, round-indexed goal, weight domain)
restates them. `labelSpace := .powTeam 2` (D5; only c = 2 is formalised); start delay inert under sync (D6); the time of a
solving algorithm reads 0 today (`mstAgentsRead` ignores the round, D7). `open_arbitrary_mst_agents_0`: text only (True).
Model notes: MODEL_NOTES[(mst-agents, arbitrary|dispersed)]. Goal.lean docstring rewritten (D9).
