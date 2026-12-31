# Triangle and butterfly counting by agents (`subgraph-counting-agents`): the status of the obligations

Family: "Triangle and butterfly counting by agents"
(`../MobilityMatters/data/problems/subgraph-counting-agents.json`), model
`mobile-agents-on-graphs`.  Two variants: `triangles` (the **standard** one) and
`butterflies`.  The two measures of the family are **time** (rounds until every node
reports the right number of triangles, resp. butterflies) and **memory** (bits per
agent).

**The goals and the measures are formalised**, once, in
`MobilityMatters/Survey/SubgraphCountingAgents/Goal.lean`:

* the goals: `Goal` (the spec predicate `MobilityMatters.Specs.CountsSubgraphs`, the
  one tagged `-- problem: subgraph-counting-agents`), with the readings `GoalAt`,
  `GoalReached`, `GoalSettled` and `GoalForever` on a *run* of the counting
  (`CountingRun`), and **one definition per variant**: `GoalTriangles`,
  `GoalTrianglesReached`, `GoalTrianglesForever` and `GoalButterflies`,
  `GoalButterfliesReached`, `GoalButterfliesForever`;
* the measures: the **time** (`CountingTime`, built on
  `MobilityMatters.Goals.FirstTime`) and the **memory** (`MemoryBits`, the general
  `MobilityMatters.Common.bits`), with the shape of the family's `O(Δ log L)` bound
  spelled out (`IdBits`, `NeighbourListBits`, `memoryBits_neighbourList`);
* the **defaults**: the standard assumptions of the family (the JSON values of the
  variant `triangles`), the default value of the family's own `knowledge` axis
  (`none`), the axes the family **ignores** (`count`, `faults`, `node-memory`,
  `node-ids`, `algorithm`) and the values they take;
* the **assumptions of the two variants**, in the components of the layers:
  `TrianglesAssumptions` and `ButterfliesAssumptions`;
* the **sanity** lemmas: each goal is met on the trivial instance (the graph without
  edges, whose count is `0` at every node) and, for the variant `triangles`, in the
  toy execution of the Look--Compute--Move engine, and each goal fails for an agent
  that reports the wrong number, so no goal is vacuous; and the inclusions between
  the readings of the goal are proved (kept for ever implies reached; reached and
  kept implies both).

**The models of the variants are missing.**  Every obligation of the survey is a
statement over a `Formalization.Model` of one variant
(`MobilityMatters/Formalization/Framework.lean`), and no such model exists yet:
they are PENDING, one per variant, in
`MobilityMatters/Survey/SubgraphCountingAgents/<Variant>.lean`.  So every obligation
below is **PENDING model**: the goal it is about is stated and machine-checked, but
the model that would make the obligation a proposition about algorithms is not
written yet.

(The module `MobilityMatters/Survey/SubgraphCountingAgents/Goal.lean` is *not* yet
imported by `MobilityMatters.lean`, which this task is not allowed to edit; it builds
on its own with `lake build MobilityMatters.Survey.SubgraphCountingAgents.Goal`.)

| obligation | the Lean name | the paper | the goal it is about | status |
|---|---|---|---|---|
| Triangle counting by `n` agents with distinct identifiers, from an arbitrary placement and without prior knowledge: the agents count the triangles through every node in `O(n log² n + Δ log L)` rounds with `O(Δ log L)` bits per agent (Theorem 2) | `Claims.subgraph_counting_agents.obligation_Chand2026Triangle_triangles_0` | [Chand2026Triangle] | `GoalTriangles` (the per-node triangle count), with the time measure `CountingTime` and the memory measure `MemoryBits` | PENDING model |
| Butterfly counting in a bipartite graph, from a dispersed start: the agents count the butterflies through every node in `O(n log L + Δ)` rounds with `O(Δ log L)` bits per agent (Theorem 4.4) | `Claims.subgraph_counting_agents.obligation_Chand2025Butterfly_butterflies_0` | [Chand2025Butterfly] | `GoalButterflies` (the per-node butterfly count), with the time measure `CountingTime` and the memory measure `MemoryBits` | PENDING model |

Three further points, for the reader of this file:

* The **optimality** claims of the family are **not** obligations in
  `Claims.subgraph_counting_agents`: the generator states no proposition for them
  (the survey records the time and the memory of both variants as "unknown", with
  no lower bound proved).  The two measures themselves are formalised, as
  `CountingTime` and `MemoryBits`.
* The **preconditions** of the results are *not* part of the model.  The butterfly
  algorithm assumes that the agents know `L`, the largest identifier
  ([Chand2025Butterfly], §Abstract), and the triangle algorithm assumes nothing
  about `n`, `Δ` or `D` ([Chand2026Triangle], Theorem 2: the agents "first disperse
  across the graph, construct a spanning tree from a designated root, and collect the
  necessary parameters").  The survey records "knows `L`" on the *result*, not on the
  variant; the family's own `knowledge` axis has the two values `none` and
  `n-delta`, and both catalogued variants take the level-0 value `none`
  (`Problems.KnowsNothing`).
* The family has **no** perpetual goal and **no** terminating goal: counting is a
  one-shot task, and the agents stop once they know their number.  The readings
  `GoalReached`, `GoalSettled` and `GoalForever` of `Goal.lean` are the three
  natural ways of saying that the counts are right.

[Chand2026Triangle]: https://doi.org/10.1109/TON.2026.3734259
[Chand2025Butterfly]: https://doi.org/10.1145/3694906.3743334

## Generator switch (6 Nov 2026): the team comes from the instance

The models are now `Assemble.GraphAgentsTeam.assembleT` (`scripts/generate_models.py`, `GRAPH_AGENTS_TEAM_FAMILIES`): an algorithm is one index-free program, run by the team of the instance (`model_<variant>_teamAt`), admitted on every well-formed instance. The generated obligations are `∃ alg C, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) …`, i.e. `ClaimT` with the precondition `k = n` as an
instance predicate (`scripts/formalize.py`, `agents_k_eq_n_team_shape`): the survey's statement
of the family, and its sources, place exactly `n` agents on the `n` nodes, so one program must
meet the goal, within the bounds, on every admitted instance with as many agents as nodes. Every row of the family is STATED ONLY before and after the switch; no row changes status.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Chand2025Butterfly_butterflies_0` | `butterflies` | The survey records subgraph counting agents [Chand2025Butterfly] with $O(\Delta\log L)$ memory, $O(n\log L + \Delta)$ time. | PROVED (`RowsButterfliesRemaining.obligation_Chand2025Butterfly_butterflies_0`) — hub task 900, accepted 6 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. 25 Nov 2026 (hub task 318): the row now reads memory `O(D log n)` and time `O(n log n + D)` (labels at most `n²`, label space `.powTeam 2`, identifier counted in memory). Declared deviations: `c = 2` and `D ≥ Δ` (the engine's degree bound for `Δ`), both of which make a positive row weaker than the source; the knowledge of `λ` (§1.1 p.2, a precondition of Theorems 3.5 and 4.4) is NOT MODELLED, so the row is **stronger than the source and not provable from [Chand2025Butterfly] as written**. The optimality records (memory, time) stay unknown: no declaration, no source needed. |
| `obligation_Chand2026Triangle_triangles_0` | `triangles` | The survey records subgraph counting agents [Chand2026Triangle] with $O(\Delta\log L)$ memory, $O(n\log^2 n + \Delta\log L)$ time. | PROVED (`RowsTrianglesRemaining.obligation_Chand2026Triangle_triangles_0`) — hub task 899, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. 25 Nov 2026 (hub task 318): the row now reads memory `O(D log n)` and time `O(n log² n + D log n)` (labels at most `n²`, label space `.powTeam 2`, identifier counted in memory). Declared deviations: `c = 2` and `D ≥ Δ` (the engine's degree bound for `Δ`), both of which make a positive row weaker than the source. Theorem 1 is counted in this row; Theorems 3-5 are NOT STATED. The optimality records (memory, time) stay unknown: no declaration, no source needed.; proof submitted 24 Dec 2026 (hub task 899: `RowsTrianglesRemaining.obligation_Chand2026Triangle_triangles_0`, MobilityMatters/Survey/SubgraphCountingAgents/Rows/TrianglesRemaining.lean; independent automated review ok; coordinator acceptance pending) |
