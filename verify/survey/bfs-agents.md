# BFS tree by agents (`bfs-agents`): the status of the obligations

Family: "BFS tree by agents" (`../MobilityMatters/data/problems/bfs-agents.json`),
model `mobile-agents-on-graphs`.  One variant: `dispersed` ("Dispersed start,
root unknown").  The two measures of the family are **time** (rounds until the tree
is complete) and **memory** (bits per agent).

**The goals and the measures are formalised**, once, in
`MobilityMatters/Survey/BfsAgents/Goal.lean`:

* the goal: `BuildsBFSTree` (the agents choose the root and output the parent of
  every node; the output is a breadth-first search tree), `BuildsBFSTreeFrom` (the
  reading with the root given, of the primer's layer-by-layer algorithm), and
  `ExecutionBuildsBFSTree` (the same goal read on an execution of the
  Look–Compute–Move engine of `MobilityMatters/Common/Round.lean`, where each
  agent knows the parent and the children of the node it is on) -- all three on
  top of `MobilityMatters/Common/Goals.lean` and
  `MobilityMatters/Common/Round.lean`, and all three reusing the spec predicate
  `MobilityMatters.Specs.IsBFSTree` (the one tagged `-- problem: bfs-agents`);
* the measures: the **time** (`BuildTime`, the round at which the tree is first
  complete, built on `MobilityMatters.Goals.FirstTime`) and the **memory**
  (`MemoryBits`, the general measure `MobilityMatters.Common.bits`);
* the **defaults**: the values of the axes the family ignores -- `count = k-le-n`,
  `faults = none`, `node-ids = anonymous` -- collected in `DefaultAssumptions`, and
  the assumptions of the variant itself in `DispersedAssumptions` (the seven axes
  the survey records) and `DispersedFullAssumptions` (those, together with the
  defaults);
* the sanity lemmas: the goal of the family is met on the one-node graph and on
  the path `0 — 1 — 2` (`buildsBFSTree_trivial`, `buildsBFSTree_path`), and it
  fails on the two-node graph when the parent of the second node is missing or is
  not a neighbour (`not_buildsBFSTree_of_noParent`,
  `not_buildsBFSTree_of_notAdjacent`); the goal read on an execution is met in the
  trivial execution (`executionBuildsBFSTree_trivial`) and fails when an agent
  claims a child it does not have
  (`not_executionBuildsBFSTree_of_wrongChildren`).  The inclusions are proved too:
  a BFS tree from a given root is a BFS tree
  (`buildsBFSTreeFrom_imp_buildsBFSTree`), and a program that solves the family on
  every graph solves it on the graphs of the `n-delta` class
  (`solvesOnClass_none_imp_nDelta`).

**The model of the variant is missing.**  The obligation of the survey is a
statement over a `Formalization.Model` of the variant
(`MobilityMatters/Formalization/Framework.lean`), and no such model exists yet: it
is PENDING, in `MobilityMatters/Survey/BfsAgents/Dispersed.lean`.  So the
obligation below is **PENDING model**: the goal it is about is stated and
machine-checked, but the model that would make the obligation a proposition about
algorithms is not written yet.

(The module `MobilityMatters/Survey/BfsAgents/Goal.lean` is *not* yet imported by
`MobilityMatters.lean`, which this task is not allowed to edit; it builds on its
own with `lake build MobilityMatters.Survey.BfsAgents.Goal`.)

## The components of the variant

| assumption value | the Lean component | file |
|---|---|---|
| the goal of the family | `MobilityMatters.Specs.IsBFSTree` | `Specs/Graphs.lean` |
| `dynamics = static` | `Graphs.Static` | `Graphs/Dynamics.lean` |
| `direction = undirected` | `Graphs.Undirected` | `Graphs/Dynamics.lean` |
| `ids = unique` | `Graphs.UniqueIds` | `Graphs/Agents.lean` |
| `communication = local` | `Graphs.localReadable` | `Graphs/Agents.lean` |
| `timing = sync` | `Schedule.AgentSync` | `Common/Schedule.lean` |
| `initial = dispersed` | `Graphs.Dispersed` | `Graphs/Agents.lean` |
| `knowledge = none` | `Problems.KnowsNothing` | `Problems/Exploration.lean` |
| `knowledge = n-delta` (no variant yet) | `Problems.KnowsNDelta` | `Problems/Exploration.lean` |
| `count = k-le-n` (ignored axis) | `Graphs.AtMostNodes` | `Graphs/Agents.lean` |
| `faults = none` (ignored axis) | `Graphs.NoFaults` | `Graphs/Agents.lean` |
| `node-memory = none` (ignored axis) | `Graphs.NoWhiteboard` | `Graphs/Agents.lean` |
| `node-ids = anonymous` (ignored axis) | `Graphs.PortNumbering` | `Graphs/Agents.lean` |
| `algorithm = deterministic` (ignored axis) | `Graphs.DeterministicStep` | `Graphs/Agents.lean` |
| the model of the variant | PENDING | `Survey/BfsAgents/Dispersed.lean` |
| the assembler of `mobile-agents-on-graphs` | PENDING | `Assemble/GraphAgents.lean` |
| the port-labelled graph of the agents | `Graphs.PortGraph` | `Graphs/AgentsRound.lean` |

## The obligations

| obligation | variant | kind | the Lean name | the paper | the bounds of the survey | the goal | status |
|---|---|---|---|---|---|---|---|
| A BFS tree in $O(\min(D\Delta, m\log n) + n\log n + \Delta\log^2 n)$ rounds with $O(\log n)$ bits per agent, without knowledge of the root | `dispersed` | result | `Claims.bfs_agents.obligation_Chand2025Trees_dispersed_0` | [Chand2025Trees] | time $O(\min(D\Delta, m\log n) + n\log n + \Delta\log^2 n)$; memory $O(\log n)$ | `BuildsBFSTree` (with the time measure `BuildTime` and the memory measure `MemoryBits`) | PENDING model |

## Further points, for the reader of this file

* The **time** bound of the result could not be read off automatically by the
  generator, so the obligation leaves the time measure unconstrained
  (`Bound.finite`); the survey's own bound is in the text of the obligation, in
  `MobilityMatters/Formalization/Claims.lean`.  The **memory** bound is stated as
  at most `Nat.log2 n` bits (`Bound.atMost (fun w => Nat.log2 (M.size w))`), which
  is the reading of $O(\log n)$ that the generator can make.
* The **optimality** claims of the family (the *time* measure is unknown, the
  *memory* measure is unknown) are **not** obligations in `Claims.bfs_agents`: the
  generator states no proposition for them, because the survey records them as
  "unknown".  They are therefore not rows of the table above.
* The family has **no open question** in the survey's data
  (`data/problems/bfs-agents.json`, `variants[0].open` is empty), so there is
  nothing else to state for it.
* The **root** is chosen by the agents: it is not an assumption of the variant but
  part of the goal, and it is what makes the task at least as hard as leader
  election (the family's primer, "A BFS tree contains an elected leader").

[Chand2025Trees]: https://arxiv.org/abs/2506.19365

## Generator switch (6 Nov 2026): the team comes from the instance

The models are now `Assemble.GraphAgentsTeam.assembleT` (`scripts/generate_models.py`, `GRAPH_AGENTS_TEAM_FAMILIES`): an algorithm is one index-free program, run by the team of the instance (`model_<variant>_teamAt`), admitted on every well-formed instance. The generated obligations are `∃ alg C, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) …`, i.e. `ClaimT` with the precondition `k = n` as an
instance predicate (`scripts/formalize.py`, `agents_k_eq_n_team_shape`): the survey's statement
of the family, and its sources, place exactly `n` agents on the `n` nodes, so one program must
meet the goal, within the bounds, on every admitted instance with as many agents as nodes. Every row of the family is STATED ONLY before and after the switch; no row changes status.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Chand2025Trees_dispersed_0` | `dispersed` | The survey records bfs agents [Chand2025Trees] with $O(\log n)$ memory, $O(\min(D\Delta,m\log n)+n\log n+\Delta\log^2 n)$ time. | PROVED (`RowsDispersed.obligation_Chand2025Trees_dispersed_0`) — hub task 398, accepted 9 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. Since 6 Nov 2026 the generated time slot carries the source's bound with `D` (`Model.diameter`; `proof/generator-dropped-bounds-2026-11-06.md` §10); it was `Bound.finite`. |

## Audit of hub task 168 (18 Nov 2026)

Source-contract audit of the three survey records of `dispersed` (contract approved 18 Nov 2026;
`Survey/BfsAgents/Goal.lean` docstring G1-G5; model notes in `Models/Dispersed.lean`).

* `obligation_Chand2025Trees_dispersed_0`: PROVED (hub task 398, accepted 9 Dec 2026, Lean 455b4c9a4), no restatement; the proof does not use a known λ (identifier length guessed by doubling). The bounds are those of
  [Chand2025Trees] Thm 5.4 (PDF p. 13) **up to three declared deviations**: (a) the model does not
  give the agents λ (the source is ambiguous between the maximum identifier and an upper bound of
  it; hub task 141), so the row may ask more than the source on this axis and is not provable
  from the source until #141 lands; (b) the programs receive
  the degree bound `D ≥ Δ` (#127 F6), which makes the row easier; (c) the row's time is the
  stabilisation time, the source bounds termination, which comes no earlier, so the paper's bound
  implies the row's, provided the simulated program idles (keeps its port outputs) after Alg. 8, since
  the engine has no terminated status (E2). The termination axis (`.return_`) is inert for this goal.
* Goal: the model reads the goal by ports (`BfsPortsAt`, `bfsAgentsHoldsAt`); `AgentOutput` and
  `ExecutionBuildsBFSTree` (node indices, unsatisfiable on anonymous graphs, #127 F3) are
  documentation of the survey's wording only; no row reads them.
* Optimality of memory and of time: "unknown" FAITHFUL. The source's "memory optimal" cites the
  Ω(log n) dispersion lower bounds (Kshemkalyani2019Fast; Augustine2018Tradeoffs, not in `papers/`),
  which do not apply from a dispersed start; [Chand2025Trees] §6 lists round lower bounds as future
  work. WARNING (engine finding E7): under `.powTeam 2` every algorithm is charged
  ⌈log₂ (team + labelBound)⌉ ≥ ⌈log₂ n⌉ bits, so an Ω(log n) memory lower bound holds by the
  identifier charge alone; a "tight" memory row must say its lower bound is the stored identifier.
* Survey statement: "each agent knowing its parent and children" asks more than the source (§2.1 (3):
  each tree edge known to one of its endpoint agents); survey-data correction in the coordinator's
  survey batch.
