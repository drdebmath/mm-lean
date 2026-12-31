# Exploration of dynamic graphs by teams: the obligations of the family

The family `dynamic-exploration` of the survey (`data/problems/dynamic-exploration.json`):
**2 variants**, and the obligations that the survey records for them.  The goal of the
family, the goal variants the variants ask for, the two measures of the family
(**agents**, **time**), the defaults of the family and the axes it ignores are in
`MobilityMatters/Survey/DynamicExploration/Goal.lean`; this file is the status of the
obligations of `MobilityMatters/Formalization/Claims.lean`, namespace
`Claims.dynamic_exploration`.

**Status line.**  The goal of the family is in place: the `6` obligations of the family
are stated over the survey's own interface (`Formalization.Model`), and `4` further
records of the survey are listed below as well -- the lower bound and the optimality
of the measure `agents` of the variant `temporal`, the optimality of the measure
`time` of the variant `ring`, and the open question of the family -- none of which
`Claims.lean` can state.  **No variant of the family has a model yet** (the
`<Variant>.lean` files of `MobilityMatters/Survey/DynamicExploration/` do not exist),
so *no* obligation can be discharged here: **every row of this file has the status
`PENDING model`.**

* `PENDING model` -- the obligation cannot be discharged until the model of its variant
  exists, `MobilityMatters/Survey/DynamicExploration/<Variant>.lean` (layer 2 of
  `DESIGN.md`), and the Look--Compute--Move system of the agents on a *dynamic* graph
  exists, `MobilityMatters/Graphs/AgentsRound.lean` (layer 1).  In `Claims.lean` the
  open questions are placeholders (`True`).

## The goal of the family, once

| goal variant | the Lean definition | where it is used |
|---|---|---|
| exploration of a dynamic graph (the family goal) | `MobilityMatters.Survey.DynamicExploration.Goal` (= `Specs.ExploresDynamic`, which is built on `Specs.TeamExploresBy`, the predicate tagged `-- problem: dynamic-exploration`) | every variant |
| terminating exploration of a dynamic graph (the variant `ring`: "explicit termination", [DiLuna2020Dynamic] §2.1) | `Survey.DynamicExploration.TerminatingGoal` | the variant `ring` |
| perpetual exploration of a dynamic graph (the variant `temporal`: every node visited infinitely often, [Gotoh2021Dynamic]) | `Survey.DynamicExploration.PerpetualGoal` | the variant `temporal` |

The two readings are proved to be **different requirements**
(`terminatingGoal_not_perpetual`, `perpetualGoal_not_terminating`): a team that has
stopped for good visits, from that round on, only the nodes it occupied when it
stopped.

The measures: `Survey.DynamicExploration.numAgents` (the number of agents -- the
primary measure), `Survey.DynamicExploration.ExplorationTime` (the first round by
which every node has been visited -- the secondary measure, in rounds),
`Survey.DynamicExploration.TerminationTime` (the first round in which every agent has
stopped) and `Survey.DynamicExploration.ringTimeBound` (the bound `3N - 6` of
[DiLuna2020Dynamic], Theorem 3).

## The components of the variants

| assumption value | the Lean component | file |
|---|---|---|
| dynamics = 1-interval | `Graphs.OneIntervalConnected` | `Graphs/Dynamics.lean` |
| dynamics = temporal | `Graphs.TemporallyConnected` | `Graphs/Dynamics.lean` |
| direction = undirected | `Graphs.Undirected` | `Graphs/Dynamics.lean` |
| timing = sync | `Schedule.AgentSync` | `Common/Schedule.lean` |
| topology = ring | `Graphs.IsRing` | `Graphs/Dynamics.lean` |
| topology = arbitrary | `Graphs.ArbitraryTopology` | `Graphs/Dynamics.lean` |
| the default of the `dynamics` axis (the standard variant `ring`) | `Survey.DynamicExploration.defaultDynamics`, `Survey.DynamicExploration.DefaultDynamics` | `Survey/DynamicExploration/Goal.lean` |
| the eight axes the family **ignores** | `Survey.DynamicExploration.IgnoredAxes`, `Survey.DynamicExploration.FixedAssumptions` | `Survey/DynamicExploration/Goal.lean` |
| the known bound `N ≥ n` (a precondition of the variant `ring`) | `Problems.KnowsBoundN`, `Survey.DynamicExploration.KnowsBoundOnSize` | `Problems/Exploration.lean` |
| the Look--Compute--Move system of the agents on a *dynamic* graph | PENDING | `Graphs/AgentsRound.lean` |
| the model of each of the two variants (`model_ring`, `model_temporal`) | PENDING | `Survey/DynamicExploration/<Variant>.lean` |

## The obligations

| obligation | variant | kind | paper | the bounds of the survey | the goal | the Lean name | status |
|---|---|---|---|---|---|---|---|
| `obligation_DiLuna2020Dynamic_ring_0` | `ring` | result | [DiLuna2020Dynamic] | agents: at most 2; time: `3N - 6` (the time bound could not be read off, so the time measure is left unconstrained) | `TerminatingGoal` | `Claims.dynamic_exploration.obligation_DiLuna2020Dynamic_ring_0` | PENDING model |
| `obligation_Mandal2023Live_ring_1` | `ring` | result | [Mandal2023Live] | agents: at most 3; "explicit termination with three agents" | `TerminatingGoal` | `Claims.dynamic_exploration.obligation_Mandal2023Live_ring_1` | PENDING model |
| `obligation_Das2022Landmark_ring_2` | `ring` | result | [Das2022Landmark] | agents: at most 3 | `TerminatingGoal` | `Claims.dynamic_exploration.obligation_Das2022Landmark_ring_2` | PENDING model |
| `obligation_lb_DiLuna2020Dynamic_ring_0` | `ring` | lower bound | [DiLuna2020Dynamic] | agents: at least 2 | `TerminatingGoal` | `Claims.dynamic_exploration.obligation_lb_DiLuna2020Dynamic_ring_0` | PENDING model |
| `obligation_optimal_agents_ring` | `ring` | optimality | -- | agents: exactly 2 ("two, with a bound on `n`") | `TerminatingGoal` | `Claims.dynamic_exploration.obligation_optimal_agents_ring` | PENDING model |
| `obligation_Gotoh2021Dynamic_temporal_0` | `temporal` | result | [Gotoh2021Dynamic] | agents: team class `Bound.atLeast (fun w => 2 * Q.evanescence w + 1)`, `Q := TemporalBudget.temporalQuantities` at `TemporalBudget.temporalBudgetModel` (hub #101, restatement of the every-team form, which was false at k = 1, eta = 1); memory, time unconstrained | `PerpetualGoal` | `Claims.dynamic_exploration.obligation_Gotoh2021Dynamic_temporal_0` | PENDING model |
| the lower bound of the variant `temporal` on `agents` | `temporal` | lower bound | [Gotoh2021Dynamic] | agents: at least `2η + 1`; the precondition: `2η` agents fail even with identifiers, knowledge of `n` and `k`, and unbounded whiteboards | `PerpetualGoal` | -- (the bound mentions `η`, so `Claims.lean` states no proposition) | PENDING model |
| the optimality of `agents` of the variant `temporal` | `temporal` | optimality | [Gotoh2021Dynamic] | agents: `2η + 1` | `PerpetualGoal` | -- (no exact value the model can state) | PENDING model |
| the optimality of `time` of the variant `ring` | `ring` | optimality | -- | time: unknown; "`O(n log n)` with a landmark but no chirality; whether that is necessary is open" | `TerminatingGoal` | -- (the survey does not record the measure as tight) | PENDING model |

The **preconditions** that the survey attaches to these records are hypotheses of the
obligations, not parts of the model: a known bound `N ≥ n` ([DiLuna2020Dynamic]); one
agent cannot explore, and anonymous agents without a landmark and with `n` unknown
cannot explore with termination at all (the lower bound of the variant `ring`);
identifiers and no landmark ([Mandal2023Live]); identifiers, no landmark and no
edge-crossing detection ([Das2022Landmark]); `2η` agents fail even with identifiers,
knowledge of `n` and `k`, and unbounded whiteboards (the lower bound of the variant
`temporal`); whiteboards of `O(log deg v)` bits at the node `v` ([Gotoh2021Dynamic]).

## The open questions

| open question | variant | the question | the Lean name | status |
|---|---|---|---|---|
| `open_ring_dynamic_exploration_0` | `ring` | With a landmark but no chirality, is `O(n log n)` time necessary? [DiLuna2020Dynamic] | `Claims.dynamic_exploration.open_ring_dynamic_exploration_0` (a placeholder: `True`) | PENDING model |

## What the goal file gives, and what is still missing

| piece | where it is | state |
|---|---|---|
| the goal of the family | `Survey.DynamicExploration.Goal` (= `Specs.ExploresDynamic`) | done |
| the two readings of the goal | `TerminatingGoal` (the variant `ring`), `PerpetualGoal` (the variant `temporal`) | done |
| the measures | `numAgents`, `ExplorationTime`, `TerminationTime`, `ringTimeBound` | done |
| the defaults of the family and the axes it ignores | `defaultDynamics`, `DefaultDynamics`, `IgnoredAxes`, `FixedAssumptions` | done |
| the goals read on an execution of the engine | `trajectory`, `ExecutionGoal`, `ExecutionTerminatingGoal`, `ExecutionPerpetualGoal` | done |
| the Look--Compute--Move system of the agents on a *dynamic* graph (the move refused when the edge is missing in that round) | `MobilityMatters/Graphs/AgentsRound.lean` | PENDING |
| the model of each of the two variants (`model_ring`, `model_temporal`) | `MobilityMatters/Survey/DynamicExploration/<Variant>.lean` | PENDING |
| the whiteboards of [Gotoh2021Dynamic] (`O(log deg v)` bits at the node `v`) | `MobilityMatters/Graphs/AgentsRound.lean` | PENDING |
| the `η` transient edges of the variant `temporal` (a parameter of the instance, needed by the bound `2η + 1`) | with the model of the variant `temporal` | PENDING |

[DiLuna2020Dynamic]: https://arxiv.org/abs/1512.05306
[Gotoh2021Dynamic]: https://doi.org/10.1016/j.jcss.2021.04.003
[Mandal2023Live]: https://arxiv.org/abs/2001.04525
[Das2022Landmark]: https://arxiv.org/abs/2107.02769

## Coverage proof progress (6 November 2026)

Coverage for `knownNAlgorithm` is **not yet proved**. The two upper-bound and
optimality rows remain **STATED ONLY**. The following kernel-checked results are
in `Assemble/DynamicRingCoverage.lean`:

- `knownN_not_stopped_before_decision` and `knownN_stopped_iff` establish that
  for every world, team equality and deletion schedule, an agent is stopped at
  configuration `t` exactly when `3N - 6 + 1 ≤ t`. Thus both agents stop
  simultaneously; configuration `3N - 6` is the completed-move configuration
  at which the terminate decision is made. This establishes the engine's
  off-by-one relationship, but is not a proof that coverage has occurred then.
- `knownN_coveredBy_of_coverage` shows that coverage by configuration `3N - 6`
  implies the full `CoveredBy` condition, including no stopping before coverage.
  `KnownNDecisionCoverage` states the still-unproved assertion uniformly over
  all worlds, starts, orientations, slack and schedules. `knownN_uniformBound_of_decisionCoverage`
  and `knownN_solves_of_decisionCoverage` reduce the respective goals to it.
- `unit_progress_attains` and `coverage_of_forward_progress` prove that an
  agent which has made `n - 1` reference-forward steps, with arbitrary waits
  and with the stated position/counter invariant, has visited every node.
  `coverage_of_full_forward_run` gives the special uninterrupted case. These
  are conditional geometric lemmas, not proofs that the algorithm achieves the
  assumed progress, including under the no-deletion schedule.
- `knownN_catch_reciprocal` proves the two-agent reciprocal node/port views;
  `knownN_catch_roles` derives Bounce and Forward for matching orientations,
  assuming that the caught agent has neither failed access nor satisfied the
  higher-priority blocked-streak test. These are configuration lemmas, not yet
  reachability or eventual-catch theorems.

`RingRows.DiLuna2020Dynamic_ring_0_of_coverage` and
`RingRows.optimal_agents_ring_of_coverage` prove the actual generated result and
optimality propositions **assuming** `KnownNDecisionCoverage`; the latter uses
the existing unconditional one-agent lower bound and an admitted instance for
every team. Neither discharges the missing coverage hypothesis.

Paper comparison: Figure 1 evaluates the blocked-streak and failed-access
conditions before catches and caught, and the implementation follows that order;
it counts completed rounds and increments the previous blocked streak using
`lastBlocked`. The paper says port access remains denied throughout a round,
including after a successful traversal; the fixed-winner engine enforces this
for ports occupied at the beginning of a round. Its fixed index priority covers
one admissible arbitration rule, not all paper-permitted orderings. The paper's
`caught` includes being on a port after a failed edge move, while the encoded
predicate tests `ownPort = some false` and an agent at the node; a reachable-state
lemma relating occupied ports to `lastBlocked` is still needed to establish
this correspondence, particularly around port switches. No counterexample to
coverage or encoding fix is claimed by these checks.

Next: (1) prove the reachable blocked-port/streak invariants, including switch
and refusal timing; (2) count edge traversals and establish the reference-forward
position invariant needed by `coverage_of_forward_progress`, with an analogous
reverse-direction result; (3) prove the paper's opposite-direction progress and
catch cases and the agreeing-direction no-catch counting case, including all
starts and size slack; (4) discharge `KnownNDecisionCoverage` and apply the two
conditional row bridges. Separately parameterise arbitration if the intent is to
cover all paper-admissible port orderings. A proof of the no-deletion case alone
would be a useful intermediate check but is not presently available.

Verification: `lake build MobilityMatters.Survey.DynamicExploration.RingRows`
and `lake build MobilityMatters` both exited 0;
`lake env lean scripts/audit_axioms.lean` exited 0 (36,618 theorems, no
non-standard axioms). The new theorems also have explicit `#print axioms` checks.

## Ring implementation update (6 November 2026)

`Assemble.DynamicRing` now records each agent's node or occupied physical port;
views distinguish other agents at the node and at each port in the agent's private
orientation, and distinguish refused port access from a missing-edge move. An
occupied port remains reserved for its occupant throughout the round. A fixed
ordering of internal indices resolves competing eligible requests (indices are not
visible to programs); it guarantees an eligible winner and at most one winner per
port. `run_port_exclusive` proves exclusive occupancy in every reachable
configuration. This is a fixed arbitration rule, not quantification over every
possible tie-breaking schedule. The full paper's permitted orderings would require
adding adversarial arbitration choices. The one-agent lower bound and the existing
triangle witness have been adapted; `RingRows.lb_model_nonvacuous` records both a
smaller admitted team and a solvable admitted instance over `model_ring`.

`knownNAlgorithm` encodes the Figure 1 phase choices, completed-round clock and
blocked streak for two identical agents. `knownN_clock` proves the clock invariant;
`knownN_stops_by_succ_bound` proves that both agents have stopped by configuration
`3N - 6 + 1` for every deletion schedule. This proves neither coverage nor that
termination happens only after coverage. The extra configuration step is the
engine's convention for recording a termination decision, and has not been bridged
to the paper's termination-round convention. The generated upper-bound obligation
has no time constraint; it and the optimality row remain **STATED ONLY**.

Remaining proof plan: (1) verify the port-switch/access timing and generalise the
fixed winner to every paper-admissible arbitration order; (2) relate the program's
blocked streak and failed/catches/caught predicates to the paper's `Explore`
counters and transition timing; (3) prove the paper's coverage cases (co-located
and distinct starts, agreeing and opposing orientations), plus coverage before
any termination; (4) reconcile the final-round convention, prove the uniform
bound and bridge the result and optimality rows. No coverage or optimality claim
is made by the present lemmas.

The historical notes below predate this update where they describe ring ports as
missing.

## Generator switch (6 Nov 2026): the team comes from the instance

The variants `v-1-interval` and `temporal` now use
`Assemble.GraphAgentsTeam.assembleT` (`scripts/generate_models.py`, `GRAPH_AGENTS_TEAM_FAMILIES`):
one index-free program, run by the team of the instance (`model_<variant>_teamAt`). The
variant `ring` keeps its own model (`Assemble.DynamicRing.assemble ℕ`, routed by
`VARIANT_MODELS`): there the algorithm fixes its team (`admits := w.team = a.k`), so the switch
does not fit it, and its rows keep the fixed-team shapes (`dynamic_exploration_team_shape`
returns them unchanged). Team classes of the switched rows: the sources choose the number of
agents, all starting at one node, so [Dobrev2020Exploration] Theorem 1 is the class *every team
of at least `2m − n + 1`*, Theorem 3 is `∃ A, ClaimT M (Bound.atLeast (fun w => A * n^4 + A))`
with the time `O(n^9)`, and the lower bound `m − n + 1` (Theorem 2) is the uniform `QuestionOnT`
with the class `team ≤ m − n`. The class `2η + 1` of [Gotoh2021Dynamic] needs `η`, which the
model does not have: that row keeps `Bound.finite` with a note. (Superseded 25 Nov 2026 by hub task 101: the row now takes `(Q : TemporalQuantities M)` and the class `2 * Q.evanescence w + 1`.) Every booked row keeps its
status: row `lb_DiLuna2020Dynamic_ring_0` stays PROVED (`RingRows`, unchanged model and
statement), the two placeholder rows stay VACUOUS, the other rows stay STATED ONLY.

## Current generated-obligation tracker (5 November 2026)

Three generated models exist, all use Assemble.GraphAgents, whose execution is static. The older no-model diagnosis above is superseded. Snapshot dynamics, temporal fairness, whiteboards, the known bound N and paper-specific preconditions are not implemented by that engine. Time is instanceTime, not a verified dynamic execution bound. A family-specific dynamic assembler and generator routing are required.

The ring paper's Theorem 3 assumes anonymous agents, arbitrary starts, a shared known
upper bound `N ≥ n`, no landmark, and no common chirality. Its view distinguishes
agents in a node from agents on either port; exclusive access to a port supplies a
`failed` signal distinct from a missing-edge move. The current engine does not yet
represent those features, and its indexed initial states can instead give agents
different states. In fact `DynamicRing.no_symmetric_colocated` proves that, without
port arbitration, identical co-located agents with the same orientation can all be
blocked forever. It is not a refutation of the paper.

The engine now supplies `N = n + boundSlack`, adversarial per-agent orientations,
and requires that every termination occur only after coverage. Its `duration` is
the least uniform bound on coverage and stopping (`duration_is_bound` and
`duration_le_of_uniformBound`), though a `terminate` action is recorded at the
next configuration, so the exact paper-round convention still needs to be bridged.
The generated result proposition itself leaves the time bound unconstrained; a
separate theorem must establish `3N − 6`.

| obligation | statement | status | reason |
|---|---|---|---|
| `obligation_DiLuna2020Dynamic_ring_0` | two agents explore terminating rings within time `3N − 6` (`Bound.atMost (fun w => 3 * M.knownBound w - 6)`, restored 10 Nov 2026) | PROVED — 10 Nov 2026 | `RingCoverageRows.DiLuna2020Dynamic_ring_0` (`Survey/DynamicExploration/RingCoverageRows.lean`) from `knownN_decisionCoverage` (`Assemble/DynamicRingDecisionCoverageFinal.lean`): the known-N program covers the ring by configuration `3N − 6` for every start, orientation, bound slack, deletion schedule and legal arbitration (design `proof/dynamic-ring-coverage-design.md`; cases B, C, D in `DynamicRingCaseOpposite`, `DynamicRingCaseSame`). **Time bound** (fix queue, 10 Nov 2026, `proof/fix-queue-2026-11-10.md` "Dynamic ring: time bound restored"): `N` is `Model.knownBound` = `n + 3 + boundSlack`, the bound every agent reads; the model's time is `DynamicRing.decisionTime`, the completed rounds after which every node is visited and every agent has decided to stop, the convention of the source (`Ttime` counts completed rounds, terminate when `Ttime ≥ 3N − 6`). It is exactly `3N − 6` on every two-agent instance (`knownN_decisionTime_eq`); the engine records the stop one configuration later, and the engine's duration is exactly `3N − 6 + 1` (`knownN_duration_eq`). Qualifications unchanged: the program bounces on a blocked streak of at least `N − 1` (the paper's "exactly" fails); the engine reserves a port occupied at the start of a round, a point the source leaves unspecified. Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| `obligation_Mandal2023Live_ring_1` | three agents with k-bit identifiers, no size bound, edge-crossing exchange explore terminating rings within `7m + m·2^k` rounds | PROVED (`RowsRing.obligation_Mandal2023Live_ring_1_at_model`) — hub task 6077, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 3 Dec 2026; proof submitted 22 Dec 2026 (hub task 6077: `RowsRing.obligation_Mandal2023Live_ring_1_at_model`, MobilityMatters/Survey/DynamicExploration/Rows/Ring.lean; independent automated review ok; coordinator acceptance pending) | Restated over `Assemble.DynamicRing.Labelled.Reading.mandal` (`statement_Mandal2023Live_ring_1`, hub task #384, coordinator 2b; follow-up of #218 F2): [Mandal2023Live] §II p. 3, §IV p. 5, Thm IV.8 p. 9. Companion impossibility for two labelled robots ([Mandal2023Live] Thm III.2 p. 4) is stated as `statement_Mandal2023Live_thm_III_2` (STATED ONLY). Earlier: NOT STATED (#218) / weakened remark `ThreeAgentRows.three_agents_of_two_known_N` over `model_ring` (known N, anonymous) |
| `obligation_Das2022Landmark_ring_2` | three agents with k-bit identifiers (`k > 1`), no size bound, no edge-crossing detection, terminated agents invisible explore terminating rings within `k²·2^(k+⌈log₂ m⌉+4) + 23m` rounds | PROVED (`RowsRing.obligation_Das2022Landmark_ring_2_at_model`) — hub task 6077, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 3 Dec 2026; proof submitted 22 Dec 2026 (hub task 6077: `RowsRing.obligation_Das2022Landmark_ring_2_at_model`, MobilityMatters/Survey/DynamicExploration/Rows/Ring.lean; independent automated review ok; coordinator acceptance pending) | Restated over `Assemble.DynamicRing.Labelled.Reading.das` (`statement_Das2022Landmark_ring_2`, hub task #384, coordinator 2b; follow-up of #218 F2): [Das2022Landmark] §2 pp. 4–5, Thm 5 pp. 21–22 and extensions. Earlier: NOT STATED (#218) / weakened remark `ThreeAgentRows.three_agents_of_two_known_N` over `model_ring` |
| `obligation_lb_DiLuna2020Dynamic_ring_0` | one agent fails on every ring | PROVED — 6 Nov 2026 | `RingRows.lb_DiLuna2020Dynamic_ring_0` over the generated `model_ring` (= `Assemble.DynamicRing.assemble ℕ`, routed by `VARIANT_MODELS`, 6 Nov 2026): the blocking adversary, driven by the program's own requests, keeps one agent at its start (`blocking_execution`, 1-interval connected); non-vacuous under all arbitration choices: two agents on nodes 0 and 1 of the 3-ring both head for node 2, one succeeds, both terminate (`witness_solves`) |
| `obligation_optimal_agents_ring` | two agents are optimal | PROVED — 10 Nov 2026 | `RingCoverageRows.optimal_agents_ring`: the two-agent solver above (`knownN_solves`) and the one-agent blocking lower bound, same model, all arbitrations. Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| `open_ring_dynamic_exploration_0` | necessity of n log n time | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated True; question unanswered |
| `obligation_Dobrev2020Exploration_v_1_interval_0` | 2m−n+1 agents explore | PROVED (`RowsV1Interval.obligation_Dobrev2020Exploration_v_1_interval_0_at_model`) — exact bound statement; caveat: by another program, which reads co-location counts; Algorithm 1 for silent agents not formalised — hub task 6105, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY | R8, Thm 1 p. 149, over the collision-aware dynamic model (hub task 383, `composeUDynGoalC`): every team of at least 2m−n+1 (`ClaimT … Bound.atLeast`), arbitrary starts, adversarial ports without sense of direction; weaker than the source for silent agents, since the model exposes co-location counts (indep-383.md F2) |
| `obligation_Dobrev2020Exploration_v_1_interval_1` | O(n⁴) agents explore in O(n⁹) time | NOT STATED | R9, Thm 3 p. 158: vertex-based decisions, all agents at the homebase and known n (hub task 218 ruling; hub task 383 keeps it out). Before: STATED ONLY |
| `obligation_lb_Dobrev2020Exploration_v_1_interval_0` | fewer than m−n+1 agents fail | PROVED (`V1IntervalLowerSource.obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model`) — hub task 7364, accepted 27 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'); the row is restated for each graph, as Theorem 2. Caveat: by a simpler adversary than Algorithm 2 of the source. Earlier: STATED ONLY (the uniform question was proved by hub task 6105 and gave no credit) | R10, Thm 2 p. 150, over the collision-aware dynamic model (hub task 383): every admitted instance of the rooted initial class (`ROW_BINDINGS`) with fewer than m−n+1 agents defeats every program; the class is inhabited (`V1IntervalInhabited.lean`) |
| `open_v_1_interval_dynamic_exploration_0` | polynomial time for 2m−n+1 agents | UNBOUND | R13, §4 p. 154 (hub task 383): a question about the designated Algorithm 1 (a binder `algorithmOne`); unbound until Algorithm 1 and a sense-of-direction axis exist (`ROW_BINDINGS` "unbound"); not an open row |
| `obligation_Gotoh2021Dynamic_temporal_0` | temporal graph exploration | PROVED (`RowsTemporal.obligation_Gotoh2021Dynamic_temporal_0_at_model`) — hub task 7677, accepted 29 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | team class 2·η+1 (Q := TemporalBudget.temporalQuantities, hub #101); NOT STATED: per-graph 2η(G)+1, Ssync with eventual transport, O(log δ_v)-bit whiteboards, time, Thm 6 only-if |

Priority: (1) dynamic assembler with snapshot adversary, termination/perpetuity and admissible nondegenerate instances; (2) ring single-agent lower bound together with a two-agent witness; (3) ring upper bound and optimality; (4) restore common-start and per-size team forms for Dobrev and model temporal whiteboards and η for Gotoh. Routing: direct all three variants to the new assembler and regenerate only after integration.

## Time bound restored (10 November 2026)

The fix lane restored the source's time bound in `obligation_DiLuna2020Dynamic_ring_0`
(`proof/fix-queue-2026-11-10.md`, "Dynamic ring: time bound restored"). The statement was
`Claim M (atMost 2) finite finite finite`; it is now
`Claim M (atMost 2) finite finite (atMost (fun w => 3 * M.knownBound w - 6))`. `N` is the new
field `Model.knownBound`, set by `DynamicRing.assemble` to `n + 3 + boundSlack`, the bound the
agents read. It is read only in this one result (`KNOWN_BOUND_RESULTS` of `scripts/formalize.py`).
The model's time is now `DynamicRing.decisionTime`: the completed rounds after which, in every
execution, every node is visited and every agent has decided to stop. Until 10 Nov 2026 it was
`duration`, which counts the stop in the configuration that records it. That convention made
`3N − 6` false by exactly one round, for a reason of convention only (`knownN_duration_eq`). The
paragraph above about bridging the round convention is superseded. The two three-agent rows and
the optimality row keep their statements.

## W2 arbitration checkpoint (6 November 2026)

No row was proved. With both agents initially at node 0, equal orientations, and no edge deletion, both request the same initially empty port. The paper permits agent 1 to win; `winner` always selects agent 0. Thus the current run omits a legal first round, although this does not disprove coverage for the fixed-winner model or the paper algorithm. The coordinator must parameterise and quantify over admissible arbitration choices before W2 can establish the requested all-arbitration coverage. The exact trace, repair, timing convention, attempted check and remaining invariant are in `proof/dynamic-ring-decision-coverage-plan-result.md`.

### Read on the admitted instances (defect queue item 30) — 12 Nov 2026

The generator now emits these rows as `ClaimT` with the same four bounds (`scripts/formalize.py`, `CLAIM_ADMITTED_FAMILIES`): a `Claim` read its memory and time bounds, and any agent or colour bound that reads the instance, on **every** world of the model, the non-admitted ones included.  The proofs of the rows booked PROVED carry over unchanged by `Claim.claimT_of_admitted` (`Formalization/TeamFromInstance.lean`; on the admitted instances the team of the run is the algorithm's and the colours do not depend on the instance); no booking changed.  Rows: `obligation_DiLuna2020Dynamic_ring_0`.


## Variants with no model (12 Nov 2026, defect queue item 38)

Since 12 Nov 2026 the generator gives no model to a variant whose effective value of an axis is one the engine carries but never reads (`UNIMPLEMENTED_VALUES` in `scripts/generate_models.py`; assumption audit of 12 Nov 2026, item 11).  Every obligation of such a variant is stated only; the theorems that used its model were removed (a `True` placeholder or a congruence between models).  This table overrides the rows above.

| Obligation | Variant | Status |
|---|---|---|
| `obligation_Gotoh2021Dynamic_temporal_0` | `temporal` | PROVED (`RowsTemporal.obligation_Gotoh2021Dynamic_temporal_0_at_model`) — hub task 7677, accepted 29 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — bound 29 Dec 2026 to `model_temporal` (`Survey/DynamicExploration/TemporalModel.lean`, hub tasks 63 and 842), `Q := TemporalBudget.temporalQuantities`. [Gotoh2021Dynamic] Thm 5, p. 7; proof task 7677. NOT STATED: per-graph 2η(G)+1, Ssync with eventual transport, O(log δ_v)-bit whiteboards; proof submitted 29 Dec 2026 (hub task 7677: `RowsTemporal.obligation_Gotoh2021Dynamic_temporal_0_at_model`, MobilityMatters/Survey/DynamicExploration/Rows/Temporal.lean; independent automated review ok; coordinator acceptance pending) |
| `obligation_lb_Gotoh2021Dynamic_temporal_0` | `temporal` | PROVED (`TemporalLower.obligation_lb_Gotoh2021Dynamic_temporal_0_at_model`) — hub task 7678, accepted 29 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — bound 29 Dec 2026 to `model_temporal` (`Survey/DynamicExploration/TemporalModel.lean`, hub tasks 63 and 842), `Q := TemporalBudget.temporalQuantities`. Thm 3, p. 5; proof task 7678. NOT STATED: fewer than 2η agents. |
| `obligation_optimal_agents_temporal` | `temporal` | PROVED (`TemporalLower.obligation_optimal_agents_temporal_at_model`) — hub task 7678, accepted 29 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — bound 29 Dec 2026 to `model_temporal` (`Survey/DynamicExploration/TemporalModel.lean`, hub tasks 63 and 842), `Q := TemporalBudget.temporalQuantities`. Thm 6, p. 7: the conjunction of the two rows above. |


## Audit #218: ring and 1-interval (20 Nov 2026)

Ring: [DiLuna2020Dynamic] rows FAITHFUL and PROVED; the second precondition of its lower bound (n
unknown, Thm 2) is NOT STATED (every `model_ring` instance gives N). The three-agent rows of
[Mandal2023Live] and [Das2022Landmark] are NOT STATED (the model gives N and anonymous agents; the
sources have identifiers and no bound); follow-up F2. 1-interval: the three [Dobrev2020Exploration]
rows are NOT STATED: the model is static (GA-static-dynamics: `composeT` reads no dynamics axis), has
no collision feedback (GA-collisions) and no sense of direction (GA-ports); follow-up F1. Open
questions stay text (#347). Model notes: MODEL_NOTES of `ring` and `1-interval`; Goal.lean docstring
(contributor, owned file).

## Labelled dynamic rings (#384, 3 Dec 2026)

Hub task #384 (`Assemble/DynamicRing/Labelled.lean`, accepted `55011dec4`; comparison theorems with
`assemble` in `LabelledLegacy.lean` to keep `Claims/DynamicExploration/Ring.lean` acyclic) adds
the generalized readings `Reading.mandal`, `Reading.das` and `Reading.diLunaUnknown`. Coordinator
step 2b (3 Dec 2026) wires `obligation_Mandal2023Live_ring_1` (R2, [Mandal2023Live] Thm IV.8) and
`obligation_Das2022Landmark_ring_2` (R3, [Das2022Landmark] Thm 5) into
`Claims/DynamicExploration/Ring.lean` via `RESULT_RESTATED`, and records R4b
(`statement_DiLuna2020Dynamic_thm2`, [DiLuna2020Dynamic] Thm 2, `n` unknown) and [Mandal2023Live]
Thm III.2 (`statement_Mandal2023Live_thm_III_2`, two labelled robots) — all **STATED ONLY**.
`model_ring` and the proved [DiLuna2020Dynamic] rows (`RingCoverageRows`, `RingRows`) are unchanged;
`ThreeAgentRows.three_agents_of_two_known_N` remains a remark over `model_ring`, not a row proof.
