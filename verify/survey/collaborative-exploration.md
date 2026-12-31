# Collaborative exploration: the obligations of the family

The family `collaborative-exploration` of the survey: **11 variants**, and the
obligations that the survey records for them.  The goal of the family, the two
readings of it, the measures of the family (time, memory, team size, competitive
ratio) and the defaults of the family are in
`MobilityMatters/Survey/CollaborativeExploration/Goal.lean`; the **models** of the
variants are in `MobilityMatters/Survey/CollaborativeExploration/Models.lean`
(`model_<variant>`, checked by `model_<variant>_assumptions`), and the obligations
are settled, as far as the models allow, in
`MobilityMatters/Survey/CollaborativeExploration/Proofs.lean`.

**Status line.**  The goal of the family is in place: `Explores` and
`ExploresWithReturn` are stated **once**, on top of `MobilityMatters.Common.Goals`
and `MobilityMatters.Common.Round`, and they are read off the survey's own
specification `MobilityMatters.Specs.TeamExploresBy`.  The eleven **models** of the
family are generated, and the twenty-five obligations of the family are stated over
them in `Claims.lean`.  The models have been **repaired**
(`MobilityMatters/Assemble/GraphAgents.lean`): the labels of the agents are part of the
instance and readable by the agent itself, the time measure is the number of rounds until
the goal holds, the faulty variants have a real fault budget, the two asynchronous
variants are read with the **shared ASYNC bridge** (a fair schedule; the frozen execution
is not admitted), and the disconnected degenerate instance is not an instance of the
variants.  The obligations are **re-applied** to the repaired models:

* **the eleven previously booked tree results are STATED ONLY** for their time bounds.
  `TeamShapes.lean` still proves uniform exploration for every positive team, but no
  longer presents that qualitative fact as a proof of the new bounded obligations;
* **rooted depth, total moves and the offline optimum** now have an explicit
  family-specific interface and a graph-agent interpretation. Asynchronous move
  bounds quantify sequential fair executions and count the traversals of all agents;
* **the time measure of the family has been repaired** (5 Nov 2026,
  `Assemble/GraphAgents.lean`, `GraphAgentGoal.holdsAt`): the round-level reading of the
  goal was the execution-level `collaborativeExplorationRead e`, which does not read the
  round, so the time of **every** algorithm that meets the goal was `0` -- every time upper
  bound of the family (rows 7, 9, 13, 19, 20, 22) was *trivially* true and every time lower
  bound degenerate.  It is now `Specs.TeamExploresBy (agentPosition e) t`; the time of the
  witness on the two-node path is at least one round (`sync_tree_variants_time_pos`).  The
  arm is read by this family only;
* **two rows of `anonymous-n-agents` are PROVED** — 6 Nov 2026 (rows 19 and 21,
  `Survey/CollaborativeExploration/GroupDFSTransfer.lean`): the rooted group DFS of dispersion
  runs in the same engine, and with `k = n` a dispersed team has visited every node, so it
  meets the `O(log n)`-bit, `O(m)`-round claim of [Augustine2018Tradeoffs]; it also makes the
  `Ω(n)` distance lower bound non-vacuous;
* **two rows of the large-team variants are PROVED (WEAKENED)** — 6 Nov 2026 (rows 17 and
  18, the same file): the group DFS also explores when `n ≤ k` (the abstract run of
  `Dispersion/GroupDFSRun.lean` no longer assumes `k ≤ n`; `Run.reach_or_full`), which meets
  the generated statements, whose time slot is `Bound.finite` (the source's `γ` bound is lost
  by the generator);
* **row 7 (`tree-silent`, [Fraigniaud2006Collective], `O(k)`-competitive) is PROVED** — 6 Nov
  2026 (`Survey/CollaborativeExploration/TreeSilentCompetitive.lean`): the single CHOOSE-NEXT
  traversal takes `≤ 2 (n − 1)` rounds and `n − 1 ≤ k · opt` for every offline plan from the
  root;
* the other **results** (rows 1–6, 10–12, 14–16, 20, 23), **two lower bounds** and **four
  optimality claims**
  stay **STATED ONLY**. The input team is no longer fixed: the bounds range over the
  teams admitted by the variant, and the `Ω` shapes require growth. The finite-memory,
  communication and node-identifier gaps remain. See each row;
* the **eight open questions** are placeholders in `Claims.lean` (`True`): the generator
  are still recorded as text only; `Proofs.lean` discharges the placeholder propositions,
  not the research questions.

No refutation of a survey claim is recorded: a refutation that comes from the *shape* of
a model is not a result, and the library has no theorem that refutes a claim of this
family.

* `STATED ONLY` — the obligation is stated in `Claims.collaborative_exploration` and
  is not discharged; the model of the variant cannot settle it (yet).
* `PROVED (VACUOUS)` — the obligation is discharged over the model of its variant,
  but the discharge is **vacuous**: the hypothesis of the bound ("the algorithm
  meets the goal in **every** instance it admits") is unsatisfiable in the model, so
  the proof establishes nothing about the survey's bound.  The theorems are named
  `..._vacuous` (the rule of the coordinator's update of 21 October 2026).
* `NEGATION PROVED` — the obligation is refuted by a **theorem of the library** (not
  by the shape of the model).
* `PROVED (GENERATOR LOST THE TIME BOUND)` — one uniform program solves the
  generated obligation for all admitted positive teams, but the generated obligation
  omits the survey's time bound.
* `STATED ONLY (…)` — not discharged; the qualifier names the reason (a degenerate shape, a
  mis-transcription by the generator, or a gap of the model), and the row says it.
* `PENDING model` — the obligation needs a component that exists nowhere yet, so it
  cannot be stated over a model even when the model is written.

The tracker `verify/survey/STATUS.md` counts the *results* of the family (18); this
file lists every Lean obligation of the family: 18 results, 3 lower bounds and 4
optimality claims, and the 8 open questions.

## The goal of the family, once

The family has **no** goal axis: the eleven variants ask for the same thing -- the
team must **visit every node**.  The literature phrases that thing in two ways, and
`MobilityMatters/Survey/CollaborativeExploration/Goal.lean` gives one Lean definition
for each.

| reading | the Lean definition | where it is used |
|---|---|---|
| the team visits every node | `Survey.CollaborativeExploration.Explores` (the spec predicate `Specs.TeamExploresBy`) | every variant |
| the team visits every node **and** comes back to the root | `Survey.CollaborativeExploration.ExploresWithReturn` | the variants of [Fraigniaud2006Collective] and [Cosson2023BFDN], whose algorithms return to the root |

`Explores` is the exploration goal of the shared layer
(`Goals.Exploration`) read on the run of the team, and the goal is read on the
configurations of the Look–Compute–Move engine as `ExecutionExplores`.

## The measures

| measure | the Lean definition | where it is defined |
|---|---|---|
| time (rounds until every node is visited) | `Survey.CollaborativeExploration.ExplorationTime` | `Survey/CollaborativeExploration/Goal.lean` |
| cost of the asynchronous variants (total number of moves) | `Survey.CollaborativeExploration.MoveCount` | `Survey/CollaborativeExploration/Goal.lean` |
| memory (bits per agent) | `Survey.CollaborativeExploration.MemoryBits` (the general measure `MobilityMatters.Common.bits`) | `Survey/CollaborativeExploration/Goal.lean`, `Common/Memory.lean` |
| team size `k` | `Survey.CollaborativeExploration.TeamSize`; the values of the axis are `Problems.TeamAny`, `Problems.TeamEqN`, `Problems.TeamLarge` | `Survey/CollaborativeExploration/Goal.lean`, `Problems/Exploration.lean` |
| exact offline synchronous optimum | `CollaborativeExploration.offlineTime` | `Assemble/CollaborativeExploration.lean` |
| rooted depth and total traversals | `CollaborativeExploration.depth`, `CollaborativeExploration.moveBound` | `Assemble/CollaborativeExploration.lean` |

## The defaults and the ignored axes

The **standard variant** of the family is `tree-global` (the one the survey marks
`standard`): a static undirected graph, labelled nodes, global communication,
synchronous rounds, a tree, and any team.  Its assumptions are
`Survey.CollaborativeExploration.standardAssumptions`, and they are checked against
the generated `Claims.collaborative_exploration.assumptions_tree_global`
(`standardAssumptions_agrees_with_claims`).

The **ignored axes** of the family are `count`, `ids`, `faults` and `initial`
(`Survey.CollaborativeExploration.ignoredAxes`); the values the family's statement
fixes them at are in `Survey.CollaborativeExploration.fixedAssumptions` (`ids =
unique`: the agents are distinguishable; `faults = none`; `initial = rooted`: all the
agents start at the root; the number of agents is the family's own `team` axis).

## The components of the variants

| assumption value | the Lean component | file |
|---|---|---|
| dynamics = static | `Graphs.Static` | `Graphs/Dynamics.lean` |
| direction = undirected | `Graphs.Undirected` | `Graphs/Dynamics.lean` |
| topology = tree | `Graphs.IsTreeTopology` | `Graphs/Dynamics.lean` |
| topology = arbitrary (level 0) | `Graphs.ArbitraryTopology` | `Graphs/Dynamics.lean` |
| node-ids = labelled | `Graphs.LabelledNodes` (assumption only: the view carries no node identifier, 5 Nov 2026) | `Graphs/Agents.lean` |
| node-ids = anonymous (level 0) | `Graphs.PortNumbering` | `Graphs/Agents.lean` |
| communication = global | `Graphs.globalReadable` (assumption only: the engine's view is the co-located one, 5 Nov 2026) | `Graphs/Agents.lean` |
| communication = local | `Graphs.localReadable` | `Graphs/Agents.lean` |
| communication = none (level 0) | `Graphs.silentView` | `Graphs/Agents.lean` |
| node-memory = whiteboard | `Graphs.Whiteboards` (the content is the adversary's choice in each round; the agents read it and cannot write it, 5 Nov 2026) | `Graphs/Agents.lean` |
| node-memory = none (level 0) | `Graphs.NoWhiteboard` | `Graphs/Agents.lean` |
| timing = sync | `Schedule.AgentSync` | `Common/Schedule.lean` |
| timing = async (level 0) | `Schedule.AgentAsync` | `Common/Schedule.lean` |
| team = any | `Problems.TeamAny` | `Problems/Exploration.lean` |
| team = k-eq-n | `Problems.TeamEqN` | `Problems/Exploration.lean` |
| team = large | `Problems.TeamLarge` | `Problems/Exploration.lean` |
| the goal of the family | `Specs.TeamExploresBy`, read as `Explores` and `ExploresWithReturn` | `Specs/Graphs.lean`, `Survey/CollaborativeExploration/Goal.lean` |
| the model of each variant | `model_<variant>`, `model_<variant>_assumptions` | `Survey/CollaborativeExploration/Models.lean` |
| the agents' Look–Compute–Move system | `Graphs.AgentsRound.agentSystem` | `Graphs/AgentsRound.lean` |
| the asynchronous execution (cost in moves) | sequential fair executions with total agent traversals | `Assemble/CollaborativeExploration.lean` |

## The obligations

One row per obligation of `MobilityMatters.Formalization.Claims.collaborative_exploration`,
re-applied to the **repaired** models.

| # | variant | obligation | kind | paper | the bounds of the survey | status | what the file proves |
|---|---|---|---|---|---|---|---|
| 1 | `tree-global` | `obligation_Fraigniaud2006Collective_tree_global_0` | result | [Fraigniaud2006Collective] | time O(D + n/\log k) | PROVED (`Fraigniaud.obligation_Fraigniaud2006Collective_tree_global_0`) — hub task 6291, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 183): shape FAITHFUL to Fraigniaud Lemma 3.3 p.170 / Thm 4.1 p.175. Deviation GA-global resolved by hub task 362 (26 Nov 2026): global communication is read with the global view (every agent reads every other agent's lights); no whiteboards; the shared map must be kept in the lights. Open in the model. The upper rows count only at `measures axes_tree_global` (pinned, `_at_model`, `Previews/CollaborativeExploration/TreeLower/TreeGlobal`) | The regenerated statement bounds rounds by O(D + n/log k). The qualitative CHOOSE-NEXT proof does not establish this collaborative speedup. |
| 2 | `tree-global` | `obligation_Cosson2023BFDN_tree_global_1` | result | [Cosson2023BFDN] | time \tfrac{2n}{k}+D^2(\min\{\log\Delta,\log k\}+2) | PROVED (`Bfdn.obligation_Cosson2023BFDN_tree_global_1_at_model`) — hub task 6289, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 183): shape FAITHFUL to BFDN Thm 1 p.4. Deviation GA-global resolved by hub task 362 (26 Nov 2026): global communication is read with the global view (every agent reads every other agent's lights); no whiteboards; the shared map must be kept in the lights. Open in the model. The upper rows count only at `measures axes_tree_global` (pinned, `_at_model`, `Previews/CollaborativeExploration/TreeLower/TreeGlobal`) | The regenerated statement bounds rounds by O(n/k + D²(min(log Δ, log k)+2)); the paper’s collaborative algorithm is not formalised. |
| 3 | `tree-global` | `obligation_Cosson2024Mining_tree_global_2` | result | [Cosson2024Mining] | time \tfrac{2n}{k}+O(k^{\log_2 k-1}D) | PROVED (`Mining.obligation_Cosson2024Mining_tree_global_2_at_model`) — hub task 6292, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 183): shape FAITHFUL to Mining Thm 1.1 p.3. Deviation GA-global resolved by hub task 362 (26 Nov 2026): global communication is read with the global view (every agent reads every other agent's lights); no whiteboards; the shared map must be kept in the lights. Open in the model. The upper rows count only at `measures axes_tree_global` (pinned, `_at_model`, `Previews/CollaborativeExploration/TreeLower/TreeGlobal`); proof submitted 23 Dec 2026 (hub task 6292: `Mining.obligation_Cosson2024Mining_tree_global_2_at_model`, MobilityMatters/Survey/CollaborativeExploration/Rows/TreeGlobal/Mining.lean; independent automated review ok; coordinator acceptance pending) | The regenerated statement bounds rounds by O(n/k + k^(log₂ k−1)D), using the real exponent. No proof of this bound is formalised. |
| 4 | `tree-global` | `obligation_Cosson2024Potential_tree_global_3` | result | [Cosson2024Potential] | time \tfrac{2n}{k}+O(kD) | PROVED (`Potential.obligation_Cosson2024Potential_tree_global_3`) — hub task 6290, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 183): shape FAITHFUL to Potential Thm 4.2 p.18. Deviation GA-global resolved by hub task 362 (26 Nov 2026): global communication is read with the global view (every agent reads every other agent's lights); no whiteboards; the shared map must be kept in the lights. Open in the model. The upper rows count only at `measures axes_tree_global` (pinned, `_at_model`, `Previews/CollaborativeExploration/TreeLower/TreeGlobal`) | The regenerated statement bounds rounds by O(n/k + kD). The qualitative CHOOSE-NEXT proof is insufficient. |
| 5 | `tree-global` | `obligation_Cosson2026Polylog_tree_global_4` | result | [Cosson2026Polylog] | time \tfrac{2n}{k}+O(D\log^2 k) | PROVED (`Polylog.obligation_Cosson2026Polylog_tree_global_4_at_model`) — hub task 6293, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 183): shape FAITHFUL to Polylog Thm 1.2 p.2, preprint. Deviation GA-global resolved by hub task 362 (26 Nov 2026): global communication is read with the global view (every agent reads every other agent's lights); no whiteboards; the shared map must be kept in the lights. Open in the model. The upper rows count only at `measures axes_tree_global` (pinned, `_at_model`, `Previews/CollaborativeExploration/TreeLower/TreeGlobal`); proof submitted 23 Dec 2026 (hub task 6293: `Rows.Polylog.obligation_Cosson2026Polylog_tree_global_4_at_model`, MobilityMatters/Survey/CollaborativeExploration/Rows/TreeGlobal/Polylog.lean; independent automated review ok; coordinator acceptance pending) | The regenerated statement bounds rounds by O(n/k + D log² k). The collaborative algorithm is not formalised. |
| 6 | `tree-whiteboards` | `obligation_Fraigniaud2006Collective_tree_whiteboards_0` | result | [Fraigniaud2006Collective] | time O(D + n/\log k) | NOT STATED — 19 Nov 2026 (hub task 184): no model; agent-written whiteboards are not assembled (engine finding GA-wb, planned #365). [Fraigniaud2006Collective] Thm 4.1 p.175; the shape is faithful; restate unchanged after #365. Before: STATED ONLY | The regenerated statement bounds rounds by O(D + n/log k); the whiteboard algorithm is not formalised. |
| 7 | `tree-silent` | `obligation_Fraigniaud2006Collective_tree_silent_0` | result | [Fraigniaud2006Collective] | time O(k)\cdot\text{optimal} | PROVED — 6 Nov 2026. FAITHFUL (audit #184); labelled nodes are richer than the source's anonymous ones (MODEL_NOTES, ruling (7)) | `TreeSilentCompetitive.obligation_Fraigniaud2006Collective_tree_silent_0_cn` (`Survey/CollaborativeExploration/TreeSilentCompetitive.lean`), over the generated `model_tree_silent` with the measures the assembler supplies (`Assemble.CollaborativeExploration.measures`: `offlineTime` is the exact offline optimum of the `k` rooted agents), the generated `CompetitiveUpper` exactly, with `C = 2`. The program is the single depth-first traversal that [Fraigniaud2006Collective] use as the baseline: every agent runs CHOOSE-NEXT (`TeamShapes.cnU`, reads nothing but its own entry port, so it is admissible without communication), time `≤ 2 (n − 1)` (`TreeClaims.cnTeam_time_le_two_n`). The optimum exists (the CHOOSE-NEXT walk is an offline plan, `cnPlan`), and an offline plan of `k` agents from one node visits at most `1 + k · T` nodes by the round `T` (`card_le_of_offlineBound`), so `2 (n − 1) ≤ 2 · k · opt`; the zero optimum (`n = 1`) gives time `0`. Before: STATED ONLY (the offline comparison was missing). |
| 8 | `tree-silent` | `obligation_lb_Fraigniaud2006Collective_tree_silent_0` | lower bound | [Fraigniaud2006Collective] | time: at least \Omega(k)\cdot\text{optimal} | PROVED — 12 Nov 2026 (re-proved with **node labels in the view**: audit item 3 fixed in the engine, `NodeIdsOk`; the agents of `tree-silent` read the label of their node, the hard tree's labels are the codes of its carrier nodes, fixed before the tree is completed, so the dummy of a prefix and the completed tree show the same labels — `TreeSilentHardTree.LocalPorts.lab`, `TreeSilentAdversary.hardLab`). Between: PROVED (WEAKENED: ANONYMOUS NODES) (audit 12 Nov 2026). FAITHFUL (audit #184); labelled nodes are richer than the source's anonymous ones (MODEL_NOTES, ruling (7)) | **10 Nov 2026:** `TreeSilentRows.row8` (`Survey/CollaborativeExploration/TreeSilentRows.lean`): `TreeSilentLower.competitiveLower_countBlind`, constant 20, for the count-blind class; hard tree with k+1 children per main-branch level chosen after the solo runs of the k robots, integer potential in place of Chernoff (`proof/silent-tree-lower-design.md`, `proof/tree-silent-count-blind-adversary.md`); offline optimum positive and at most 4k (`hard_opt`). Non-vacuity: `countBlindClass_met`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: **6 Nov 2026, the precondition is in the statement** (`PROGRAM_CLASS` of `scripts/formalize.py`, `proof/generator-preconditions-2026-11-06.md`): the row is now `CompetitiveLower (M.onPrograms programs) (measures.onPrograms programs)`, over a class of programs supplied by the binding, and the binding is `TreeSilentPrecondition.row8_statement` with `programs := countBlindClass` (the count-blind uniform programs of `model_tree_silent`). **Non-vacuous**: row 7's solver is in the class (`TreeSilentPrecondition.countBlindClass_met`, CHOOSE-NEXT: `Model.ProgramsMet`). No proof of the restricted bound yet: [Fraigniaud2006Collective] Theorem 5.1 is not formalised. Before (same day): the precondition was only a comment, and the unrestricted statement ranged over count-reading programs the source does not cover; The generated statement is `CompetitiveLower` over **every** admitted algorithm; the survey's precondition is only a comment. The model's `communication = none` is the atlas's level 0 ("only see how many agents are co-located", `Graphs.silentView`): `GraphUniformProgram.Silent` hides the co-located memories and keeps their number (`GraphUniformView.extra`). [Fraigniaud2006Collective], Theorem 5.1, is for robots "oblivious of each other" (§1.1), so it does not cover the generated statement. `TreeSilentPrecondition.tree_silent_admits_count_readers` (`Survey/CollaborativeExploration/TreeSilentPrecondition.lean`) checks both sides: the model admits a silent program that reads the count (`countReader`), and the solver of row 7 is count-blind (`cnUniform_countBlind`). The source's tree (levels of `k + 1` children, one main node per level) is no obstacle to agents that sense counts (informal): each agent probes the child numbered by its label; the finder signals its label to the others at the parent in `O(log k)` rounds by presence and absence; the others accumulate it in their entry port. That is `O(k log k)` rounds against an optimum of `Θ(k)`. Whether `Ω(k)` holds for count-sensing agents is open here. Fix: carry the precondition as a class of algorithms (`TreeSilentPrecondition.CountBlind`), as `QUESTION_ON` does for instances; the restricted row is non-vacuous by row 7. |
| 9 | `tree-silent` | `obligation_optimal_time_tree_silent` | optimality | — | time (tight) | PROVED — 12 Nov 2026 (the lower half, row 8, re-proved with node labels in the view; the upper half, row 7, unchanged: its program does not read the labels). Between: PROVED (WEAKENED: ANONYMOUS NODES, lower half) (audit 12 Nov 2026). FAITHFUL (audit #184); labelled nodes are richer than the source's anonymous ones (MODEL_NOTES, ruling (7)) | **10 Nov 2026:** `TreeSilentRows.row9`: row 7 (upper half) and row 8 (lower half, count-blind class). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: **6 Nov 2026:** the lower half is now row 8 restricted to the class (`CompetitiveUpper M measures ∧ CompetitiveLower (M.onPrograms programs) (measures.onPrograms programs)`); bound as `TreeSilentPrecondition.row9_statement` (`programs := countBlindClass`). The upper half is row 7 (PROVED), the lower half is open. Before: The generated tightness statement is the conjunction of rows 7 and 8. The upper half is proved (row 7, 6 Nov 2026). The lower half is row 8, whose precondition the generator dropped. |
| 10 | `tree-async-global` | `obligation_Cosson2023BFDN_tree_async_global_0` | result | [Cosson2023BFDN] | time 2n+kD^2(\log k+2) | PROVED (`Bfdn.obligation_Cosson2023BFDN_tree_async_global_0_at_model`) — hub task 6303, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 182): shape FAITHFUL to Cosson2023BFDN Prop. 6 p.13; deviation GA-global resolved by hub task 362 (26 Nov 2026): global communication is read with the global view (every agent reads every other agent's lights); no whiteboards. Open in the model | The generated statement bounds the moves granted by the adversary by 2n + O(kD²(log k+2)) over every sequential fair schedule; the move measure was repaired on 6 Nov 2026 (§ *Total moves are activations*): `Assemble.CollaborativeExploration.moves` now charges every activation, as the sources do, instead of only position changes. Under the old measure, a program in which the agent of label 0 runs CHOOSE-NEXT and the others stay would have met it with 2(n − 1); under the source's cost it does not, because the adversary may grant the staying agents arbitrarily many moves first. BFDN (Proposition 6, adversarial break-downs) is not formalised. |
| 11 | `tree-async-global` | `obligation_Cosson2024Potential_tree_async_global_1` | result | [Cosson2024Potential] | time 2n+O(k^2D) | PROVED (`Polylog.obligation_Cosson2024Potential_tree_async_global_1_at_model`) — hub task 6302, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: proved with the polylog program and log^2 k ≤ 4k; the potential strategy of the source is not formalised. Earlier: STATED ONLY (hub task 182): shape FAITHFUL to Cosson2024Potential Thm 4.1 p.18; deviation GA-global resolved by hub task 362 (26 Nov 2026): global communication is read with the global view (every agent reads every other agent's lights); no whiteboards. Open in the model | The generated statement bounds the moves granted by the adversary by 2n + O(k²D); the move measure was repaired on 6 Nov 2026 (§ *Total moves are activations*): `Assemble.CollaborativeExploration.moves` now charges every activation, as the sources do, instead of only position changes. The label-0 program does not meet it under the repaired measure (as row 10). The algorithm of [Cosson2024Potential] (tree-mining reduction) is not formalised. |
| 12 | `tree-async-global` | `obligation_Cosson2026Polylog_tree_async_global_2` | result | [Cosson2026Polylog] | time 2n+O(kD\log^2 k) | PROVED (`Polylog.obligation_Cosson2026Polylog_tree_async_global_2_at_model`) — hub task 6302, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 182): shape FAITHFUL to Cosson2026Polylog Thm 1.1 p.2 (preprint); deviation GA-global resolved by hub task 362 (26 Nov 2026): global communication is read with the global view (every agent reads every other agent's lights); no whiteboards. Open in the model | The generated statement bounds the moves granted by the adversary by 2n + O(kD log² k); the move measure was repaired on 6 Nov 2026 (§ *Total moves are activations*): `Assemble.CollaborativeExploration.moves` now charges every activation, as the sources do, instead of only position changes. The label-0 program does not meet it under the repaired measure (as row 10). The paper's algorithm and bound are not formalised. |
| 13 | `tree-async-global` | `obligation_optimal_time_tree_async_global` | optimality | — | time (tight) | PROVED (`RowsTreeAsyncGlobal.obligation_optimal_time_tree_async_global_at_model`) — hub task 405, accepted 28 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: moves are activations until every node is occupied once, a goal that ends before the sources' visits; the program gets a degree bound and sees `arrival` ports; the lower half speaks of arbitrarily large teams. Earlier: STATED ONLY (hub task 182): upper half as row 12, lower half as row 32; the row itself is not booked yet, hub task 405 | The generated statement is the upper bound of row 12 and `MoveRegretLower` (log² k · (n + kD) ≤ C · moves + C on arbitrarily large teams). Each half is proved on its own (upper: row 12; lower: row 32); the conjunction is hub task 405. Under the old measure the lower half was **false in the model**: the label-0 program costs 2(n − 1) position changes, against the Ω(log² k) regret of [Cosson2025Asynchronous], Theorem 3.2, so the row could not be settled faithfully; the move measure was repaired on 6 Nov 2026 (§ *Total moves are activations*): `Assemble.CollaborativeExploration.moves` now charges every activation, as the sources do, instead of only position changes. |
| 14 | `tree-async-whiteboards` | `obligation_Cosson2025Asynchronous_tree_async_whiteboards_0` | result | [Cosson2025Asynchronous] | time 2n+O(k^2 2^k D) | NOT STATED (hub task 182): no model (node-memory = whiteboard not assembled; the board is adversary-written, engine finding GA-wb; planned #365); shape FAITHFUL to Cosson2025Asynchronous Thm 3.1 p.7; restate after #365. The note's O(k/log k)-competitive variant is Thm 3.1's second half (Lemma 3.3 p.8) | The generated statement bounds the moves granted by the adversary by 2n + O(k²2^kD); the move measure was repaired on 6 Nov 2026 (§ *Total moves are activations*): `Assemble.CollaborativeExploration.moves` now charges every activation, as the sources do, instead of only position changes. In DACTE (rule S4) the selected robot must move to a neighbour, so the label-0 program is not even an algorithm of the source. The distributed algorithm of Theorem 3.1 is not formalised. |
| 15 | `tree-n-agents` | `obligation_Disser2020General_tree_n_agents_0` | result | [Disser2020General] | time D^2 | PROVED (`RowsTreeNAgents.obligation_Disser2020General_tree_n_agents_0`) — hub task 1649, accepted 8 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task #362, 26 Nov 2026: the proof was over the local view of a global-communication variant and is withdrawn; global variants now read the global view). Before: PROVED (`RowsTreeNAgents.obligation_Disser2020General_tree_n_agents_0`) (restricted: at the _at_model pin; GA-global (#362)) — hub task 407, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; accepting commit 6d716c68). Earlier: STATED ONLY. FAITHFUL up to GA-global (global read as local, #362): Disser's BFS uses the shared map; expected true in the model by [Augustine2018Tradeoffs] Thm 6 p.12 (local, O(D²) dispersion), E3 caveat as #180 (2), argued (hub task 184). Counts only at its `_at_model` pin (`Previews/CollaborativeExploration/TreeLower/TreeNAgents`) | The regenerated statement bounds rounds by O(D²) with k=n. The existing O(n) bound does not imply it, for example on shallow trees. |
| 16 | `graphs-global` | `obligation_Cosson2023BFDN_graphs_global_0` | result | [Cosson2023BFDN] | time \tfrac{2n}{k}+D^2(\min\{\log\Delta,\log k\}+2) | NOT STATED (hub task 181, ruling of 19 Nov 2026; withdrawn, `RESULT_NOT_STATED`): shape FAITHFUL to [Cosson2023BFDN] Prop. 7 p.14 (n = edges, D = radius from the origin), but its robots know their distance to the origin (map-type knowledge, GA-map) and BFDN p.14 says the guarantees do not generalise to graphs without it; communication is read with the global view since hub task 362 (GA-global resolved). Restate after planned 366 (distance value). | No declaration since hub task 181 (the reason is a comment block in the claims file). |
| 17 | `large-global` | `obligation_Dereniowski2015Fast_large_global_0` | result | [Dereniowski2015Fast] | time D(1+\tfrac{1}{\gamma-1}+o(1)) | NOT STATED (hub task 181; withdrawn, `RESULT_NOT_STATED`): [Dereniowski2015Fast] Thm 3.3 p.46 needs global communication (given by the global view since hub task 362) and known n (GA-known-n); with global read as local, as before #362, it was false for c > 2 by Thm 4.1 (ii) p.47 (argued, not Lean-checked). Was PROVED (WEAKENED, time `Bound.finite`) by `GroupDFSTransfer.obligation_Dereniowski2015Fast_large_global_0_dfs`, removed with the row. Restate after planned 141 (known n). | No declaration since hub task 181; `GroupDFSTransfer.dfs_solves_large` (the group DFS explores every admitted large-team instance) remains. |
| 18 | `large-local` | `obligation_Dereniowski2015Fast_large_local_0` | result | [Dereniowski2015Fast] | time D(1+\tfrac{2}{\gamma-1}+o(1)) | NOT STATED (hub task 181, option B; withdrawn): the constant 1 + 2/(c-1) of Thm 3.3/2.5 needs known n (GA-known-n); n unknown would be stronger than the source (Thm 3.4 gives O(D), the optimality row 31). Was PROVED (WEAKENED) by `GroupDFSTransfer.obligation_Dereniowski2015Fast_large_local_0_dfs`, removed. Restate after planned 141. | No declaration since hub task 181 (as row 17). |
| 19 | `anonymous-n-agents` | `obligation_Augustine2018Tradeoffs_anonymous_n_agents_0` | result | [Augustine2018Tradeoffs] | memory O(\log n); time O(m) | PROVED — 6 Nov 2026 | `GroupDFSTransfer.obligation_Augustine2018Tradeoffs_anonymous_n_agents_0_dfs`, over the generated `model_anonymous_n_agents`, as generated (`ClaimT`, team class `k ≥ 1`, memory `≤ 4 log₂ n + 4`, time `≤ 4 m + 4`, uniform). The program is the rooted **group DFS** of dispersion (`Dispersion.GroupDFS.dfsProgram`), run in the same graph-agent engine: an admitted instance here (`k = n`) is admitted for the dispersion axes `axD` (the same axes with `count = k-le-n`), the start, the timing and the execution condition are the same (`execOk_D`), so the agents are dispersed by round `4 m + 3` (`GroupDFSRows.dfs_run_final`), and `n` agents on distinct nodes of `n` nodes have visited every node (`explores_within`). This is the survey's transfer ("any dispersion algorithm with `k = n` solves `n`-agent exploration"). Before: STATED ONLY (the dispersion transfer was not formalised in this engine). |
| 20 | `anonymous-n-agents` | `obligation_Kshemkalyani2025Almost_anonymous_n_agents_1` | result | [Kshemkalyani2025Almost] | memory O(\log n); time O(n) | PROVED — 6 Nov 2026 | `CoverDFSTransfer.obligation_Kshemkalyani2025Almost_anonymous_n_agents_1_cover` proves the exact generated claim: the uniform covering DFS disperses the `n` agents by `48n + 12` rounds, so every node has been visited; memory is at most `64 log₂ n + 256` bits. The memory proof bounds stored ports by actual node degrees even if the port type is oversized. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Before: STATED ONLY. |
| 21 | `anonymous-n-agents` | `obligation_lb_Kshemkalyani2019Efficient_anonymous_n_agents_0` | lower bound | [Kshemkalyani2019Efficient] | time: at least \Omega(n) | PROVED — 6 Nov 2026 | `GroupDFSTransfer.obligation_lb_Kshemkalyani2019Efficient_anonymous_n_agents_0_ring`, over the generated model, as generated (`NeedsOmegaTimeT` with the growth clause, `c = 2` for every program): on the ring of `N + 3` nodes with its `N + 3` agents rooted at node `0` (`ringInst_okC`), after `r` synchronous rounds every agent is within distance `r` of node `0` (`RingTimeLower.run_pos_near`), so at most `2 r + 1` nodes are visited (`card_le_of_explored`) and `n ≤ 2 · time + 2` (`instanceTime_ge_of_sync`). **Not vacuous**: the group DFS meets the goal on every admitted instance (row 19). Before: STATED ONLY (the distance argument was not transferred). |
| 22 | `anonymous-n-agents` | `obligation_optimal_time_anonymous_n_agents` | optimality | — | time (tight) | PROVED — 6 Nov 2026 | `CoverDFSTransfer.obligation_optimal_time_anonymous_n_agents_cover` combines row 20 with the non-vacuous Ω(n) lower bound of row 21. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Before: STATED ONLY. |
| 23 | `anonymous-small-team` | `obligation_Disser2019Pebbles_anonymous_small_team_0` | result | [Disser2019Pebbles] | memory O(1) bits each, O(\log\log n) agents; time n^{O(1)} | NOT STATED (hub task 180, ruling of 19 Nov 2026; withdrawn, `RESULT_NOT_STATED`): false in the model: Disser's automata read the entry port as input (§2.2.1 p.6), the engine charges it as program memory (D2, graphagents E6; star argument in #180's Step-2 note), and as generated the `.powTeam 2` label charge also made it false (D1, fixed: label space `.team`). Restate after follow-up F-a (a free entry port). |
| 24 | `anonymous-small-team` | `obligation_lb_Disser2019Pebbles_anonymous_small_team_0` | lower bound | [Disser2019Pebbles] | memory: at least \Omega(\log\log n) agents | PROVED (`RowsAnonymousSmallTeam.obligation_lb_Disser2019Pebbles_anonymous_small_team_0`) — hub task 402, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (D3, hub task 180: the engine view adds `arrival` and the co-located lights, so the trap construction of Thms 22-24 does not transfer as is; non-vacuous only since the `.team` label space of #180, D1 made it vacuously true) | Proved in the model by the entry-port charge (graphagents E6, #180 D2): one agent (C = 1) on the star with 2^L leaves (L = 2^M) needs L bits (`star_usedMemory_ge` / `star_bits_ge`, as `Survey/Exploration/TreesPerpetualLower.lean`), and O((log n)^(1-eps)) bits are fewer for large M. This is not the trap construction of [Disser2019Pebbles] Thms 22-24 (D3 left aside), so it does not certify the source's bound in its own model, where the entry port is free. Redo after follow-up F-a (a free entry port). |
| 25 | `anonymous-small-team` | `obligation_optimal_memory_anonymous_small_team` | optimality | — | memory (tight) | NOT STATED (hub task 180, ruling of 19 Nov 2026; withdrawn, `RESULT_NOT_STATED`): its upper half is row 23, false in the model (D2, D1); the lower half stays as row 24 (STATED ONLY, D3). |
| 26 | `tree-n-agents` | `obligation_lb_Disser2020General_tree_n_agents_1` | lower bound | [Disser2020General] | time: at least Ω(D), the distance bound (`NeedsOmegaTimeT M (fun w => measures.depth w)`) | PROVED (`RowsTreeNAgents.obligation_lb_Disser2020General_tree_n_agents_1`) — hub task 1526, accepted 6 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked 22 Dec 2026 after a scan of the library). Earlier: STATED ONLY (hub task #362, 26 Nov 2026: the proof was over the local view of a global-communication variant and is withdrawn; global variants now read the global view). Before: PROVED (`RowsTreeNAgents.obligation_lb_Disser2020General_tree_n_agents_1`) (restricted: at the _at_model pin; GA-global (#362)) — hub task 407, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; accepting commit 6d716c68). Earlier: STATED ONLY — 14 Nov 2026 | Hub task 40: new definition wired by review (`REVIEWED_LOWER_BOUNDS`); `D` is the rooted depth of the family's measures; source Section 1, p. 2. No proof asked. The `Θ(D)` time optimality of `large-global` and `large-local` is stated since the 2b of hub task 181 (rows 29, 31) on `LargeTeamClass` (`D n^c ≤ k`, c > 1): `team = large` alone (`n ≤ k`) would be false for `k = n` ([Disser2020General] Theorem 2.5). |
| 27 | `tree-global` | `obligation_lb_Disser2020General_tree_global_0` | lower bound | [Disser2020General] | time: at least $\Omega(\tfrac{\log k}{\log\log k}\,(\tfrac nk + D))$ | PROVED (`RowsTreeGlobal.obligation_lb_Disser2020General_tree_global_0`) — hub task 1526, accepted 6 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked 22 Dec 2026 after a scan of the library). Earlier: STATED ONLY (hub task #362, 26 Nov 2026: the proof was over the local view of a global-communication variant and is withdrawn; global variants now read the global view). Before: PROVED (`RowsTreeGlobal.obligation_lb_Disser2020General_tree_global_0`) (restricted: GA-global: lower bound over local programs only (#362)) — hub task 406, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; accepting commit 6d716c68). Earlier: STATED ONLY, emitted in #183 2b (from #53): `obligation_lb_Disser2020General_tree_global_0` := ∀ κ ≥ 1, `TreeRevelationLower` ([Disser2020General] Thm 2.1 p.4; C and N0 before κ, D before the strategy), pinned `_at_model`. Transfer to local programs argued, not Lean-checked (Disser p.2: labelled nodes make no difference; E4 `arrival`; degree bound). | The 2 - 1/k note ([Fraigniaud2006Collective] Thm 3.2 p.173) is text only. |
| 28 | `large-global` | `obligation_lb_Dereniowski2015Fast_large_global_0` | lower bound | [Dereniowski2015Fast] | time: at least $D(1+\tfrac1\gamma-o(1))$ | STATED ONLY (hub task #362, 26 Nov 2026: the proof was over the local view of a global-communication variant and is withdrawn; global variants now read the global view). Before: PROVED (`RowsLargeGlobal.obligation_lb_Dereniowski2015Fast_large_global_0`) (restricted: c >= 1 only; 0 < c < 1 not formalised (teams D n^c < n are not admitted under team = large); proved for the engine's local agents (GA-global)) — hub task 403, accepted 22 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY, emitted in #181 2b (from #53, `LARGE_TEAM_ROWS`): ∀ c ≥ 1, `LargeTeamDepthLower M measures 1 c` ([Dereniowski2015Fast] Thm 4.1 (i) p.47), pinned `_at_model` (`treeMeasures`, `Previews/CollaborativeExploration/TreeLower/LargeGlobal`). 0 < c < 1 NOT FORMALISED (not admitted under `team = large`); transfer to the engine's local programs argued, not Lean-checked. | No proof asked. |
| 29 | `large-global` | `obligation_optimal_time_large_global` | optimality | — | time (tight): $\Theta(D)$ | STATED ONLY, emitted in #181 2b: ∀ c > 1, `RoundUpperOn` on `LargeTeamClass` (Thm 3.4 p.46, local, n unknown) ∧ `NeedsOmegaTimeT` depth (distance bound); declared deviation GA-nbr-ids; pinned `_at_model` (`measures`). 0 < c < 1 NOT FORMALISED (not admitted under `team = large`); transfer to the engine's local programs argued, not Lean-checked. Hub task 362 (26 Nov 2026): the refutation of the upper half and the proof of the lower half below were over the co-located run and are withdrawn; the model now reads the global view, and neither half is established in it. Before: **Upper half FALSE in the model** (hub tasks 463/403, coordinator ruling of 22 Nov 2026, accepted in 871e1f2c): without neighbour identifiers (GA-nbr-ids; Dereniowski2015Fast reads them, §1.1 p.38, Lemma 3.1 p.45) and with global communication read as local (GA-global), a two-copy switched $K_{m,m}$ at c = 3/2 defeats every uniform program. Lean: `RowsLargeGlobal.obligation_optimal_time_large_global_false` (the negation of the row at its pin), from `LargeGlobalNbrIds.largeGlobal_roundUpperOn_false`, standard axioms. Lower half PROVED: `LargeGlobalDepthLower.largeGlobal_needsOmegaTimeT_depth` (hub task 462). Both withdrawn by #362 (follow-up: a global synchronous run). | No proof asked. |
| 30 | `large-local` | `obligation_lb_Dereniowski2015Fast_large_local_0` | lower bound | [Dereniowski2015Fast] | time: at least $D(1+\tfrac2c-o(1))$ | PROVED (`RowsLargeLocal.obligation_lb_Dereniowski2015Fast_large_local_0`) — hub task 404, accepted 28 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; goal of 28 Nov 2026: reach 50% proved). Earlier: STATED ONLY, emitted in #181 2b: ∀ c ≥ 1, `LargeTeamDepthLower M measures 2 c` (Thm 4.1 (ii) p.47, proof sketched p.48), pinned `_at_model` (`treeMeasures`, `TreeLower/LargeLocal`). 0 < c < 1 NOT FORMALISED (not admitted under `team = large`); transfer to the engine's local programs argued, not Lean-checked. | No proof asked. |
| 31 | `large-local` | `obligation_optimal_time_large_local` | optimality | — | time (tight): $\Theta(D)$ | STATED ONLY, emitted in #181 2b: as row 29 (Thm 3.4 p.46; GA-nbr-ids declared), pinned `_at_model`. 0 < c < 1 NOT FORMALISED (not admitted under `team = large`). **Upper half FALSE in the model** (hub tasks 467/469/478, coordinator ruling of 21 Nov 2026): without neighbour identifiers (GA-nbr-ids; Dereniowski2015Fast reads them, §1.1 p.38, Lemma 3.1 p.45) a two-copy switched $K_{m,m}$ at c = 3/2 defeats every uniform program (Lean: `CounterTEL.largeLocal_roundUpperOn_false`, standard axioms; to be moved into the library by hub task 404). Lower half: hub task 466 (done). Engine fix planned: #590. | No proof asked. |
| 32 | `tree-async-global` | `obligation_lb_Cosson2025Asynchronous_tree_async_global_0` | lower bound | [Cosson2025Asynchronous] | time: at least $\Omega(\log^2 k)\cdot(n+kD)$ | PROVED (`RowsTreeAsyncGlobalLower.obligation_lb_Cosson2025Asynchronous_tree_async_global_0_at_model`) — hub tasks 1180 and 7528, accepted 7 Dec 2026 and 28 Dec 2026 (Lean ddc1916de, 7a4d01e94; user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'); the row was stated in the generator on 28 Dec 2026 as `MoveRegretLower` (hub task 53). Caveat: the bound is proved for the occupancy goal of the model, with programs that see `arrival` ports; the hard tree for the traversal bound is an adaptation of BCR23 Sec. 3.6 to layered trees with unit edges | On arbitrarily large teams log² k · (n + kD) ≤ C · moves + C. It is the second half of row 13. |

### What the model can carry (6 Nov 2026)

The generated models use `GraphAgentsTeam.assembleT`. A single index-free program
must work for every admitted input team. The axes enforce the variant restrictions,
including `k = n` and the model's large-team condition. `ClaimT` bounds apply on
covered admitted instances; the `Ω` shapes require growth in their bound function.
The underlying engine still has finite-state programs and does not supply the source's
node identifiers or global view. The model lacks depth and competitive ratio measures,
so the tracker preserves the remaining transcription qualifications. The tree proof
uses a uniform CHOOSE-NEXT rule; the underlying fixed-team lemmas also give a
synchronous `2(n-1)` bound.

## The open questions

The generated propositions of `Claims.collaborative_exploration` are all `True`: the
generator could not state them in terms of a measure of the model -- the questions
ask for the *competitive ratio* of collective exploration, which the model does not
have.  The status column below is the status of the **question**, not of the
generated `True`; `Proofs.lean` discharges the generated `True` (`open_...`).

| variant | the question (in `Claims.collaborative_exploration`) | status |
|---|---|---|
| `tree-global` | `open_tree_global_collaborative_exploration_0` — the competitive ratio of synchronous collective tree exploration, between $\Omega(\log k/\log\log k)$ and $O(\log^2 k)$ | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the model cannot host it: it has no competitive ratio) FAITHFUL as text (#183 R9; text only, #347). |
| `tree-global` | `open_tree_global_collaborative_exploration_1` — do randomized algorithms help? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the model has no probability layer: the *algorithm* axis of every variant of the family is `deterministic`) FAITHFUL as text, not statable (no random source, E1). Wording correction pending: replace 'not checked here' by 'for k = sqrt(n), as cited by [Disser2020General] p.4 (SPAA 2012, not in papers/; graph class not checked)'. |
| `tree-whiteboards` | `open_tree_whiteboards_collaborative_exploration_0` — is there a separation between write-read and complete communication? | NOT STATED (hub task 184; GA-wb, #365). Source of the conjecture: [Cosson2025Asynchronous] conclusion, PDF p.18. |
| `tree-async-whiteboards` | `open_tree_async_whiteboards_collaborative_exploration_0` — is there a distributed asynchronous algorithm with a polylogarithmic competitive ratio? | NOT STATED (hub task 182; was the placeholder `True`): no model (GA-wb, planned #365); the survey's own question; Cos25 Table 1 p.3, §6 pp.15-16; Polylog closes only unrestricted communication |
| `tree-n-agents` | `open_tree_n_agents_collaborative_exploration_0` — for $k=n$ and trees of depth $D$ well above $\sqrt{\log n}$, is $\Omega(D^2)$ still necessary? | text only (#347); partly answered: for D = ω(√(n/log n)), [Fraigniaud2006Collective] Lemma 3.3 p.170 gives o(D²) (hub task 184). |
| `graphs-global` | `open_graphs_global_collaborative_exploration_0` — is there an $o(k)$-competitive collaborative exploration algorithm for arbitrary graphs? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the model cannot host it: there is no competitive ratio) FAITHFUL as text (#181 G4: source [Cosson2026Polylog] p.3; text only, #347). |
| `large-global` | `open_large_global_collaborative_exploration_0` — which team size is necessary and sufficient for $O(D)$-round exploration of graphs of larger diameter? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the model cannot host it: the depth of the instance is not a measure of the model) FAITHFUL as text (#181 L5: [Dereniowski2015Fast] p.48; text only, #347). |
| `anonymous-n-agents` | `open_anonymous_n_agents_collaborative_exploration_0` — can $n$ agents explore an anonymous tree in $o(n)$ rounds, e.g. $O(D^2)$, with local communication? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the model cannot host it: the depth of the instance is not a measure of the model) |

## The bounds of the survey that the model cannot state

These are the survey's lower bounds and optimality claims for which
`Claims.collaborative_exploration` states **no** proposition, because the bound
mentions quantities the model does not have (it knows only the size, the number of
edges, the number of agents and the degree of the instance), or because the survey
does not record the measure as tight.  They are recorded as text in `Claims.lean`, and
the model of their variant cannot state them either.

| variant | kind | paper | the bound of the survey | status |
|---|---|---|---|---|
| `tree-global` | optimality | — | time (near): $O(\log^2 k)$ versus $\Omega(\log k/\log\log k)$; memory (unknown) | time (near): FAITHFUL, text only (#347); memory (unknown): FAITHFUL. Survey wording correction pending: 'Memory is not bounded in the main results; [Cosson2023BFDN] §4.1 p.11 keeps its bound with ∆ + D log ∆ bits per robot and a central planner at the root.' |
| `tree-whiteboards` | optimality | — | time (gap): $O(k/\log k)$ versus the inherited $\Omega(\log k/\log\log k)$; memory (unknown) | PENDING model |
| `tree-silent` | optimality | — | memory (unknown) | PENDING model |
| `tree-async-global` | lower bound | [Cosson2025Asynchronous] | time: at least $\Omega(\log^2 k)\cdot(n+kD)$ | PROVED since 28 Dec 2026, row 32: `obligation_lb_Cosson2025Asynchronous_tree_async_global_0`, `MoveRegretLower` |
| `tree-async-global` | optimality | — | memory (unknown) | FAITHFUL, text only (hub task 182) |
| `tree-async-whiteboards` | optimality | — | time (gap): $O(k/\log k)$ versus the inherited $\Omega(\log^2 k)$; memory (unknown) | FAITHFUL (text); NOT STATED, no model (hub task 182, GA-wb) |
| `tree-n-agents` | lower bound | [Disser2020General] | time: at least $D^2/3$ (existential in $D$) | PROVED (`RowsTreeNAgents.obligation_lb_Disser2020General_tree_n_agents_0`) — hub task 1526, accepted 6 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked 22 Dec 2026 after a scan of the library). Earlier: STATED ONLY (hub task #362, 26 Nov 2026: the proof was over the local view of a global-communication variant and is withdrawn; global variants now read the global view). Before: PROVED (`RowsTreeNAgents.obligation_lb_Disser2020General_tree_n_agents_0`) (restricted: at the _at_model pin; GA-global (#362)) — hub task 407, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; accepting commit 6d716c68). Earlier: STATED ONLY (emitted in hub task 184 2b as `obligation_lb_Disser2020General_tree_n_agents_0`, pinned `_at_model`): `DepthSquaredLower` from #53, Thm 2.5 p.5; transfer argued; an engine proof certifies local programs only (GA-global) |
| `tree-n-agents` | optimality | — | time (gap): upper O(min{D², D + n/log n}), lower Ω(D) and D²/3 on depth ⌈√log n⌉ (survey batch, hub task 184); memory unknown | PENDING model |
| `graphs-global` | optimality | — | time (unknown); memory (unknown) | FAITHFUL (#181 G2/G3; text) |
| `large-global` | optimality | — | memory (unknown) | FAITHFUL (#181 L3; text) |
| `large-local` | optimality | — | memory (unknown) | FAITHFUL (#181 LL3; text) |
| `anonymous-n-agents` | optimality | — | memory (unknown) | PENDING model |
| `anonymous-small-team` | optimality | — | time (unknown) | PENDING model |

## What the goal file proves

* the goal of the family is the exploration goal of the shared layer
  (`Goals.Exploration`) read on the run of the team (`Explores_iff_exploration`), and
  exploring with a return implies exploring (`ExploresWithReturn.imp_explores`);
* the goal is read on the configurations of the Look–Compute–Move engine as
  `ExecutionExplores`, and the trivial execution of the toy system meets it
  (`trivial_explores`, `trivial_exploresWithReturn`, `trivialExec_explores`);
* the goal is **not** trivially true: a team that never moves does not visit the
  second node of the two-node graph (`stuckRun_not_explores`,
  `stuckRun_not_exploresWithReturn`, `explores_not_trivial`);
* the measures behave: the exploration time is a round by which every node has been
  visited, and the least such round (`ExplorationTime_spec`, `ExplorationTime_min`);
  the trivial instance costs no move (`trivial_moveCount`); the memory measure is the
  general one of the shared layer (`MemoryBits_le`, `MemoryBits_min`); the offline
  optimum is `n/k + D` and grows with the size and the depth (`offlineOptimum_of_one_le`,
  `offlineOptimum_mono_n`, `offlineOptimum_mono_d`);
* the defaults agree with the generated ones, and record nothing on the axes the
  family ignores (`standardAssumptions_agrees_with_claims`,
  `standardAssumptions_no_ignored_axis`).

## What the proof file proves

`MobilityMatters/Survey/CollaborativeExploration/Proofs.lean` proves:

* **the diagnosis** of the models: the degenerate graph of the family (the two nodes with
  no edge between them) is not connected (`degenerate_not_connected`), while the `tree`
  and `arbitrary` topologies of the family require a connected graph
  (`arbitrary_topology_connected`, `tree_topology_connected`); and the world of a model
  is *every* `GraphAgentInstance` (`model_world_is_every_instance`), so the model
  contains the instances that are not instances of the variant;
* **the fair bridge of the two asynchronous variants**: the frozen execution -- the one in
  which nobody ever acts -- is **not admitted**
  (`frozen_execution_not_admitted`), and an execution in which every agent acts exists
  (`async_execution_exists`): the model of `tree-async-global` and
  `tree-async-whiteboards` is the faithful one, and the obstruction of the round-based
  engine is gone from it;
* **the content of the library**, read for this family -- facts about the **library's own
  executions**, in the strong model in which a strategy may use the whole history, the
  identifiers, unbounded memory and global communication:

  | theorem | the content | the obligation it bears on |
  |---|---|---|
  | `level_le_round`, `explored_geq_level` | no team explores a rooted tree of depth `D` in fewer than `D` rounds (the **distance** bottleneck) | `obligation_lb_Kshemkalyani2019Efficient_anonymous_n_agents_0` (the time is at least `Ω(n)`), and the `Ω(D)` bound of [Disser2020General] for the variant `tree-n-agents` |
  | `exploration_needs_rounds` | the counting argument of Disser et al., read on the **exploration**: on a tree that carries the level of the revealer, some node is still unvisited after `R.t + R.L·(R.i+1) - 1` rounds | the `D²` bound of [Disser2020General] for the variant `tree-n-agents` |
  | `dispersion_needs_d2_div_16` | with `k = n` agents, the dispersion goal cannot be reached before the round `D²/16` (Theorem A of `proof/tree-dispersion-d-squared.md`) | the `D²` bound of [Disser2020General] for the variant `tree-n-agents` |
  | `dispersed_imp_explored` | with `k = n` agents, a dispersed configuration has visited every node -- the **transfer** the survey records ([Augustine2018Tradeoffs]: "any dispersion algorithm with `k = n` solves `n`-agent exploration") | the results of the variant `anonymous-n-agents` |
  | `known_n_needs_log_bits` (with the witness `known_n_needs_log_bits_witness`) | a lone agent that explores the oriented `n`-cycle with stop needs at least `⌈log₂ n⌉` bits | the memory of the variant `anonymous-small-team` (`O(1)` bits per agent, `O(log log n)` agents): the constant-memory team of the survey must be a **team** |

* **the eight open questions**, as they are generated (they are placeholders, `True`):
  `open_tree_global_collaborative_exploration_0`,
  `open_tree_global_collaborative_exploration_1`,
  `open_tree_whiteboards_collaborative_exploration_0`,
  `open_tree_async_whiteboards_collaborative_exploration_0`,
  `open_tree_n_agents_collaborative_exploration_0`,
  `open_graphs_global_collaborative_exploration_0`,
  `open_large_global_collaborative_exploration_0`,
  `open_anonymous_n_agents_collaborative_exploration_0`.

The **obligations** of the survey (the eighteen results, the three lower bounds and the
four optimality claims) are **not** discharged, and no refutation of them is recorded: a
refutation that comes from the shape of a model is not a result about the survey, and the
library has no theorem that refutes a claim of this family.  The reasons are in the table
above.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Mutzari2026Competitive_connected_0` | `connected` | The survey records collaborative exploration [Mutzari2026Competitive] with $O(\min(\sqrt{D}, k^{1/3})\log k)\cdot\text{optimal}$ time. | PROVED (`RowsConnected.obligation_Mutzari2026Competitive_connected_0`) — hub tasks 7030 (model) and 7036 (proof), accepted 24 Dec 2026, Lean e73a97e71 and 98c655c33; bound and booked by the coordinator 24 Dec 2026. Caveat: proved by our own program (constant 900), not by the printed Algorithms 1 and 2, whose argument has the gaps G1 to G6 of `ConnectedModel.lean`; closed proposition over the hand-written model `model_connected`, does not read `M`; for `n ≤ k`; a visited node shows the labels of its neighbours (our reading Q1) and the optimum does not return to the root (Q2); the stronger form of p. 2, which is the survey's text, is proved too (`ccRowMutzariIntro_proved`). Earlier: NOT STATED (hub task 180, ruling of 19 Nov 2026): no model. Survey correction pending: O(min(max(√D, log k), k^{1/3}) log k)·optimal, D the radius (p.5). |
| `open_anonymous_n_agents_collaborative_exploration_0` | `anonymous-n-agents` | Can $n$ agents explore an anonymous tree in $o(n)$ rounds, e.g. $O(D^2)$, with local communication? With labelled nodes and global communication $D^2$ suffices [Disser2020General]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_connected_collaborative_exploration_0` | `connected` | Is there an algorithm with sublinear overhead for $n > k$ agents? The paper gives experiments only and calls a bound an important milestone [Mutzari2026Competitive]. | STATED ONLY (OPEN question, stated over the hand-written model as `ccOpenSublinear`, hub task 7030, our reading Q4; bound 24 Dec 2026). Earlier: NOT STATED (hub task 180). Wording correction pending (n ≫ k, nodes vs agents; Mutzari §8 p.8). |
| `open_graphs_global_collaborative_exploration_0` | `graphs-global` | Is there an $o(k)$-competitive collaborative exploration algorithm for arbitrary graphs? (Stated as open in [Cosson2026Polylog].) | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). FAITHFUL as text (#181 G4: [Cosson2026Polylog] p.3; text only, #347). |
| `open_large_global_collaborative_exploration_0` | `large-global` | Which team size is necessary and sufficient for $O(D)$-round exploration of graphs of larger diameter? (Stated in [Dereniowski2015Fast].) | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). FAITHFUL as text (#181 L5: [Dereniowski2015Fast] p.48; text only, #347). |
| `open_tree_async_whiteboards_collaborative_exploration_0` | `tree-async-whiteboards` | Is there a distributed asynchronous algorithm with polylogarithmic competitive ratio? | NOT STATED (hub task 182): no model (GA-wb, planned #365); earlier VACUOUS (placeholder True). |
| `open_tree_global_collaborative_exploration_0` | `tree-global` | Determine the competitive ratio of synchronous collective tree exploration: between $\Omega(\log k/\log\log k)$ and $O(\log^2 k)$. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). FAITHFUL as text (#183 R9; text only, #347). |
| `open_tree_global_collaborative_exploration_1` | `tree-global` | Do randomized algorithms help? A randomized lower bound of $\Omega(\sqrt{\log k}/\log\log k)$ is attributed to Ortolf and Schindelhauer (SPAA 2012), not checked here. Cosson and Massoulié conjecture they do not [Cosson2025Asynchronous]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). FAITHFUL as text, not statable (no random source, E1). Wording correction pending: replace 'not checked here' by 'for k = sqrt(n), as cited by [Disser2020General] p.4 (SPAA 2012, not in papers/; graph class not checked)'. |
| `open_tree_n_agents_collaborative_exploration_0` | `tree-n-agents` | For $k=n$ and trees of depth $D$ well above $\sqrt{\log n}$ (e.g. $D=\sqrt n$), is $\Omega(D^2)$ still necessary? | text only (#347); partly answered: for D = ω(√(n/log n)), [Fraigniaud2006Collective] Lemma 3.3 p.170 gives o(D²) (hub task 184). |
| `open_tree_whiteboards_collaborative_exploration_0` | `tree-whiteboards` | Is there a separation between write-read and complete communication? [Cosson2025Asynchronous] conjecture that centralised communication helps. | NOT STATED (hub task 184; GA-wb, #365). Source of the conjecture: [Cosson2025Asynchronous] conclusion, PDF p.18. |

## Total moves are activations — 6 Nov 2026

The rows that bound moves (10, 11, 12, 14, the upper half of 13) were proposed as plain PROVED
by a program in which the agent of label `0` runs CHOOSE-NEXT and the other agents stay
(`proof/next-targets-2026-11-06c.md`, item 3). The rows' model was checked against the
sources first.

**The source model.** The four papers use one model, asynchronous collective tree
exploration (ACTE), and charge every step the adversary grants:
* [Cosson2025Asynchronous], §3.1: at each round, the adversary chooses one robot. Its move is
  S1–S4, and S4 is "the robot moves along one [edge] to a neighbour of its choice". The
  algorithm is correct when "it provides a move to any robot selected by the adversary".
  The cost is the number of moves, so a selected robot cannot stay.
* [Cosson2024Potential], §3.1, and [Cosson2026Polylog], §1: "at each step, the adversary
  selects one agent, and the algorithm chooses an adjacent edge for that agent to
  traverse". The activation sequence is arbitrary; the cost is the maximum number of moves
  until the tree is explored.
* [Cosson2023BFDN], §4.2 (Proposition 6, adversarial break-downs): the cost is the number of
  allowed moves `Σ_t Σ_i M_t^i`, whether or not the robot uses them.

Every agent may be selected, and every agent that is selected costs one move. The `f` of the
generated `MoveOverhead` (`2n + C·f + C`) is the regret term of each row (for example
`k·D·log²k`), not a fault count; these variants have no faults.

**The defect.** `Assemble.CollaborativeExploration.moves` counted only position changes. A
selected agent that stayed was therefore free. The label-0 program then cost `2(n − 1)` on
every tree, which would have met rows 10–12 and 14 trivially. Worse, it would have made the
lower half of row 13 (`MoveRegretLower`) **false in the model**, against Theorem 3.2 of
[Cosson2025Asynchronous] (`Ω(log² k)` regret). That falsity comes from the shape of the
model, so it is not a result.

**The repair** is confined to `MobilityMatters/Assemble/CollaborativeExploration.lean`.
`moves e T` is now `Σ_{t<T} #{i | i ∈ e.sched t}`, the number of moves the adversary has
granted by round `T`. A stay is still possible, but it is charged. `moveBound` is unchanged
apart from its docstring: it still quantifies over sequential schedules that satisfy the
timing predicate, and for the `async` variants that predicate requires fairness. Fairness
does not weaken the adversary for a finite bound, because every finite activation prefix
extends to a fair schedule.

Under the repaired measure, the label-0 program does not meet any of these rows. The
adversary may first grant the staying agents arbitrarily many moves. Rows 10–14 stay
**STATED ONLY** and need a real ACTE algorithm, such as BFDN with break-downs or the
algorithms of [Cosson2024Potential] and [Cosson2025Asynchronous].

**Re-verification.** No booked row of the family reads `moves`; rows 7, 17, 18, 19 and 21
use time or the offline optimum. `lake build MobilityMatters` rebuilt the assembler and
its dependants (`TreeSilentCompetitive`), and the booked theorems still depend only on
`propext`, `Classical.choice` and `Quot.sound`.

The older `Survey.CollaborativeExploration.MoveCount` (`Goal.lean`) is not used by the
generated statements and was not changed.

**12 Nov 2026 (defect queue item 40): identifiers from the sources' label spaces.**  The variants
with `ids = unique` carry a reviewed label space (`LABEL_SPACES` of `scripts/generate_models.py`,
with the source sentences; `GraphAgentAxes.labelSpace`): the adversary picks the agents' distinct
labels below `k + labelBound`, the label space bounding `labelBound` (`InstanceOk`,
`LabelSpaceOk`).  `anonymous-n-agents` and `anonymous-small-team` take `powTeam 2` (labels below
`k + k²`, the identifier **counted in memory**, `assembleTSpace`; [Kshemkalyani2025Almost] "ai.ID ∈
[1, k^O(1)]", the model taking the exponent 2); the `tree-*`, `graphs-global`, `large-*` variants
take `any` (distinct labels of any size, not counted; "agents have unique identifiers", range
unspecified).  Re-check of the booked rows: all still **PROVED** (or restricted, unchanged) over
the new models — `Fraigniaud2006Collective_tree_silent_0`, `lb_…_tree_silent_0`,
`optimal_time_tree_silent` (the hard instances' labels are in every label space; the lower bound
covers programs that read labels), `Augustine2018Tradeoffs_anonymous_n_agents_0` and
`Kshemkalyani2025Almost_anonymous_n_agents_1` (the identifier costs at most `2 log₂ n + 3` bits,
`GroupDFSTransfer.labelCharge_C`; constants `7` and `260`), `lb_Kshemkalyani2019Efficient_anonymous_n_agents_0`,
`optimal_time_anonymous_n_agents`, `Dereniowski2015Fast_large_global_0`, `_large_local_0`
(restricted, unchanged).


## Variants with no model (12 Nov 2026, defect queue item 38)

Since 12 Nov 2026 the generator gives no model to a variant whose effective value of an axis is one the engine carries but never reads (`UNIMPLEMENTED_VALUES` in `scripts/generate_models.py`; assumption audit of 12 Nov 2026, item 11).  Every obligation of such a variant is stated only; the theorems that used its model were removed (a `True` placeholder or a congruence between models).  This table overrides the rows above.

| Obligation | Variant | Status |
|---|---|---|
| `obligation_Fraigniaud2006Collective_tree_whiteboards_0` | `tree-whiteboards` | NOT STATED — 19 Nov 2026 (hub task 184): no model; agent-written whiteboards are not assembled (engine finding GA-wb, planned #365). [Fraigniaud2006Collective] Thm 4.1 p.175; the shape is faithful; restate unchanged after #365. Before: STATED ONLY |
| `open_tree_whiteboards_collaborative_exploration_0` | `tree-whiteboards` | NOT STATED (hub task 184; GA-wb, #365). Source of the conjecture: [Cosson2025Asynchronous] conclusion, PDF p.18. Before: STATED ONLY |
| `obligation_Cosson2025Asynchronous_tree_async_whiteboards_0` | `tree-async-whiteboards` | NOT STATED (hub task 182, GA-wb; planned #365). Earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `node-memory = whiteboard`: the graph-agent engine's whiteboard is written by the adversary and read-only for the agents, no more than `none`. Before: STATED ONLY |
| `open_tree_async_whiteboards_collaborative_exploration_0` | `tree-async-whiteboards` | NOT STATED (hub task 182, GA-wb; planned #365). Earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `node-memory = whiteboard`: the graph-agent engine's whiteboard is written by the adversary and read-only for the agents, no more than `none`. Before: VACUOUS |

## Audit #180: `anonymous-n-agents`, `anonymous-small-team`, `connected` (19 Nov 2026)

Audit #180 (contract approved with changes 19 Nov 2026; Step 2 19 Nov 2026).
anonymous-n-agents (model_anonymous_n_agents, `.kEqN`, `.powTeam 2`):
- R1 Augustine2018Tradeoffs Thm 4 p.7 (+ p.2 dispersion => n-robot exploration): FAITHFUL up to declared deviations (knows n and m not modelled: m only stops Alg. 2; program gets D >= Delta; labels c = 2).
- R2 Kshemkalyani2025Almost Thm 6.1 p.19: FAITHFUL up to declared deviations (no-write, c = 2, D-bound); the exploration step is the survey's own valid inference.
- R3 Kshemkalyani2019Efficient Thm 2.1 p.5-6 (path, all at one end): FAITHFUL.
- R4 time tight (K25 Thm 6.1 + K19 Thm 2.1): FAITHFUL.
- R5 memory unknown: FAITHFUL (E7: any Omega(log n) memory bound holds here by the identifier charge alone).
- R6 open (o(n) on anonymous trees): survey correction pending: answered for the rooted start, O(D^2) [Augustine2018Tradeoffs Thm 6 p.12]; D^2/3 is needed on some trees [Disser2020General Thm 2.5 p.5]. Text only until the survey batch.
anonymous-small-team (model_anonymous_small_team):
- Model: label space `.powTeam 2` -> `.team` (D1, Disser19 §2.2.3 p.7) applied in the coordinator 2b of #180; MODEL_NOTES D2, D3.
- R7 Disser2019Pebbles Cor. 10 p.21: NOT STATED: false in the model (D2, engine finding E6: the entry port is charged memory; star argument, Step-2 note of #180), and as generated also false by the label charge (D1). Restate after F-a.
- R8 Disser2019Pebbles Thm 24 p.33: STATED ONLY (D3: the engine view adds `arrival` and co-located lights; trap transfer unverified). Non-vacuous only after the `.team` patch (D1 made it vacuously true).
- R9 memory tight: NOT STATED, as R7 (its upper half is R7).
- R10 time unknown: FAITHFUL.
connected (24 Dec 2026: hand-written model `model_connected`, hub task 7030; R11 is proved and R14 is stated since then, see the table above; the lines below are the audit of 19 Nov 2026):
- R11 Mutzari2026Competitive Cor. 3 / Thm 4 p.5: NOT STATED (no connected teams, no Runtime*; F-b). Survey correction pending: O(min(max(sqrt D, log k), k^{1/3}) log k) * optimal, D the radius from the root (p.5).
- R12 memory unknown, R13 time unknown: FAITHFUL.
- R14 open: NOT STATED (no model); wording correction pending (n >> k, nodes vs agents; Mutzari §8 p.8).
Family goal (Goal.lean, goal-owning audit): FAITHFUL; docstring G1-G6 corrected 19 Nov 2026 (#180).
Sanity facts (scratch arguments, accepted): anonymous-n-agents: K2, "leave by port 0" meets the goal at round 1; "stay" never does. anonymous-small-team: K2 with k = 1, same pair.
Follow-ups for the coordinator: F-a (engine reading with a free entry port, then restate R7/R9; view without `arrival` for R8), F-b (connected teams + Runtime*), survey batch (R6, R11, R14).

## Audit #183: `tree-global` (19 Nov 2026)

Model reading confirmed (tree, rooted, sync; goal = first visit, the sources' return implies it; team .any; depth, maxDegree).
R1-R5 shapes FAITHFUL, STATED ONLY with the declared deviation GA-global (global communication read as local, no whiteboards;
their truth in the model is open until #362; BFDN Remark 4.1 p.12 is the only local-communication source bound and does not
discharge R2). The free `measures` argument trivialises the unpinned rows: the rows count only at their `_at_model` pins
(`Previews/CollaborativeExploration/TreeLower/TreeGlobal`; the generated claims file cannot hold them, finding P1; family-wide
follow-up #364). R6 ([Disser2020General] Thm 2.1) emitted by `formalize.py` (`REVIEWED_LOWER_BOUNDS`, from #53), STATED ONLY.
R7 (memory unknown), R8/R9 (time near; open 0) FAITHFUL, text only (#347); R10 (randomized) FAITHFUL as text, not statable (E1).
Model notes: MODEL_NOTES[(collaborative-exploration, tree-global)] (coordinator 2b of #183), docstring only.
Survey data (coordinator batch): R7 memory wording, R10 Ortolf-Schindelhauer wording.

## Audit #182: `tree-async-global`, `tree-async-whiteboards` (19 Nov 2026)

tree-async-global: model readings confirmed (tree, rooted, fair sequential activation = ACTE; moves = activations, stays counted;
occupancy goal; termination inert; D-bound; k = 1 by DFS). R1 BFDN Prop. 6, R2 Potential Thm 4.1, R3 Polylog Thm 1.1: shapes
FAITHFUL, STATED ONLY, declared deviation GA-global (fix planned #362). R4 Cos25 Thm 3.2: `MoveRegretLower` (#53 E2), emission
pending (#53 2b), transfer argued, not settled. R5 memory unknown FAITHFUL (text). R6 time tight STATED ONLY (upper half GA-global,
lower half R4's caveats). Model notes: MODEL_NOTES[(collaborative-exploration, tree-async-global)] (coordinator 2b of #182).
tree-async-whiteboards (no model; the board is adversary-written, engine finding GA-wb, follow-up planned #365): R7 Cos25 Thm 3.1
RESULT_NOT_STATED and R10 OPEN_NOT_STATED (`formalize.py`); R8, R9 FAITHFUL (text). Sanity facts accepted as scratch arguments.


## Audit #184: `tree-n-agents`, `tree-silent`, `tree-whiteboards` (19 Nov 2026)

`tree-n-agents`: engine finding GA-global (global communication read as local, planned #362). R1
([Disser2020General] D², Sect. 2 p.5) STATED ONLY, expected true in the model through
[Augustine2018Tradeoffs] Thm 6 p.12 (local O(D²) dispersion; E3 caveat, argued). R2 (Thm 2.5, D²/3 on
some trees of depth ⌈√log n⌉) emitted from the #53 preview (`DepthSquaredLower`, `REVIEWED_LOWER_BOUNDS`),
STATED ONLY; transfer argued; an engine proof certifies local programs only. The rows count only at
their `_at_model` pins (`Previews/CollaborativeExploration/TreeLower/TreeNAgents`; free `measures`,
family follow-up #364). Survey-data batch (pending): the [Fraigniaud2006Collective] Lemma 3.3 row
(O(D + n/log n), k = n; STATED ONLY, GA-global; its `rounds` entry is in formalize.py), the R1 note,
the optimality note and the open question's restatement. `tree-silent`: rows 7-9 FAITHFUL and PROVED
(Thm 5.1 p.176); labelled nodes are richer than the source's anonymous ones, recorded as a MODEL_NOTES
line (changing node-ids would reopen PROVED rows; rejected); R7 citation fix in the batch.
`tree-whiteboards`: no model (agent-written whiteboards not assembled, engine finding GA-wb, planned
#365): the [Fraigniaud2006Collective] Thm 4.1 row and the open question NOT STATED, restated after
#365. The open question of `tree-n-agents` stays text only (#347).

## Audit #181: `graphs-global`, `large-global`, `large-local` (19 Nov 2026)

Shared readings confirmed (graph, rooted start, time = first visit as in Dereniowski p.38, depth = radius from the origin,
memory unmeasured, termination inert). New engine finding GA-nbr-ids (the view has no neighbour identifiers; from #181 N1);
K1 (distance to the origin) recorded under GA-map. G1 ([Cosson2023BFDN] Prop. 7), L1 ([Dereniowski2015Fast] Thm 3.3 global
bullet) and LL1 (Thm 3.3 local / 2.5, option B) NOT STATED (`RESULT_NOT_STATED`); the two `GroupDFSTransfer` `_dfs` theorems
over L1/LL1 (PROVED WEAKENED) were removed with them. L2/LL2 (Thm 4.1 (i)/(ii)) and L4/LL4 (Θ(D), Thm 3.4) STATED ONLY, emitted
by `formalize.py` (`LARGE_TEAM_ROWS`, from the #53 previews; the lower bounds take `MeasuresTree`), pinned `_at_model` in
`Previews/CollaborativeExploration/TreeLower/{LargeGlobal,LargeLocal}`. G2/G3, L3, LL3 (memory/time unknown) and the opens
G4, L5 FAITHFUL (text). Model notes: MODEL_NOTES for the three variants (coordinator 2b of #181), docstring only.
Survey data (coordinator batch, S3): LL1 assumes '$n$ known'; LL2 'γ' notation; optional G1 note 'D is the radius from the
origin, BFDN §4.3 p.14' (then refresh the `RESULT_NOT_STATED` / `LARGE_TEAM_ROWS` fingerprints).

## Hub task 362: the global view (26 Nov 2026)

Engine finding GA-global is fixed for the static engine (`compose`, `composeT`, `composeTCounted`,
`composeDelay*`; `composeDyn` is not routed and no global variant uses it): `communication := .global`
sets `glob := true`, and the runs of the global variants (tree-global, tree-async-global, tree-n-agents,
graphs-global, large-global) follow `graphAgentSystemG true`, whose view holds the lights of every other
agent. Proofs over the co-located run were withdrawn: rows 15, 26, 27, 28 and the `tree-n-agents` D²/3
row are STATED ONLY, and the large-global optimality's refutation and lower half are withdrawn. The
audit records above (#181-#184) describe the earlier local reading. Follow-up: a global synchronous
run with its `canon_admitted` to re-prove them.
