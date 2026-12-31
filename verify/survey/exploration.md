# The family `exploration`: the goal and the measures

The survey's family `exploration` (*graph exploration by a single agent*, 18 variants, 48
obligations, 18 open questions; the counts of the survey version of 2 Nov 2026) has its **goal** and its **measures** formalised once, in
`MobilityMatters/Survey/Exploration/Goal.lean`, its **models** in
`MobilityMatters/Survey/Exploration/Models.lean`, and its **obligations** discharged in
`MobilityMatters/Survey/Exploration/Proofs.lean`.

| | |
|---|---|
| variants | 18 |
| obligations | 51 (all in `Claims.exploration`; rows 1–41 below, and rows 42–51 in the later table) |
| open questions | 18 (all in `Claims.exploration`) |
| the goal and the measures | `MobilityMatters/Survey/Exploration/Goal.lean` — **done** |
| the model of each variant | `MobilityMatters/Survey/Exploration/Models.lean` — **done** (`model_<variant>`, `model_<variant>_assumptions`) |
| the proofs of the obligations | `MobilityMatters/Survey/Exploration/Proofs.lean` — **7 proved** (rows 2–5, 14–16), **44 stated only**; the `known-n` open question is also proved over its generated model (24 Oct 2026) |
| the Look–Compute–Move system of the agent | `MobilityMatters/Graphs/AgentsRound.lean` (layer 1) — **done**; the family depends on it |
| the memory axis (`bits`, `colours`) | `MobilityMatters/Common/Memory.lean` (layer 0) — **done**; the family uses its `Common.bits` |


> **11 Nov 2026 — superseded notes.** Rows 1, 50 and 51 are PROVED (`Survey/Exploration/IncDFS/`). Earlier notes in this file that call them unproved (the 6 Nov audit, "Register obstruction", the coverage-memory note) describe the state before the memory-until-coverage repair and are kept as history only.

## The goals and the measures, once

| goal variant of the family | the Lean definition | the shared predicate it is |
|---|---|---|
| `termination = return` | `Survey.Exploration.GoalReturn` | `Problems.ExploreReturn` (`GoalReturn_iff`, `GoalReturn_eq_axis`) |
| `termination = stop` | `Survey.Exploration.GoalStop` | `Problems.ExploreStop` (`GoalStop_iff`, `GoalStop_eq_axis`) |
| `termination = perpetual` | `Survey.Exploration.GoalPerpetual` | `Problems.ExplorePerpetual` (`GoalPerpetual_iff`, `GoalPerpetual_eq_axis`) |
| `termination = perpetual`, periodic reading (`designer-ports`) | `Survey.Exploration.GoalPeriodic` | `Problems.ExploreInfinitelyOften` (`GoalPeriodic_iff`) |
| edge exploration (`memoryless-pebbles`) | `Survey.Exploration.GoalEdgeExploration` | new (`TraversesEdge`) |

| measure of the family | the Lean definition | the survey's wording |
|---|---|---|
| time (moves until every node is visited) | `coverTime` | "edge traversals until every node is visited" |
| time (moves until the agent halts) | `stopTime` | "the time of the terminating variants" |
| period | `PeriodicWithin` | "for periodic exploration it is the period" |
| memory (bits) | `Common.bits` (of `Common/Memory.lean`) | "bits of agent memory" |
| pebbles | `pebblesInUse` | "pebbles, if any, are counted separately" |

## What the model of a variant is

The model of a variant is the one assembled by `MobilityMatters.Assemble.GraphAgents` from
the axes of the variant and from the goal of the family:

* the **instance** is a port-labelled graph (`GraphAgentInstance`) with a **team** of
  agents, the node every agent starts on (the *adversary* chooses the start), and the
  identifiers of the agents; the axes prescribe the topology, the direction and the size;
* the **team is the algorithm's measure** (`Model.agents alg` is the number of agents of
  the program), and the model **admits the instances of the algorithm's own team**
  (`Model.admits alg w` is `w.team = alg.1.program.agents`): for the family `exploration`
  the program uses exactly **one** agent (`graphTask`), and the instances it admits are
  the one-agent instances;
* the **fault budget is not a field of the instance** any more: it is the field `crashes`
  of the axes, that is, a parameter of the variant;
* the **algorithm** is a **uniform program** (`GraphAgentProgram`): a Look–Compute–Move
  program that works on every port-labelled graph, with a finite number of internal states
  and a finite number of things it may carry;
* the **goal** is the termination requirement of the axis: with return, with stop, or
  perpetual;
* the **measures** include the control and register memory in bits, the number of agents, the number of colours, and the time: `instanceTime` is the least uniform bound in rounds over admitted executions, with `timeBounded` recording whether a bound exists. This is not the survey’s edge-traversal count.

## The status of each obligation

**PROVED** — the obligation is discharged over the model of its variant. For a
lower bound, smaller resource values exist and a family solving every admitted instance
exists. The `known-n` question has both witnesses in `KnownSize.known_n_nonvacuous`.
The four `stop` rows are impossibility results, re-proved with a fair execution in
`StopImpossible`; `KnownCycleWitness` also supplies nontrivial solved cycle instances.

**PROVED (VACUOUS)** — the obligation is discharged, but the proof is vacuous: the
hypothesis of the bound ("the algorithm meets the goal in **every** instance") is
unsatisfiable in the model, so the proof establishes nothing about the survey's bound.  The
theorems are named `..._vacuous` (the rule of the coordinator's update of 21 October 2026).
No row of this family carries it any more: the vacuity of those twelve proofs was the
frozen execution.

**NEGATION PROVED** — a survey claim is refuted **by a theorem of the library**, and the
refutation does **not** come from the shape of a model.

**DISCHARGED (trivially)** — a generated placeholder `True`, with no mathematical
content. The `known-n` question previously had this status; its generator now emits the
actual logarithmic memory obligation, and its generated-model bridge is proved.

**STATED ONLY** — the obligation is stated in `Claims.exploration` and is not discharged.
A refutation that comes from the *shape* of a model is **not** a result about the survey:
the rows that record such a refutation stay `STATED ONLY`.

**PENDING model** — the obligation needs a component that exists nowhere yet, so it cannot
be stated over a model even when the model is written.  No row of this family carries it:
the model of each of the seventeen variants exists.

### The two features of the model that decide what can be proved

1. **The round schedule is constrained.**  The *timing* axis of every variant of the
   family is `async`, and the assembler reads it with the **shared ASYNC bridge**
   (`MobilityMatters/Common/Async.lean`): the events *Look*, *Compute* and *Move*, the
   action computed from the agent's *last* snapshot (possibly stale), the fairness, and
   the order *Look* < *Compute* < *Move*.  The adversary is therefore **fair**: it
   activates every agent in infinitely many rounds, and it cannot keep the team frozen
   for ever.  The execution in which nobody ever acts -- the **frozen execution** -- is
   **not** admitted (`frozenExecution_not_admitted` in `Proofs.lean`), and an
   asynchronous execution in which every agent acts exists
   (`graphAsync_execution_exists` in `MobilityMatters/Assemble/GraphAgents.lean`).
   The model is thus the **faithful** one, and the impossibility the survey records for
   the variant `stop` ([Dieudonne2012Tokens]) is a statement about that model, now proved in
   `Survey/Exploration/StopImpossible.lean` by the trap argument on oriented cycles with a fair
   (synchronous) execution.  The twelve other lower-bound obligations that rested on the frozen
   execution are still **not** discharged.
2. **Memory and missing axes.** Since 6 November a program can use an unbounded natural-number register, measured by `registerBits`; a solver must have a bounded register on each instance. The earlier finite-control obstruction therefore does not apply to arbitrary programs. Marker, advice, direction, dynamics, and other axes still need separate model support. The register makes the tree upper bounds expressible but does not supply their algorithms or proofs.

| # | variant | obligation (in `Claims.exploration`) | the survey's claim | status | the goal / measures it uses | what is missing |
|---|---|---|---|---|---|---|
| 1 | `perpetual` | `obligation_Fraigniaud2005Automaton_perpetual_0` | memory `O(D log Δ)`, [Fraigniaud2005Automaton] Thm 6 | PROVED — 11 Nov 2026 | `Survey/Exploration/IncDFS/Upper.lean`: `IncDFS.obligation_Fraigniaud2005Automaton_perpetual_0_generated` | Increasing-depth DFS as a register program (`dfsProgram`: depth bound, next port, stack of return ports); memory measured until first coverage (c2296a7): `bits ≤ 100 · (D · log₂ Δ) + 100` on every instance (on a disconnected one the register is unbounded and `registerBits = 0`). Axioms: propext, Classical.choice, Quot.sound. |
| 2 | `stop` | `obligation_lb_Dieudonne2012Tokens_stop_0` | impossible, time, [Dieudonne2012Tokens] | **PROVED** | `GoalStop`, `stopTime` | `StopImpossible.stop_question` (`Survey/Exploration/StopImpossible.lean`), via `Proofs.obligation_lb_Dieudonne2012Tokens_stop_0`. No algorithm of `model_stop` solves every instance it admits, proved with a **fair** execution (the fully synchronous one, `graphAgentExecution`, whose schedule is fair; not the frozen one). Argument: a team of `k != 1` agents is not solved (`graphTask` asks for one agent; the cycle has an instance of every team). For one agent, the snapshot of a lone agent on the oriented cycle `C_{m+3}` (D=2, port 0 to i+1, port 1 to i-1) is the same on every cycle (`look_cyc`), so the run is a universal run whose displacement `d_t` does not depend on the cycle (`run_inv`: position = `d_t` mod n). If `C_3` is solved, the walk halts at some T and the displacement is constant from T on (`d_const_of_halts`); on `C_{T+3}` the walk visits at most T+1 nodes (`not_covers`), so it is not solved (`no_solver_one`). Solved-instance witness: `KnownCycleWitness.cycleAlgorithm_solves_stop_instance` (every cycle of at least three nodes, under every fair admitted execution). The four rows are the same theorem, whatever the bounds |
| 3 | `stop` | `obligation_lb_Dieudonne2012Tokens_stop_1` | impossible, memory, [Dieudonne2012Tokens] | **PROVED** | `GoalStop`, `Common.bits` | `StopImpossible.stop_question` (`Survey/Exploration/StopImpossible.lean`), via `Proofs.obligation_lb_Dieudonne2012Tokens_stop_1`. No algorithm of `model_stop` solves every instance it admits, proved with a **fair** execution (the fully synchronous one, `graphAgentExecution`, whose schedule is fair; not the frozen one). Argument: a team of `k != 1` agents is not solved (`graphTask` asks for one agent; the cycle has an instance of every team). For one agent, the snapshot of a lone agent on the oriented cycle `C_{m+3}` (D=2, port 0 to i+1, port 1 to i-1) is the same on every cycle (`look_cyc`), so the run is a universal run whose displacement `d_t` does not depend on the cycle (`run_inv`: position = `d_t` mod n). If `C_3` is solved, the walk halts at some T and the displacement is constant from T on (`d_const_of_halts`); on `C_{T+3}` the walk visits at most T+1 nodes (`not_covers`), so it is not solved (`no_solver_one`). Solved-instance witness: `KnownCycleWitness.cycleAlgorithm_solves_stop_instance` (every cycle of at least three nodes, under every fair admitted execution). The four rows are the same theorem, whatever the bounds |
| 4 | `stop` | `obligation_optimal_memory_stop` | memory impossible | **PROVED** | `GoalStop`, `Common.bits` | `StopImpossible.stop_question` (`Survey/Exploration/StopImpossible.lean`), via `Proofs.obligation_optimal_memory_stop`. No algorithm of `model_stop` solves every instance it admits, proved with a **fair** execution (the fully synchronous one, `graphAgentExecution`, whose schedule is fair; not the frozen one). Argument: a team of `k != 1` agents is not solved (`graphTask` asks for one agent; the cycle has an instance of every team). For one agent, the snapshot of a lone agent on the oriented cycle `C_{m+3}` (D=2, port 0 to i+1, port 1 to i-1) is the same on every cycle (`look_cyc`), so the run is a universal run whose displacement `d_t` does not depend on the cycle (`run_inv`: position = `d_t` mod n). If `C_3` is solved, the walk halts at some T and the displacement is constant from T on (`d_const_of_halts`); on `C_{T+3}` the walk visits at most T+1 nodes (`not_covers`), so it is not solved (`no_solver_one`). Solved-instance witness: `KnownCycleWitness.cycleAlgorithm_solves_stop_instance` (every cycle of at least three nodes, under every fair admitted execution). The four rows are the same theorem, whatever the bounds |
| 5 | `stop` | `obligation_optimal_time_stop` | time impossible | **PROVED** | `GoalStop`, `coverTime` | `StopImpossible.stop_question` (`Survey/Exploration/StopImpossible.lean`), via `Proofs.obligation_optimal_time_stop`. No algorithm of `model_stop` solves every instance it admits, proved with a **fair** execution (the fully synchronous one, `graphAgentExecution`, whose schedule is fair; not the frozen one). Argument: a team of `k != 1` agents is not solved (`graphTask` asks for one agent; the cycle has an instance of every team). For one agent, the snapshot of a lone agent on the oriented cycle `C_{m+3}` (D=2, port 0 to i+1, port 1 to i-1) is the same on every cycle (`look_cyc`), so the run is a universal run whose displacement `d_t` does not depend on the cycle (`run_inv`: position = `d_t` mod n). If `C_3` is solved, the walk halts at some T and the displacement is constant from T on (`d_const_of_halts`); on `C_{T+3}` the walk visits at most T+1 nodes (`not_covers`), so it is not solved (`no_solver_one`). Solved-instance witness: `KnownCycleWitness.cycleAlgorithm_solves_stop_instance` (every cycle of at least three nodes, under every fair admitted execution). The four rows are the same theorem, whatever the bounds |
| 6 | `known-n` | `obligation_Reingold2008Undirected_known_n_0` | memory `O(log n)`, time `n^{O(1)}`, [Reingold2008Undirected] | PROVED (`RowsKnownN.obligation_Reingold2008Undirected_known_n_0`) — hub task 440, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 6 Nov 2026 | `GoalStop`, `Common.bits`, `coverTime` | the model now hosts the claim (23 Oct 2026): `model_known_n` is `assembleKnown`, the algorithm is a family `N ↦ A_N`, the instance carries the bound `N`, and the size the memory is measured in is `N`; the *algorithm* (Reingold's log-space universal exploration sequence, [Koucky2002Backtracking]) is not formalised |
| 7 | `randomized` | `obligation_Aleliunas1979Random_randomized_0` | memory `O(log n)`, time `O(mn)`, [Aleliunas1979Random] | NOT STATED (hub task 237, 22 Nov 2026: no model, the engine has no random source, and `ClaimT` cannot state an expected time or a success probability; `RESULT_NOT_STATED`). Before: STATED ONLY — 6 Nov 2026 | `GoalStop`, `Common.bits`, `coverTime` | the model has no probability layer, and cannot host the claim either |
| 8 | `one-pebble` | `obligation_Fraigniaud2005Space_one_pebble_0` | memory `O(D log Δ)`, [Fraigniaud2005Space] Thm 3 | NOT STATED (hub task 236, 20 Nov 2026: no model, GA-no-pebble; `RESULT_NOT_STATED`; restated after planned hub task 396). Before: STATED ONLY — 6 Nov 2026 | `GoalStop`, `Common.bits`, `pebblesInUse` | the model cannot host the claim; the *markers* axis is not instantiated, and `D` was not in the interface; since 6 Nov 2026 it is (`Model.diameter`), and the generated memory slot is `O(D log Δ)` |
| 9 | `one-pebble` | `obligation_lb_Fraigniaud2006Reduced_one_pebble_0` | memory `≥ Ω(log n)`, [Fraigniaud2006Reduced] | NOT STATED (hub task 236, 20 Nov 2026: no model, GA-no-pebble; `RESULT_NOT_STATED`; restated after planned hub task 396). Before: STATED ONLY — 6 Nov 2026 | `GoalStop`, `Common.bits` | the hypothesis of the `Ω`-bound was unsatisfiable only because of the frozen execution, which the asynchronous timing does not admit any more (`frozenExecution_not_admitted`); the obligation is not discharged |
| 10 | `pebbles` | `obligation_Disser2019Pebbles_pebbles_0` | memory `O(1)` bits and `Θ(log log n)` pebbles, time `n^{O(1)}`, [Disser2019Pebbles] | NOT STATED (hub task 236, 20 Nov 2026: no model, GA-no-pebble; `RESULT_NOT_STATED`; restated after planned hub task 396). Before: STATED ONLY — 6 Nov 2026 | `GoalReturn`, `Common.bits`, `pebblesInUse`, `coverTime` | the model cannot host the claim; the number of pebbles is not a measure of the framework, and the *markers* axis is not instantiated |
| 11 | `pebbles` | `obligation_lb_Disser2019Pebbles_pebbles_0` | pebbles `≥ Ω(log log n)`, [Disser2019Pebbles] | NOT STATED (hub task 236, 20 Nov 2026: no model, GA-no-pebble; the withdrawn row read bits where the source bounds pebbles; `RESULT_NOT_STATED`; restated after planned hub task 396). Before: STATED ONLY — 6 Nov 2026 | `GoalReturn`, `pebblesInUse` | the hypothesis of the `Ω`-bound was unsatisfiable only because of the frozen execution, which the asynchronous timing does not admit any more (`frozenExecution_not_admitted`); the obligation is not discharged; note that the survey's bound is on the number of **pebbles**, which the model does not measure, and the generated obligation is the same bound on the **bits** |
| 12 | `pebbles` | `obligation_optimal_memory_pebbles` | the memory bound is tight | NOT STATED (hub task 236, 20 Nov 2026: no model, GA-no-pebble; the withdrawn row read bits where the source bounds pebbles; `RESULT_NOT_STATED`; restated after planned hub task 396). Before: STATED ONLY — 6 Nov 2026 | `GoalReturn`, `Common.bits` | the lower-bound half is not discharged any more (it rested on the frozen execution); the upper-bound half is a `Claim`, and it is false in this model |
| 13 | `memoryless-pebbles` | `obligation_Pattanayak2024Memoryless_memoryless_pebbles_0` | memory `0` bits, `2` pebbles, [Pattanayak2024Memoryless] | NOT STATED (hub task 235, 20 Nov 2026: no model, no pebble, `generate_models.py` l. 203-204, and [Pattanayak2024Memoryless] does not state the row, its finite-graph results being Thms 3.1-3.2 p. 153; `RESULT_NOT_STATED`). Before: STATED ONLY — 6 Nov 2026 | `GoalEdgeExploration`, `Common.bits`, `pebblesInUse` | the model cannot host the claim; the *markers* axis is not instantiated, and the pebble count is not a measure |
| 14 | `trees-perpetual` | `obligation_Diks2004Tree_trees_perpetual_0` | memory `O(log Δ)`, [Diks2004Tree] | **PROVED** | `GoalPerpetual`, `Common.bits` | `TreesPerpetualUpper.obligation_Diks2004Tree_trees_perpetual_0_generated` (5 Nov 2026; `Survey/Exploration/TreesPerpetualUpper.lean`). Witness: CHOOSE-NEXT (`TreesPerpetualUpper.cnAlg`, Diks et al. 2004, Prop. 2.2), which solves **every** admitted tree under every fair async schedule (`ChooseNext.chooseNext_solves_all`) and admits trees of every size (`chooseNext_admits_star`, `trees_perpetual_upper_nonvacuous`). Memory (measure D2, `usedMemory`): the stored arrival port is always a valid port of the current node (`chooseNext_entry_valid`), so CHOOSE-NEXT takes at most `Δ + 1` memory contents with `Δ` the **true** maximum degree (`chooseNext_usedMemory_card_le`), i.e. `bits ≤ ⌊log₂ Δ⌋ + 1` (`chooseNext_bits_le_maxDeg`), hence `≤ 1·⌊log₂ (degree w)⌋ + 1` for the model's `degree w = w.D ≥ Δ` (`chooseNext_bits_le`). Time is not constrained by the generated obligation (`Bound.finite`) |
| 15 | `trees-perpetual` | `obligation_lb_Diks2004Tree_trees_perpetual_0` | memory `≥ ⌈log Δ⌉` for every `Δ`, [Diks2004Tree] | **PROVED** — 6 Nov 2026 | `GoalPerpetual`, `Common.bits` | The generated statement changed (the one-instance defect): it is now **per maximum degree** — every algorithm that admits an instance and solves every admitted tree has, for every admitted `w₀`, an admitted tree with the same maximum degree on which `⌊log₂ Δ⌋ ≤ bits`. Before it asked for one admitted instance, which the star with two leaves (or any tree of maximum degree one) met. `TreesPerpetualLower.obligation_lb_Diks2004Tree_trees_perpetual_0_generated` = `trees_perpetual_bits_each_degree`: the star with `Δ` leaves (`star_bits_ge`: every solving agent uses `≥ Δ` memory values, so `⌊log₂ Δ⌋ ≤ bits`, memory measure D2); for `Δ ≤ 1` the bound is `0`. Non-vacuity: `ChooseNext.chooseNext_solves` (Diks et al. 2004, Prop. 2.2: CHOOSE-NEXT solves every admitted tree under fair async schedules). Before: **PROVED** — 2 Nov 2026, on the one-instance reading. |
| 16 | `trees-perpetual` | `obligation_optimal_memory_trees_perpetual` | the memory bound is tight, `Θ(log Δ)` | **PROVED** — 6 Nov 2026 | `GoalPerpetual`, `Common.bits` | The generated statement changed (the one-instance defect): the lower half is now the **growth** reading (some `c > 0` and, for every `N`, an admitted tree with `⌊log₂ Δ⌋ ≥ N` and `⌊log₂ Δ⌋ ≤ c · bits + c`), the survey's `Θ` being asymptotic. `TreesPerpetualUpper.obligation_optimal_memory_trees_perpetual_generated`: the upper half is row 14, the lower half `TreesPerpetualLower.trees_perpetual_bits_growth` (`c = 1`, the star with `2^N` leaves or more, from `trees_perpetual_bits_unbounded`). Non-vacuous: the same CHOOSE-NEXT. Before: **PROVED** — 5 Nov 2026, the lower half on the one-instance reading. |
| 17 | `trees-stop` | `obligation_Ambuhl2011Tree_trees_stop_0` | memory `O(log n)`, [Ambuhl2011Tree] | **PROVED** — 11 Nov 2026 | `GoalStop`, `Common.bits`, `coverTime` | `TreeLog.obligation_Ambuhl2011Tree_trees_stop_0_generated` (`MobilityMatters/Survey/Exploration/TreeLog/Rows.lean`), with `C = CL = 92·size(Lc + 20) + 2000` (`Lc` the length of the compiled `VERIFY`): on **every** instance (admitted or not) `bits ≤ CL·log₂ n + CL`; the explorer halts at its start, so it solves `ExploreStop` (`Rows.logS_solves`). Algorithm (`logProgram`, one agent, one control state, a register; not Ambühl et al.'s): for `q = 1, 2, …` the agent evaluates `VERIFY(q)` from its start using only *queries* — walk `k` steps of the basic walk from the dart `(s, 0)`, turn back or not, `m` more steps, read (degree, port), walk the same way back (the walk is reversible) — and halts at the start after sweeping the first `q` steps once `VERIFY(q)` holds. `VERIFY(q)` guesses a pairing of the steps `1..q` (each step with the step that crosses the same edge back) by an *oracle* (the steps whose walks agree with the walk back from step `k` for `q` steps, one of two chosen by the side of a chord) and checks it: non-crossing involution, closing ports, consecutive departures, back at port `0`. Proofs: **soundness on every port graph** (`TreeLog.Sound.sound`: a pairing passing the checks covers every branch at the start and has `Σ_c sz(s,c) = q/2`, hence `q ≤ 2n² + 1` by `sz_le_card`); **completeness on trees** (`TreeLog.Oracle.checks_muO`: at `q = L` the oracle returns the true pairing, since an observation period of the tour of a tree is `0` or `L/2` and then reverses an edge — `TreeLog.Shift.per_cases`, via `Displace.displacement`); `VERIFY` is a program of a small structured language with clamped store (`TreeLog.Lang`, `compile_correct`), proved against its specification (`TreeLog.Verify.verify_spec`, `allOk_iff`); the machine walks the queries (`TreeLog.Machine.frame_run`, `sim_step`, `verify_run`); register = packing of 44 numbers `≤ 4q + 4 + n + Lc + 3` (`TreeLog.Bound.bnd_step`, `size_regL_le`). Non-admitted instances: a halting run has level `≤ 2n² + 1` (`TreeLog.Run.halt_bound`), so `bits ≤ CL·log₂ n + CL` (`TreeLog.World.size_halting`); a run that never halts reaches every level, so its register is unbounded and `registerBits = 0` (`TreeLog.Rows.unboundedL`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. See `proof/tree-polylog-progress.md`, Part II. Before: STATED ONLY — 11 Nov 2026. |
| 18 | `trees-stop` | `obligation_lb_Diks2004Tree_trees_stop_0` | memory `Ω(log log log n)` on the trees of maximum degree 3, [Diks2004Tree] Thm 3.2 | PROVED (`DiksLower.obligation_lb_Diks2004Tree_trees_stop_0_generated`) — 15 Nov 2026: hub task 9, accepted 15 Nov 2026 on the user's instruction (accepting commit pending); the theorem states the generated row over the generated model, axioms propext, Classical.choice, Quot.sound. Before: STATED ONLY — 10 Nov 2026 | `GoalStop`, `Common.bits` | **Statement changed (10 Nov 2026, fix queue):** the source's class is in the statement, `NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => ⌊log₂ ⌊log₂ ⌊log₂ n⌋⌋⌋) (fun w => M.degree w ≤ 3)` (reviewed table `INSTANCE_CLASS` of `scripts/formalize.py`; `M.degree w` is the instance's degree bound `D`): an algorithm need only explore with stop the trees of maximum degree at most 3, and the hard tree must be one of them ([Diks2004Tree] Thm 3.2: "A robot which can explore with stop any n-node tree of maximum degree 3 must have Ω(log log log n)-bit memory"). The former proof (the star with `Δ` leaves needs `⌊log₂ Δ⌋` bits, Proposition 2.1) does not reach the class; it is kept as `TreeDiks.trees_stop_all_trees_lower`, a theorem about algorithms that explore **every** tree, not the row. Non-vacuous in the class: `TreeDiks.trees_stop_degree_three_solver` (STACK-OF-PORTS admits the path, of degree bound 2, and explores with stop every admitted tree of the class). Missing: Diks's construction of Theorems 3.1–3.2 (for a robot with `K` states, two trees of maximum degree 3 built from its behaviour on long paths, of size at most `2(4K)^{4K}`), adapted to the per-instance memory measure. Before: **PROVED (WEAKENED: BOUNDED-DEGREE PRECONDITION MISSING)** — 6 Nov 2026, by the stars, which the source's class excludes. |
| 19 | `trees-return` | `obligation_Diks2004Tree_trees_return_0` | memory `O(log² n)`, [Diks2004Tree] | **PROVED** — 11 Nov 2026 | `GoalReturn`, `Common.bits`, `coverTime` | `TreePolylog.obligation_Diks2004Tree_trees_return_0_generated` (`MobilityMatters/Survey/Exploration/TreePolylog/Rows.lean`), with `C = 10000`: on **every** instance (admitted or not) `bits ≤ 10000·(log₂ n)² + 10000`. Algorithm (`polyProgram`, one agent, one control state, a register): a corrected variant of Diks's `EXPLORE` — recursive calls `Explore_j(x,p)` (value of the branch if `< 2^j`, else FAIL), descent along the unique FAIL port, parent recovery by re-scanning with `Explore_{j-1}`; the parent port is pushed with its depth only when it is not the strict unique maximum of the other ports (the paper's recovery rule can pick a light child: see `proof/tree-polylog-progress.md` §1); top loop `k = 1, 2, …` at the start. Proofs: call/return simulation on **every port graph** in terms of non-backtracking walks (`Call.call_spec`, by induction on `j`: scan, descent, return lemmas), entries bounded by a telescoping argument (`Bm`, `Bm_tele`), field bounds a syntactic invariant (`WF.mstep_wf`), register = injective packing (`Encode.regOf`, `size_pack_le`). Non-admitted instances: a halting run has all branches at the start finite, and a finite branch has at most `n` walks (`NBWalk.pump`, `NBCount.sz_le_card`), so the level is `≤ log₂ n + 1` (`World.K_le_log`); a run that never halts reaches every level, so its register is unbounded and `registerBits = 0` (`Rows.unbounded_of_no_good`). `Solves`: every admitted tree, every fair asynchronous schedule (`Rows.poly_solves`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Before: STATED ONLY — 6 Nov 2026. |
| 20 | `trees-return` | `obligation_Ambuhl2011Tree_trees_return_1` | memory `O(log n)`, [Ambuhl2011Tree] | **PROVED** — 11 Nov 2026 | `GoalReturn`, `Common.bits`, `coverTime` | `TreeLog.obligation_Ambuhl2011Tree_trees_return_1_generated` (`MobilityMatters/Survey/Exploration/TreeLog/Rows.lean`), with `C = CL`: on **every** instance (admitted or not) `bits ≤ CL·log₂ n + CL`; `Solves`: every admitted tree, every fair asynchronous schedule, halting at the start (`Rows.logR_solves`, `Rows.log_explores`). Algorithm (`logProgram`, one agent, one control state, a register; not Ambühl et al.'s): for `q = 1, 2, …` the agent evaluates `VERIFY(q)` from its start using only *queries* — walk `k` steps of the basic walk from the dart `(s, 0)`, turn back or not, `m` more steps, read (degree, port), walk the same way back (the walk is reversible) — and halts at the start after sweeping the first `q` steps once `VERIFY(q)` holds. `VERIFY(q)` guesses a pairing of the steps `1..q` (each step with the step that crosses the same edge back) by an *oracle* (the steps whose walks agree with the walk back from step `k` for `q` steps, one of two chosen by the side of a chord) and checks it: non-crossing involution, closing ports, consecutive departures, back at port `0`. Proofs: **soundness on every port graph** (`TreeLog.Sound.sound`: a pairing passing the checks covers every branch at the start and has `Σ_c sz(s,c) = q/2`, hence `q ≤ 2n² + 1` by `sz_le_card`); **completeness on trees** (`TreeLog.Oracle.checks_muO`: at `q = L` the oracle returns the true pairing, since an observation period of the tour of a tree is `0` or `L/2` and then reverses an edge — `TreeLog.Shift.per_cases`, via `Displace.displacement`); `VERIFY` is a program of a small structured language with clamped store (`TreeLog.Lang`, `compile_correct`), proved against its specification (`TreeLog.Verify.verify_spec`, `allOk_iff`); the machine walks the queries (`TreeLog.Machine.frame_run`, `sim_step`, `verify_run`); register = packing of 44 numbers `≤ 4q + 4 + n + Lc + 3` (`TreeLog.Bound.bnd_step`, `size_regL_le`). Non-admitted instances: a halting run has level `≤ 2n² + 1` (`TreeLog.Run.halt_bound`), so `bits ≤ CL·log₂ n + CL` (`TreeLog.World.size_halting`); a run that never halts reaches every level, so its register is unbounded and `registerBits = 0` (`TreeLog.Rows.unboundedL`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. See `proof/tree-polylog-progress.md`, Part II. Before: STATED ONLY — 11 Nov 2026. |
| 21 | `trees-return` | `obligation_lb_Diks2004Tree_trees_return_0` | memory `≥ Ω(log n)`, [Diks2004Tree] | **PROVED** — 6 Nov 2026 | `GoalReturn`, `Common.bits` | `TreeDiks.obligation_lb_Diks2004Tree_trees_return_0_generated` (`c = 3`, the path of `2N + 5` nodes). Diks's proof (pigeonhole on the state at the first visit of a node, over all starts) compares *different* instances, which the per-instance measure does not allow; the proof is a one-run argument (`path_L_le`): on the interior of the path the view is the same everywhere (`look_interior`), so after the agent's last visit of an end its walk is driven by its memory alone; a repeated memory makes it periodic with zero drift (`drift_bound`), so it halts within `K + 2` of an end, `K` = (control values)·2^(register bits); halting at the middle gives `L ≤ K + 2` and `⌊log₂ n⌋ ≤ bits + 2` (`path_bits_ge`). Non-vacuous: STACK-OF-PORTS solves every admitted instance (`TreeDiks.trees_return_solver`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. |
| 22 | `trees-return` | `obligation_optimal_memory_trees_return` | the memory bound is tight | **PROVED** — 11 Nov 2026 | `GoalReturn`, `Common.bits` | `TreeLog.obligation_optimal_memory_trees_return_generated` (`MobilityMatters/Survey/Exploration/TreeLog/Rows.lean`) = `TreeDiks.obligation_optimal_memory_trees_return_of_upper` applied to row 20; the lower half is row 21 (`TreeDiks.obligation_optimal_memory_trees_return_lower`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Before: STATED ONLY — 11 Nov 2026. |
| 23 | `designer-labels` | `obligation_Cohen2008Label_designer_labels_0` | memory `O(1)`, time `O(m)`, [Cohen2008Label] Thm 2.1 | NOT STATED (hub task 232, 20 Nov 2026: no model, advice = labels unimplemented, `generate_models.py` l. 205-206; `RESULT_NOT_STATED`). Before: STATED ONLY — 6 Nov 2026 | `GoalStop`, `Common.bits`, `coverTime` | the model cannot host the claim; the *advice* axis (the designer's labels) is not instantiated |
| 24 | `designer-labels` | `obligation_Cohen2008Label_designer_labels_1` | memory `O(log Δ)`, time `O(Δ^{10} m)`, [Cohen2008Label] Thm 3.1 | NOT STATED (hub task 232, 20 Nov 2026: no model, advice = labels unimplemented, `generate_models.py` l. 205-206; `RESULT_NOT_STATED`). Before: STATED ONLY — 6 Nov 2026 | `GoalStop`, `Common.bits`, `coverTime` | the model cannot host the claim; the *advice* axis is not instantiated |
| 25 | `designer-labels` | `obligation_optimal_memory_designer_labels` | the memory bound is tight | NOT STATED (hub task 232, 20 Nov 2026: no model, advice = labels unimplemented, `generate_models.py` l. 205-206; `RESULT_NOT_STATED`). Before: STATED ONLY — 6 Nov 2026 | `GoalStop`, `Common.bits` | the required advice axis is missing; no faithful generated-model witness is established |
| 26 | `designer-ports` | `obligation_Ilcinkas2008Ports_designer_ports_0` | period `4n-2`, [Ilcinkas2008Ports] Thm 1 | PROVED (`DesignerPortsIlcinkas.obligation_Ilcinkas2008Ports_designer_ports_0_proved`) — hub task 137, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 6 Nov 2026 ; proof submitted 18 Nov 2026 (hub task 137: `DesignerPortsIlcinkas.obligation_Ilcinkas2008Ports_designer_ports_0_proved`, MobilityMatters/Survey/Exploration/DesignerPortsIlcinkas.lean; independent automated review ok; coordinator acceptance pending) | `GoalPeriodic`, `PeriodicWithin`, `coverTime` | the model cannot host the claim; the *advice* axis (the designer's ports) is not instantiated, and the **period** is not a measure of the framework's `Model` |
| 27 | `designer-ports` | `obligation_Gasieniec2008Periodic_designer_ports_1` | period `3.75n-2`, [Gasieniec2008Periodic] | PROVED (`DesignerPortsPeriod.obligation_Gasieniec2008Periodic_designer_ports_1`) — hub task 6381, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 6 Nov 2026; proof submitted 23 Dec 2026 (hub task 6381: `DesignerPortsPeriod.obligation_Gasieniec2008Periodic_designer_ports_1`, MobilityMatters/Survey/Exploration/Rows/DesignerPortsPeriod.lean; independent automated review ok; coordinator acceptance pending) | `GoalPeriodic`, `PeriodicWithin` | the time of `model_designer_ports` is the period (hub task 124) |
| 28 | `designer-ports` | `obligation_Czyzowicz2012Periodic_designer_ports_2` | period `3.5n-2`, [Czyzowicz2012Periodic] | PROVED (`DesignerPortsPeriod.obligation_Czyzowicz2012Periodic_designer_ports_2`) — hub task 6381, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 6 Nov 2026; proof submitted 23 Dec 2026 (hub task 6381: `DesignerPortsPeriod.obligation_Czyzowicz2012Periodic_designer_ports_2`, MobilityMatters/Survey/Exploration/Rows/DesignerPortsPeriod.lean; independent automated review ok; coordinator acceptance pending) | `GoalPeriodic`, `PeriodicWithin` | the time of `model_designer_ports` is the period (hub task 124) |
| 29 | `designer-ports` | `obligation_Kosowski2012Decomposition_designer_ports_3` | period `4n-2` for an oblivious agent, [Kosowski2012Decomposition] | PROVED (`DesignerPortsOblivious.obligation_Kosowski2012Decomposition_designer_ports_3`) — hub task 7363, accepted 27 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 6 Nov 2026; proof submitted 27 Dec 2026 (hub task 7363: `DesignerPortsOblivious.obligation_Kosowski2012Decomposition_designer_ports_3`, MobilityMatters/Survey/Exploration/Rows/DesignerPortsOblivious.lean; independent automated review ok; coordinator acceptance pending) | `GoalPeriodic`, `PeriodicWithin`, `coverTime` | the time of `model_designer_ports` is the period (hub task 124); the survey marks this result **unverified** |
| 30 | `designer-ports` | `obligation_lb_Czyzowicz2012Periodic_designer_ports_0` | period `≥ 2n-2` for every `n`, [Czyzowicz2012Periodic] | PROVED (`DesignerPortsLower.obligation_lb_Czyzowicz2012Periodic_designer_ports_0_proved`) — hub task 124, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 6 Nov 2026 | `GoalPeriodic`, `PeriodicWithin` | The generated statement changed (the one-instance defect): it is now **per size** — for every admitted `w₀`, an admitted instance with the same number of nodes on which the time is unbounded or at least `2n - 2` (on every `n`-node tree every edge is traversed in both directions). Before it asked for one admitted instance, which the instance of one node met (`2 · 1 - 2 = 0`). Not discharged: the model cannot host the period (the `time` of the model is not the period, and the designer's ports are not instantiated). Before: STATED ONLY (statement corrected 24 Oct, `verify/ranking-notes.md`, "Needs rows: audit 24 Oct"). |
| 31 | `designer-ports` | `obligation_optimal_memory_designer_ports_upper` | the memory bound is tight | PROVED (`DesignerPortsPeriod.obligation_optimal_memory_designer_ports_upper`) — hub task 6381, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 6 Nov 2026; proof submitted 23 Dec 2026 (hub task 6381: `DesignerPortsPeriod.obligation_optimal_memory_designer_ports_upper`, MobilityMatters/Survey/Exploration/Rows/DesignerPortsPeriod.lean; independent automated review ok; coordinator acceptance pending) | `GoalPeriodic`, `Common.bits` | the program chooses the port labelling in `model_designer_ports` (hub task 124) |
| 32 | `designer-ports` | `obligation_optimal_time_designer_ports` | the period bound is tight, `Θ(n)` | PROVED (`DesignerPortsTime.obligation_optimal_time_designer_ports_proved`) — hub task 6380, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 6 Nov 2026 | `GoalPeriodic`, `PeriodicWithin` | The generated statement changed (the one-instance defect): the lower half is now the **growth** reading (some `c > 0` and, for every `N`, an admitted instance of at least `N` nodes on which the time is unbounded or `n ≤ c · time + c`), the survey's `Θ(n)` being asymptotic; before it asked for one admitted instance, which the instance of one node met. Not discharged: the upper half is not discharged, (since hub task 124 the time of the model is the period). Before: STATED ONLY. |
| 33 | `directed-pebble` | `obligation_Fraigniaud2004Digraphs_directed_pebble_0` | memory `O(n Δ_out log n)`, [Fraigniaud2004Digraphs] | NOT STATED (hub task 233, 20 Nov 2026: no model, no pebble, `generate_models.py` l. 201-202, and GA-bidirected; `RESULT_NOT_STATED`). Before: STATED ONLY — 6 Nov 2026 | `GoalStop`, `Common.bits`, `coverTime` | the model cannot host the claim; the *direction* and *markers* axes are not instantiated, and the port-labelled graph of the engine is undirected |
| 34 | `directed-pebble-known-n` | `obligation_Bender2002Pebble_directed_pebble_known_n_0` | time `O(N² n⁶ Δ_out²)`, [Bender2002Pebble] Thm 3.1 | NOT STATED (hub task 234, 20 Nov 2026: no model, GA-no-pebble and GA-bidirected, self-loop padding outside SimpleGraph; the withdrawn row was a placeholder with every bound finite; `RESULT_NOT_STATED`; restated after planned hub tasks 393/396). Before: STATED ONLY — 6 Nov 2026 | `GoalStop`, `coverTime`, `Common.bits` | the model cannot host the claim; the *direction*, *knowledge* and *markers* axes are not instantiated |
| 35 | `directed-labelled` | `obligation_Deng1999Exploring_directed_labelled_0` | time `φ^{O(φ)} m`, [Deng1999Exploring] Thm 3 | NOT STATED (hub task 233, 20 Nov 2026: the composed engine reads digraphs as bidirected, engine finding GA-bidirected, `Core.lean` l. 1020-1026, `AgentsRound.lean` l. 113-117; `RESULT_NOT_STATED`). Before: STATED ONLY — 6 Nov 2026 | `GoalStop`, `coverTime` | the model cannot host the claim; the *direction* and *node-ids* axes are not instantiated, and the deficiency `φ` is not in the interface |
| 36 | `directed-labelled` | `obligation_Albers2000Exploring_directed_labelled_1` | time `φ^{O(log φ)} m`, [Albers2000Exploring] | NOT STATED (hub task 233, 20 Nov 2026: the composed engine reads digraphs as bidirected, engine finding GA-bidirected, `Core.lean` l. 1020-1026, `AgentsRound.lean` l. 113-117; `RESULT_NOT_STATED`). Before: STATED ONLY — 6 Nov 2026 | `GoalStop`, `coverTime` | the model cannot host the claim |
| 37 | `directed-labelled` | `obligation_Fleischer2005Exploring_directed_labelled_2` | time `O(φ⁸ m)`, [Fleischer2005Exploring] | NOT STATED (hub task 233, 20 Nov 2026: the composed engine reads digraphs as bidirected, engine finding GA-bidirected, `Core.lean` l. 1020-1026, `AgentsRound.lean` l. 113-117; `RESULT_NOT_STATED`). Before: STATED ONLY — 6 Nov 2026 | `GoalStop`, `coverTime` | the model cannot host the claim; the survey marks this result **draft** |
| 38 | `dynamic-ring` | `obligation_Ilcinkas2018Ring_dynamic_ring_0` | time `n + n/max{1,T-1} (δ-1) + O(δ)`, [Ilcinkas2018Ring] Thm 3 | PROVED (`RowsDynamicRing.obligation_Ilcinkas2018Ring_dynamic_ring_0_at_model`) — hub task 6080, booked 23 Dec 2026 on the user's decision: the row does not mention `M` (the framework's `Model` has no field for `T` or `δ`), it is stated over `Assemble.DynamicRingInterval.IWorld`, on which `model_dynamic_ring` is built, as other counted rows are. Earlier: STATED ONLY (hub task 394, accepted 2 Dec 2026, generator 2b 3 Dec 2026: restated as `Assemble.DynamicRingInterval.IlcinkasUpper ℕ` over the T-interval-connected, δ-recurrent evolving ring class; does not mention `M` since `Model` has no T or δ field, so then no `_at_model` credit. Partial T = 1 upper bound proved in `Assemble/DynamicRingInterval.lean` as `stubborn_explores`: `(n + 2)·δ` rounds). Earlier: NOT STATED (hub task 235, 20 Nov 2026) | `DynamicRingInterval.Explores`, `explorationTime` | Thm 3 (p. 1158) for every `N ≥ 3`, `T ≥ 1`, `δ ≥ 1`, every start and orientation |
| 39 | `temporal-offline` | `obligation_Erlebach2021Temporal_temporal_offline_0` | time `O(n²)`, [Erlebach2021Temporal] | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 6 Nov 2026 | `GoalPerpetual`, `coverTime` | the model cannot host the claim; the *dynamics* and *knowledge* (`map`) axes are not instantiated |
| 40 | `temporal-offline` | `obligation_lb_Erlebach2021Temporal_temporal_offline_0` | time `≥ Ω(n²)`, [Erlebach2021Temporal] | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 6 Nov 2026 | `GoalPerpetual`, `coverTime` | the hypothesis of the `Ω`-bound was unsatisfiable only because of the frozen execution, which the asynchronous timing does not admit any more (`frozenExecution_not_admitted`); the obligation is not discharged |
| 41 | `temporal-offline` | `obligation_optimal_time_temporal_offline` | the time bound is tight | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 6 Nov 2026 | `GoalPerpetual`, `coverTime` | neither half is discharged, and the dynamics and map axes are missing |

## Rows added with the survey of 2 November 2026

The survey's version of 2 November 2026 added the variant `dynamic-labelled`, three results
and two questions to `temporal-offline`, and a second question to `directed-pebble`.  None
of them can be hosted by the generated model (5 Nov 2026 audit):

| # | variant | obligation (in `Claims.exploration`) | the survey's claim | status | what is missing |
|---|---|---|---|---|---|
| 42 | `temporal-offline` | `obligation_Kammer2026Weisfeiler_temporal_offline_1` | time `O(σ n log³ n)`, [Kammer2026Weisfeiler] | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 6 Nov 2026 | the *dynamics* (`1-interval`) and *knowledge* (`map`) axes are not instantiated, so the model is a static graph explored by a uniform agent, possibly with a measured register; the generated obligation also leaves the time unconstrained (`σ` is not in the interface) |
| 43 | `temporal-offline` | `obligation_Lahtin2026Exploration_temporal_offline_2` | time `O(μ n log μ)`, [Lahtin2026Exploration] | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 6 Nov 2026 | as row 42 (`μ` is not in the interface) |
| 44 | `temporal-offline` | `obligation_Adamson2026Exploration_temporal_offline_3` | time `O(n^{4/3} tw^{9/2} log^{5/2} n)`, [Adamson2026Exploration] | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 6 Nov 2026 | as row 42 (`tw` is not in the interface) |
| 45 | `dynamic-labelled` | `obligation_Sudo2026Tight_dynamic_labelled_0` | time `O((m-n+1) n + n log² n)`, [Sudo2026Tight] Thm 1 | NOT STATED (hub task 234, 20 Nov 2026: the composed model is static, GA-static-dynamics, no window T; KT0 view richer than v2; `RESULT_NOT_STATED`; restated over the planned arbitrary-graph dynamic exploration builder, #397). Before: STATED ONLY — 6 Nov 2026 | the *dynamics* (`1-interval`) and *node-ids* (`labelled`) axes are not instantiated: the model is exploration with stop of a static anonymous graph by a uniform agent, which, by the trap argument of `StopImpossible` (proved there for `model_stop` only; its transfer to this model is not checked in Lean), no algorithm achieves, so the `Claim` would be false for a reason of shape only |
| 46 | `dynamic-labelled` | `obligation_Sudo2026Tight_dynamic_labelled_1` | time `O(ζ m + n log² n)`, [Sudo2026Tight] Thm 2 | NOT STATED (hub task 234, 20 Nov 2026: static model, GA-static-dynamics; KT1 needs neighbour identifiers, GA-nbr-ids; the withdrawn row was a placeholder with every bound finite; `RESULT_NOT_STATED`; restated after #397). Before: STATED ONLY — 6 Nov 2026 | as row 45 |
| 47 | `dynamic-labelled` | `obligation_lb_Sudo2026Tight_dynamic_labelled_0` | time `Ω((m-n+1) n)`, [Sudo2026Tight] Thm 4 | NOT STATED (hub task 234, 20 Nov 2026: static model, GA-static-dynamics; trees admitted while the source has m ≥ n, so the Ω row held trivially on paths and lacked the per-m quantifier; `RESULT_NOT_STATED`; restated after #397). Before: STATED ONLY — 6 Nov 2026 | as row 45: if, as expected, no algorithm of the model solves every admitted instance, the `NeedsOmegaTime` obligation holds only **vacuously**; the faithful proof needs the dynamic graph and the node labels |
| 48 | `dynamic-labelled` | `obligation_lb_Sudo2026Tight_dynamic_labelled_2` | time `Ω(m)`, [Sudo2026Tight] Thm 5 | NOT STATED (hub task 234, 20 Nov 2026: static model, GA-static-dynamics; KT1, GA-nbr-ids; trees admitted, trivial on paths; `RESULT_NOT_STATED`; restated after #397). Before: STATED ONLY — 6 Nov 2026 | as row 47 |
| 49 | `temporal-offline` | `obligation_lb_Carnevale2026Hiding_temporal_offline_1` | time `Ω(Δ n (1 + log(n/Δ)))`, [Carnevale2026Hiding] Thm 1.1 | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 6 Nov 2026 | **new 6 Nov 2026** (generator audit, `proof/generator-dropped-bounds-2026-11-06.md`: `n(1+\log(n/\Delta))` was unparsed, the product before a bracket is now read); as row 42, and `Δ` is read as the model's `degree` (the source's `Δ` bounds the degree of the underlying graph) |
| 50 | `perpetual` | `obligation_lb_Fraigniaud2005Automaton_perpetual_0` | memory `Ω(D log Δ)`, [Fraigniaud2005Automaton] Thm 4, Cor. 5 | PROVED — 11 Nov 2026 | `Survey/Exploration/IncDFS/Lower.lean`: `IncDFS.Lower.obligation_lb_Fraigniaud2005Automaton_perpetual_0_generated`. Cube-connected cycles `CCC(2m)` (`IncDFS/CCC.lean`; `Δ = 3`, `D ≤ 8m`, `n = 2^{2m}·2m`), the team of any size `k` at one node: a silent program's clones stay clones, the (state, light) sequence is instance-independent, a repetition makes a large `CCC` a trap, so `2m ≤ bits` until coverage and `D · log₂ Δ ≤ 4 · bits + 4`. Weaker than Cor. 5 in the degree (hub task 237): every witness has `Δ = 3`, so this is `Ω(D)` bits on cubic graphs; see the audit section. Same-model solver: row 1. Axioms: propext, Classical.choice, Quot.sound. |
| 51 | `perpetual` | `obligation_optimal_memory_perpetual` | memory `Θ(D log Δ)` | PROVED — 11 Nov 2026 | `IncDFS.Lower.obligation_optimal_memory_perpetual_generated` = ⟨row 1, row 50⟩. The lower half is the growth form of row 50 and has the same limit (hub task 237): its witnesses have `Δ = 3`, so the tightness is shown in `D` only, not in `Δ`. Axioms: propext, Classical.choice, Quot.sound. |
| 52 | `known-n` | `obligation_lb_Disser2019Pebbles_known_n_0` | memory not `O((log n)^{1−ε})` for any `ε > 0`, [Disser2019Pebbles] Cor. 25 p. 33 | PROVED (`KnownNLower.obligation_lb_known_n`) — hub task 395, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 20 Nov 2026 (hub task 235, from the #47 D2 preview; `REVIEWED_LOWER_BOUNDS`) | `GoalStop`, `Common.bits` | `QuestionT` (¬ `ClaimT`) in `model_known_n` (bound-n, `withBoundFixed`; memory the declared state count, entry port uncounted, GA-boundn-bits); the survey's `ω((log n)^{1−ε})` reading is stronger and not stated; provable on the oriented cycle (E4), proof planned hub task 395 |
| 53 | `dynamic-ring` | `obligation_lb_Ilcinkas2018Ring_dynamic_ring_0` | time `≥ n − 1 + ⌊(n − 3)/max{1, T − 1}⌋(δ − 1)`, [Ilcinkas2018Ring] Thm 4 p. 1158 | PROVED (`RowsDynamicRing.obligation_lb_Ilcinkas2018Ring_dynamic_ring_0_at_model`) — hub task 7302, accepted 26 Dec 2026 (user instruction 26 Dec 2026: 'finish as many tasks as possible'; accepting commit 3836c2f69): for every deterministic agent that sees in each round which edges at its node are present; this removes the reason of the user's decision of 23 Dec 2026 not to count the row. Caveat: the source does not define what the agent sees. Earlier: proved (RESTRICTED: for the engine's agent, which learns of an absent edge only by a failed move; `RowsDynamicRing.obligation_lb_Ilcinkas2018Ring_dynamic_ring_0_at_model`, hub task 6080) — 23 Dec 2026, user's decision: not counted as a full proof, because the source's agent may see the absent edges at its node. Earlier: STATED ONLY — 3 Dec 2026 (hub task 394, generator 2b; `REVIEWED_LOWER_BOUNDS`, `Assemble.DynamicRingInterval.IlcinkasLower ℕ`; does not mention `M`, never `_at_model` credit) | `DynamicRingInterval.Explores`, `explorationTime` | `IlcinkasLower` (Thm 4, p. 1158) restated over the T-interval-connected, δ-recurrent evolving ring class; proved for the engine's agent, NOT FORMALISED for an agent that sees its edges |

| variant | the question (in `Claims.exploration`) | status |
|---|---|---|
| `directed-pebble` | `open_directed_pebble_exploration_1` — the time–memory trade-off with a pebble on digraphs | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the *direction* and *markers* axes are not instantiated; the generated proposition is `True`) |
| `temporal-offline` | `open_temporal_offline_exploration_1` — close `Ω(Δ n (1 + log(n/Δ)))` against `O(min{n², n^{3/2} √Δ log n})` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the *dynamics* axis is not instantiated; the generated proposition is `True`) |
| `temporal-offline` | `open_temporal_offline_exploration_2` — remove the factor `μ` between `O(μ n log μ)` and `Ω(n log μ)` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (as above) |
| `dynamic-labelled` | `open_dynamic_labelled_exploration_0` — close `Ω(m)` against `O(ζ m + n log² n)` on the window | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the *dynamics* and *node-ids* axes are not instantiated; the generated proposition is `True`) |
| `dynamic-labelled` | `open_dynamic_labelled_exploration_1` — a smaller window or faster exploration for a randomized agent | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (as above; and no probability layer) |
| `dynamic-labelled` | `open_dynamic_labelled_exploration_2` — what the 1-hop view buys | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (as above) |

## The open questions

The generated propositions of `Claims.exploration` are all `True`: the generator could not
state them in terms of a measure of the model.  The status column below is the status of
the **question**, not of the generated `True`.

| variant | the question (in `Claims.exploration`) | status |
|---|---|---|
| `perpetual` | `open_perpetual_exploration_0` — the time of memory-optimal perpetual exploration | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the question is a `True` placeholder; the model time is rounds rather than edge traversals) |
| `known-n` | `open_known_n_exploration_0` — is `Ω(log n)` bits necessary when `n` is known? | **PROVED** — `KnownSize.known_n_memory_question`, registered as `Proofs.open_known_n_exploration_0`, discharges the generated `NeedsOmega` obligation in `model_known_n`. The operational bridge proves `log₂ n ≤ 3 · bits` on admitted cycles with `n ≥ 4`, with admitted witnesses above every threshold. Nonvacuity: `KnownGraphWitness.knownFamily_solves` solves **every admitted graph** by a finite universal port word under every fair execution; `KnownSize.zero_memory_admitted` supplies admitted zero-memory programs. The source Moore-agent bound remains sharper. Reingold’s logarithmic-space upper bound is still STATED ONLY. |
| `randomized` | `open_randomized_exploration_0` — the memory of a randomized agent that stops with high probability | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the model has no probability layer) |
| `one-pebble` | `open_one_pebble_exploration_0` — is `Ω(D log Δ)` memory needed with one pebble? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the *markers* axis is not instantiated) |
| `pebbles` | `open_pebbles_exploration_0` — the size of the transition function of the agent | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the *markers* axis is not instantiated) |
| `trees-stop` | `open_trees_stop_exploration_0` — can exploration with stop on trees use less memory than exploration with return? | STATED ONLY (audit, hub task 239, 22 Nov 2026: `OPEN_STATED` on the trees of maximum degree at most 3, as `bits = o(log n)` for some algorithm solving all of them; an open question, not counted; over all trees it is false in the model, `TreeDiks.star_bits_ge_stop`). Before: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True` |
| `designer-ports` | `open_designer_ports_exploration_0` — close the constants `2n-2` and `3.5n-2` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the period is not a measure of the model) |
| `designer-ports` | `open_designer_ports_exploration_1` — the trade-off between period and memory | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the period is not a measure of the model) |
| `directed-pebble` | `open_directed_pebble_exploration_0` — close `Ω(n log Δ_out)` against `O(n Δ_out log n)` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the *direction* and *markers* axes are not instantiated) |
| `directed-pebble-known-n` | `open_directed_pebble_known_n_exploration_0` — improve the running time `O(N² n⁶ Δ_out²)` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the *direction*, *knowledge* and *markers* axes are not instantiated) |
| `directed-labelled` | `open_directed_labelled_exploration_0` — close `Ω(φ² m)` against `O(φ⁸ m)` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the *direction* and *node-ids* axes are not instantiated) |
| `temporal-offline` | `open_temporal_offline_exploration_0` — tight bounds for grids, bounded degree, planar temporal graphs | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (the *dynamics* axis is not instantiated) |

## What is proved in `MobilityMatters/Survey/Exploration/Goal.lean`

* the five goals, each of them the shared predicate of `MobilityMatters.Problems`
  (`GoalReturn_iff`, `GoalStop_iff`, `GoalPerpetual_iff`, `GoalPeriodic_iff`) and, for the
  three values of the atlas axis, the goal of `Problems.Termination` at that value
  (`GoalReturn_eq_axis`, `GoalStop_eq_axis`, `GoalPerpetual_eq_axis`);
* the inclusions between the goals: with return implies with stop implies perpetual
  (`GoalReturn.imp_stop`, `GoalStop.imp_perpetual`), the periodic goal implies the
  perpetual one (`periodicWithin_periodic`), and the atlas order on the requirement is
  sound (`goal_anti`);
* the goals read in the vocabulary of `MobilityMatters.Common.Goals`
  (`goalPerpetual_iff_exploration`, `goalPeriodic_iff_perpetualExploration`,
  `goalStop_exploration`, `goalStop_terminating`, `goalStop_terminatingExploration`,
  `goalReturn_terminating`);
* the goals read on the walk of an entity in an **execution** of the Look–Compute–Move
  engine of `MobilityMatters.Common.Round` (`ExecutionWalk`, `ExecutionExplores`,
  `ExecutionWalk_inactive`, and the trivial execution `trivialExec` with
  `trivialExec_explores`);
* the measures: `coverTime` (with `coverTime_spec`, `coverTime_min`, `exists_coverTime`),
  `stopTime` (with `stopTime_spec`, `coverTime_le_stopTime`), `PeriodicWithin`, the memory
  `Common.bits` of `Common/Memory.lean` (with `memory_mono`,
  `memory_of_memoryless_agent`), `pebblesInUse` (with `pebblesInUse_le_iff`,
  `pebblesInUse_le_one`);
* the sanity lemmas: every goal is met on the trivial one-node instance
  (`trivialWalk_return`, `trivialWalk_stop`, `trivialWalk_perpetual`,
  `trivialWalk_periodic`, `trivialWalk_edgeExploration`), and every goal fails on some
  walk, so none of them is vacuous (`stuckWalk_not_stop`, `stuckWalk_not_return`,
  `stuckWalk_not_perpetual`, `stuckWalk_not_periodic`, `stuckWalk_not_edgeExploration`,
  `altWalk_not_stop`, `altWalk_not_return`, `stopWalk_not_periodic`, and the four
  `…_not_trivial` lemmas); the stopping goal and the periodic goal are incomparable
  (`stop_ne_periodic`).

## What is proved in `MobilityMatters/Survey/Exploration/Proofs.lean`

* **the instance**: the ring of three nodes with the team of the algorithm
  (`exploration3Instance`, `exploration3Instance_n`, `exploration3Instance_team`), well
  formed for the axes of every variant whose topology is the arbitrary one
  (`exploration3Instance_ok`);
* **the frozen execution**: the execution in which the adversary never activates the
  agent (`frozenExecution`, `frozenExecutionAux`, `frozenSchedule`, with
  `frozenExecution_conf`, `frozenExecution_agent`, `frozenExecution_ok`), and the fact
  that the asynchronous timing does **not** admit it (`frozenExecution_not_admitted`):
  the timing is read through the shared ASYNC bridge, whose adversary is fair;
* **the facts about the engine**: a walk that never moves meets no termination
  requirement of the family (`termination_goal_fails`, `fin_exists_ne`,
  `frozenExecution_goal_fails`, `frozenExecution_read_fails`), and the goal of the
  family read on an execution (`read_exploration`);
* **the open question of the variant `known-n`**, answered non-vacuously
  (`KnownSize.known_n_memory_question`, `KnownSize.known_n_nonvacuous`), with the source Moore-agent lemmas retained.

The four `stop` impossibility rows have a fair operational proof. The twelve other
lower-bound rows formerly justified by frozen executions remain `STATED ONLY`.

## Audit of the variant modules (23 October 2026, obligations lane)

`MobilityMatters/Variants/Exploration/{Model,KnownN,OnePebble,Perpetual,TreesReturn}.lean` were
checked against the 41 obligations. The 24 October bridge upgrades the `known-n` open question; other rows keep their status. Reasons, by piece:

| piece | what it proves | why it discharges no obligation |
|---|---|---|
| `KnownN`: source cycle bounds, plus `KnownSize.known_n_memory_question` | the source `n`-state bound and an operational `Ω(log n)` memory bridge | The generated question is now proved: fixed-team bound-indexed programs, read-only labels, finite-control cycle bound, admitted worst-case witnesses, and a family solving every admitted bounded-size graph. This does not discharge the separate tree, pebble or perpetual-exploration obligations. |
| `OnePebble`: `step_injective`, `repeated_iterate`, `lemma1_return` | Lemma 1 of [Fraigniaud2005Space] on a cycle segment | warm-up (pigeonhole); not the Ω(log n) of [Fraigniaud2006Reduced] (row 9, needs the trap graphs of Theorem 5) nor Theorem 3 (row 8, an upper bound). |
| `Perpetual`: `repeated_state`, `state_periodic`, `colour_periodic` | periodicity of a finite-state robot | warm-up; rows 1, 14, 15 are the upper bound `O(D log Δ)`, `O(log Δ)` and the `⌈log Δ⌉` bound, none stated. |
| `TreesReturn`: `walk_repeat`, `counter_bits` | repetition of a walk; a counter of `N` values needs `⌈log₂ N⌉ ≤ N` bits | a counting fact, not a lower bound. Rows 17, 19-22 (Ambühl and Diks bounds) need the tree analysis, stated only. |

The headline trap constructions (Dieudonné, Diks, Fraigniaud, Disser) remain `STATED ONLY`, and
every other row keeps the reason recorded above. Build: `lake build
MobilityMatters.Survey.Exploration.Proofs` is green.

## Change, 23 October 2026: the knowledge axis, value `bound-n`

`model_known_n`, `model_randomized` and `model_directed_pebble_known_n` are now `assembleKnown axes familyGoal` (`Assemble/GraphAgents.lean`, section "Knowledge of a bound on the size"; generated by `scripts/generate_models.py`). The algorithm of the model is a family `N ↦ A_N` (`withBound`), an instance is a graph together with the bound `N ≥ n` the agent is told, the goal and the time are those of `A_N` on the graph, the memory is the memory of the program `A_N`, and the size in which bounds are written is `N`. The bound is not an input of the Compute phase: that would give a constant-state agent `log N` bits for free and make the memory lower bound false by definition. Every algorithm of the uniform model is a constant family (`withBound_solves_const`, `withBound_admits_const`), so knowing a bound only helps. All other models are unchanged (`assembleKnown_of_ne`). On 24 October, the known-size question became an actual `NeedsOmega` obligation and was discharged by `KnownSize.known_n_memory_question`; nonvacuity is established by `KnownSize.known_n_nonvacuous`. The Reingold upper bound still needs the logarithmic-space construction. `withBound` now puts fixed team size in the algorithm type, eliminating families with empty admission caused by varying team size. The operational adapter also preserves the input identifier, which is not counted as working memory.

## Change, 6 November 2026: the one-instance defect (rows 15, 16, 30, 32)

Four lower bounds were read on **one** instance (`∃ w, admits ∧ f w ≤ μ`), which the smallest
instance of the variant meets (the bound `⌊log₂ Δ⌋` or `2n - 2` is `0` there). `scripts/formalize.py`
now states them as the source states them (`PER_INSTANCE_UNIFORM`, helpers `_per_value_lb` and
`_growth_lb`): rows 15 and 30, exact bounds on every value, **per value** of the parameter (the
maximum degree, the size); rows 16 and 32, the lower halves of `Θ` claims, with the **growth
clause** (`N ≤ f`). Rows 15 and 16 are re-proved
(`TreesPerpetualLower.trees_perpetual_bits_each_degree`, `trees_perpetual_bits_growth`, from the
star argument `star_bits_ge`); rows 30 and 32 stay STATED ONLY. Axioms: `propext`,
`Classical.choice`, `Quot.sound`.

## Historical change, 5 November 2026: the upper bound and the tightness of `trees-perpetual`

The finite-control and time-model descriptions in the audit below are historical and superseded by the register and time definitions discussed in the 6 November audit below.

`MobilityMatters/Survey/Exploration/TreesPerpetualUpper.lean` (new) proves rows 14 and 16 over
`model_trees_perpetual`: `obligation_Diks2004Tree_trees_perpetual_0_generated` (memory
`O(log Δ)`) and `obligation_optimal_memory_trees_perpetual_generated` (`Θ(log Δ)`, with row 15).
The witness is CHOOSE-NEXT; `ChooseNext.lean` now also exports the explicit form
`chooseNext_solves_all` (the existential `chooseNext_solves` is unchanged).  The memory bound is
proved with the **true** maximum degree (`maxDeg`), not only with the port bound `w.D` that the
model's `degree` measure reads, so the result does not lean on the slack between the two.
`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`.  Build:
`lake build MobilityMatters.Survey.Exploration.TreesPerpetualUpper` (exit 0).  The module is not
yet imported by `MobilityMatters.lean`.

**Why the other rows stay `STATED ONLY`** (audit of the same day; pitfalls checked: a `Claim`
witness admitting no instance, a fixed-team `NeedsOmega`, refutations from the shape).

* **A uniform program has finitely many states.**  Under `assemble` the memory a program can
  use on an instance is at most `⌈log₂ (states · data · (D + 1))⌉` -- the arrival port is the
  only part that grows.  So every claim whose memory grows with `n` or `D` for an agent told
  nothing (rows 1, 17, 19, 20; the upper halves of 22) is **false in the model for a reason of
  shape** (a finite automaton does not explore every graph, [Fraigniaud2005Automaton]; nor every
  tree with stop or return, [Diks2004Tree]), and every `Ω` lower bound of those variants (rows
  18, 21, the lower half of 22) holds only **vacuously**, since no program solves every admitted
  instance.  Row 14 is the exception: the `O(log Δ)` of CHOOSE-NEXT is exactly the arrival port.
* **The assembler change that would host them**, precisely: a value of the program type for
  agents with **unbounded** memory -- a `GraphAgentProgram` whose `states` is `ℕ` (or any
  countable type) instead of `Fin p.states`, with `usedMemory` unchanged (the triples the agent
  actually takes on the instance, measure D2, already finite on every run that halts and
  well-defined as a `Set` otherwise) and `instanceBits := Nat.clog 2 (card of the used set)`,
  `⊤`-valued (the `timeBounded` treatment) when the set is infinite.  This lives in
  `Assemble/GraphAgents.lean` and is shared by every family assembled there, so it is not done
  here.  With it, rows 1, 17, 19–22 become statable, and the lower bounds of rows 18 and 21
  non-vacuous (the DFS with a stack of ports solves every tree with return).  Note for the
  referee: under D2 that DFS takes only `O(n)` distinct memory contents on a tree, i.e.
  `O(log n)` "bits", because the stack is determined by the current node; D2 then
  under-measures the classical storage bound, and rows 17, 19, 20 would become easy for that
  reason -- the measure should then count storage (the length of the stored word), not distinct
  contents.
* **`known-n`, row 6 (Reingold, `O(log n)` bits)**: the model hosts it (`assembleKnown`, memory
  `programBits` of `A_N`), but the only solving family in the library
  (`KnownGraphWitness.knownFamily`) runs a universal word chosen non-constructively, with no
  bound on its length; an `O(log N)` program needs a universal word of length polynomial in `N`
  for the port semantics of the engine (absolute ports, an invalid port is a stay), i.e. the
  random-walk cover-time bound of [Aleliunas1979Random] plus a union bound, or Reingold's
  construction.  Neither was in the library when this was written.  **Superseded, 21 Nov 2026 (hub task 440; wording hub task 636):** row 6 is PROVED by a counting construction of a universal dart word of length `12 (N+1)^10` (`KnownNDartWord.dartWord_covers`) walked by a word-counter program (`KnownNDartProgram.wordAlgorithm_correct`): a non-uniform family `N ↦ A_N`, `O(log N)` bits in the engine's declared-state measure (the entry port is not counted, engine finding GA-boundn-bits).  Reingold's uniform log-space generator is NOT FORMALISED.
* **Axes not instantiated** (`markers`, `advice`, `direction = directed`, `node-ids =
  labelled`, `dynamics = 1-interval`, `knowledge = map`, `algorithm = randomized`): rows 7–13,
  23–48 and their questions.  Proving them in the generated models would prove a statement
  about a *weaker* model (e.g. row 38 on a static ring, where "keep going" trivially explores)
  or a vacuous one, and neither counts.

## Register and row audit — 6 November 2026

No new generated row was proved in this audit. The following were examined and remain **STATED ONLY**:

- Rows 1, 50–51: a register-based increasing DFS needs an operational proof, a memory bound, and the trap lower bound with a global solver witness. The former claim that no uniform program can solve the model is no longer justified.
- Rows 17–22: the register can encode a traversal stack, but the existing `ChooseNext` theorem only establishes perpetual exploration. A stopping/returning traversal, its memory analysis, and non-vacuous lower bounds remain to be formalised. A straightforward stack of ports gives at best `O(n log Δ)` bits; it does not by itself establish the `O(log n)` or `O(log² n)` rows.
- Row 6: `KnownGraphWitness.knownFamily` solves all admitted graphs but uses a finite universal word without the length bound needed for logarithmic memory. A suitable polynomial-length universal sequence and operational memory proof are missing. Also `TimeBound` counts rounds over all fair schedules, not moves; arbitrary inactive rounds must be addressed before booking the generated polynomial time bound.
- Rows 7–13 and 23–49: the respective probability, marker, advice, directed, labelled, dynamic, or map features are absent, or the generated measures omit the survey quantity. These are model findings and do not justify booking refutations or vacuous lower bounds.

The `instanceTime` definition now uses the least uniform round bound when one exists, with `timeBounded` distinguishing the unbounded case. Fairness alone does not give a uniform bound on scheduler delays. The old note that the time measure is always zero and the 5 November finite-control audit are superseded. Targeted build: `lake build MobilityMatters.Survey.Exploration.TreesPerpetualUpper MobilityMatters.Survey.Exploration.KnownSize MobilityMatters.Survey.Exploration.Proofs` (exit 0). No full-library build was run.

## Register obstruction — 6 November 2026

Rows 1, 50 and 51 remain **STATED ONLY** — 6 Nov 2026. The proposed
increasing DFS does not establish row 1 under the current whole-execution
`RegBoundedOn` requirement: Fraigniaud et al., Theorem 6 and the remark before
Theorem 8, explicitly distinguish the memory used *until coverage* from the
unbounded memory used afterwards. Theorem 8 gives a single-agent obstruction
for uniform exploration on edge-coloured regular graphs. Its paper definition
requires edge coverage, whereas this model requires node coverage; a formal
transfer needs a simple-graph trap and subdivision of an untraversed edge,
as well as a bridge to the asynchronous engine. This transfer is not yet proved
in Lean, so it is not booked as a refutation or as a lower-bound witness.
`RegisterBound.used_reg_code_bounded` proves the engine-side fact that
`RegBoundedOn` bounds every encoded register on the whole admitted execution.
A memory measure up to first coverage, or an explicit size bound supplied to the
program, would describe a different model and needs an assembler change.

## Tree traversal ingredient — 6 November 2026

`TreeStopOrbit.lean` proves that every directed edge belongs to the CHOOSE-NEXT orbit and that every positive period covers all directed edges and nodes. A period exists with length at most the number of valid directed edges. This is a bound in activations of the combinatorial walk, not asynchronous rounds. The period is an external mathematical hypothesis, not an input available to the program. Both generated tree variants have `knowledge := .none`; a move counter using `n` or a test for return to an unmarked start does not implement them. Rows 17–22 remain **STATED ONLY**: the uniform terminating traversal, its register bound and operational correctness, and the non-vacuous lower bounds are still missing.

Targeted build `lake build MobilityMatters.Survey.Exploration.TreeStopOrbit`: exit 0. Axiom checks for all four new theorems: `propext`, `Classical.choice`, `Quot.sound`. The module has not been imported into the library.

## Tree rows — 6 Nov 2026 (`TreeDiksStack`, `TreeDiks`)

Two new modules, not yet imported by `MobilityMatters.lean`:
`MobilityMatters/Survey/Exploration/TreeDiksStack.lean` and
`MobilityMatters/Survey/Exploration/TreeDiks.lean`.

* **STACK-OF-PORTS solves both generated tree models** ([Diks2004Tree] Theorem 4.2;
  `TreeDiksStack.stack_solves_return`, `stack_solves_stop`): the program is
  `TreeStack.stackProgram`.  The register invariant `StackInv` (the stack of the ports
  towards the start, `parent_unique`: in a tree a node has one neighbour closer to the
  start) is preserved by every activation; until it is back at the start through its last
  port the agent follows the CHOOSE-NEXT orbit of `(start, 0)`, which it completes after one
  minimal period and then stops (`stack_run`); every fair asynchronous run applies the
  activation map at the activations (`conf_succ`, `conf_reaches`).  The register is bounded on
  every instance (`stack_regBounded`, by the stack of the deepest node).  This is the
  same-model solver of rows 18, 21 and 22 (`TreeDiks.trees_return_solver`,
  `trees_stop_solver`); it does **not** meet the memory bounds of rows 17, 19, 20.
* **Row 21 PROVED** by a one-run argument on the port-labelled path (see the row); the path
  graph is shown to be a tree (`pathGraph_isTree`, not in Mathlib).
* **Row 18 PROVED as generated**, by the star; the generated statement lacked the source's
  bounded-degree precondition.  **Superseded 10 Nov 2026** (fix queue): the statement now
  carries "trees of maximum degree 3" (`M.degree w ≤ 3`), the row is STATED ONLY and needs
  Diks's Theorem 3.2 construction, adapted to the per-instance memory measure; the star
  argument survives as `TreeDiks.trees_stop_all_trees_lower` (every tree, not the row).
* **Rows 17, 19, 20, 22 STATED ONLY.**  Precise blocker: no polylogarithmic-memory uniform
  tree exploration with return exists in the library.  Row 19 needs Diks's `EXPLORE`
  (recursive protocols `E_k`, iterative heavy-child descent, parent recovery by
  re-exploration with the `ν` stack, `M_{k+1} = M_k + O(k + log n)`); rows 17, 20 and the
  upper half of 22 need Ambühl et al.'s periodicity algorithm.  Either must be written as one
  register program with a call/return simulation proof against the fair asynchronous engine
  and a register bound; an estimate is several thousand lines.  The rest of the pipeline
  (`stF`-style activation map, `conf_reaches`, `RegBoundedOn` by an invariant, the Solves
  wrapper) is in `TreeDiksStack` and can be reused.

Targeted builds: `LEAN_NUM_THREADS=1 lake build MobilityMatters.Survey.Exploration.TreeDiksStack`
(exit 0) and `LEAN_NUM_THREADS=1 lake build MobilityMatters.Survey.Exploration.TreeDiks` (exit 0).
`#print axioms` of every new row theorem and solver: `propext`, `Classical.choice`, `Quot.sound`.

## Coverage-horizon memory — 6 November 2026 (fix queue item 7)

The register and finite-control measurements for perpetual exploration now include
rounds only through the first node-coverage round. `memoryHorizon` includes that
round; if coverage never occurs it includes every round. Stopping and returning
exploration retain whole-execution measurement, and so does every other family
(treasure hunt included: the user's decision covers perpetual exploration only;
an earlier draft also cut treasure hunt at coverage, removed the same day,
`coverageMemory` is `exploration ∧ perpetual`). The `usedRegs` and `usedMemory`
definitions use the same horizon.
The old whole-run statement in “Register obstruction” above is historical;
`RegisterBound.used_reg_code_bounded` now concerns the measured prefix.

The full library builds after rebinding the affected proofs, including the
star lower bound, whose counted departures are all before the first visit of
the corresponding leaf. No row is newly booked here. In particular, rows 1,
50 and 51 are now free of the specific whole-execution register obstruction to
increasing DFS, but remain unproved:
they still need the algorithm's operational and memory bounds, and rows 50–51
also need their source lower-bound argument and a suitable non-vacuity witness.

## Row 18 with the source's class — 10 November 2026 (fix queue)

**Generator** (`scripts/formalize.py`): the reviewed table `INSTANCE_CLASS` takes entries with a
predicate the generic model can state (`pred`); `instance_class` restricts the `Ω` statement of
such a row to its class (`_omega_on_class`: `NeedsOmega M μ f` becomes `NeedsOmegaT M μ f P`,
`NeedsOmegaTime M f` becomes `NeedsOmegaTimeT M f P`).  The one entry with a predicate is row 18,
`fun w => M.degree w ≤ 3`, checked against the survey's words "bounded-degree trees built from
paths" and against [Diks2004Tree] Theorem 3.2 (read in the PDF: "A robot which can explore with
stop any n-node tree of maximum degree 3 must have Ω(log log log n)-bit memory").  `M.degree` is
the instance's degree bound `D` (`Assemble/GraphAgents.lean`, `degree w := w.D`), so the class
is the trees of maximum degree at most 3.  No other exploration statement changed (the
regenerated `Claims.lean` differs from HEAD in this row and in rendezvous rows only).

**Statement** (before / after):

```lean
-- before
NeedsOmega M (fun alg w => M.bits alg w) (fun w => Nat.log2 (Nat.log2 (Nat.log2 (M.size w))))
-- after
NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (Nat.log2 (Nat.log2 (M.size w))))
  (fun w => M.degree w ≤ 3)
```

**Status**: row 18 **PROVED (WEAKENED: BOUNDED-DEGREE PRECONDITION MISSING) → STATED ONLY**.
`TreeDiks.lean`: the star proof is renamed `trees_stop_all_trees_lower` and states its own
proposition (every algorithm that explores with stop every admitted tree); the new
`trees_stop_degree_three_solver` is the non-vacuity witness of the row in its class.  Targeted
build `lake build MobilityMatters.Survey.Exploration.TreeDiks`: exit 0; full `lake build`: exit 0;
axiom audit: 43576 theorems, 0 non-standard axioms.  Report:
`proof/fix-queue-2026-11-10.md`.

### Read on the admitted instances (defect queue item 30) — 12 Nov 2026

The generator now emits these rows as `ClaimT` with the same four bounds (`scripts/formalize.py`, `CLAIM_ADMITTED_FAMILIES`): a `Claim` read its memory and time bounds, and any agent or colour bound that reads the instance, on **every** world of the model, the non-admitted ones included.  The proofs of the rows booked PROVED carry over unchanged by `Claim.claimT_of_admitted` (`Formalization/TeamFromInstance.lean`; on the admitted instances the team of the run is the algorithm's and the colours do not depend on the instance); no booking changed.  Rows: `obligation_Fraigniaud2005Automaton_perpetual_0`, `obligation_Reingold2008Undirected_known_n_0`, `obligation_Aleliunas1979Random_randomized_0`, `obligation_Fraigniaud2005Space_one_pebble_0`, `obligation_Disser2019Pebbles_pebbles_0`, `obligation_Diks2004Tree_trees_perpetual_0`, `obligation_optimal_memory_trees_perpetual`, `obligation_Ambuhl2011Tree_trees_stop_0`, `obligation_Diks2004Tree_trees_return_0`, `obligation_Ambuhl2011Tree_trees_return_1`, `obligation_Cohen2008Label_designer_labels_0`, `obligation_Cohen2008Label_designer_labels_1`, `obligation_optimal_memory_designer_labels`, `obligation_Ilcinkas2008Ports_designer_ports_0`, `obligation_Gasieniec2008Periodic_designer_ports_1`, `obligation_Czyzowicz2012Periodic_designer_ports_2`, `obligation_Kosowski2012Decomposition_designer_ports_3`, `obligation_optimal_memory_designer_ports_upper`, `obligation_optimal_time_designer_ports`, `obligation_Erlebach2021Temporal_temporal_offline_0`, `obligation_Sudo2026Tight_dynamic_labelled_0`.

### The old optimality and class shapes, read on the admitted instances (item 30, second batch) — 12 Nov 2026

The generator now emits `ThetaBound` as `ThetaBoundT`, `ThetaBoundTime` as `ThetaBoundTimeT` and `ClaimOn` as `ClaimTOn` (`scripts/formalize.py`, `OLD_SHAPES`): the claim is read on the admitted instances, and the lower half grows the bound itself, not the size of the instance (`NeedsOmega.toT`, `NeedsOmegaTime.toT` carry an old proof when the bound tends to infinity with the size).  No booking changed. `optimal_memory_perpetual` keeps PROVED with the stronger lower half `IncDFS.Lower.lb_perpetual_growth` (the bound `D · log₂ Δ` itself grows: the diameter of `CCC(2m)` is at least `2m`, `ccc_diam_ge`, by the number of set bits); `optimal_memory_trees_return` keeps PROVED (`NeedsOmega.toT`, the bound `log₂ n` grows with the size). Rows: `obligation_optimal_memory_perpetual`, `obligation_optimal_memory_pebbles`, `obligation_optimal_memory_trees_return`, `obligation_optimal_time_temporal_offline`.


## Variants with no model (12 Nov 2026, defect queue item 38)

Since 12 Nov 2026 the generator gives no model to a variant whose effective value of an axis is one the engine carries but never reads (`UNIMPLEMENTED_VALUES` in `scripts/generate_models.py`; assumption audit of 12 Nov 2026, item 11).  Every obligation of such a variant is stated only; the theorems that used its model were removed (a `True` placeholder or a congruence between models).  This table overrides the rows above.

| Obligation | Variant | Status |
|---|---|---|
| `obligation_Aleliunas1979Random_randomized_0` | `randomized` | NOT STATED (hub task 237, 22 Nov 2026: no model, no random source; `RESULT_NOT_STATED`). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `algorithm = randomized`: the graph-agent engine has no random source; a randomized algorithm would be read as a deterministic one. Before: STATED ONLY |
| `open_randomized_exploration_0` | `randomized` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `algorithm = randomized`: the graph-agent engine has no random source; a randomized algorithm would be read as a deterministic one. Before: VACUOUS |
| `obligation_Fraigniaud2005Space_one_pebble_0` | `one-pebble` | NOT STATED (hub task 236, 20 Nov 2026: no model, GA-no-pebble; `RESULT_NOT_STATED`; restated after planned hub task 396). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = one-pebble`: the graph-agent engine has no pebble: the view has no slot for a marker, so the agent could not mark a node. Before: STATED ONLY |
| `obligation_lb_Fraigniaud2006Reduced_one_pebble_0` | `one-pebble` | NOT STATED (hub task 236, 20 Nov 2026: no model, GA-no-pebble; `RESULT_NOT_STATED`; restated after planned hub task 396). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = one-pebble`: the graph-agent engine has no pebble: the view has no slot for a marker, so the agent could not mark a node. Before: STATED ONLY |
| `open_one_pebble_exploration_0` | `one-pebble` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = one-pebble`: the graph-agent engine has no pebble: the view has no slot for a marker, so the agent could not mark a node. Before: VACUOUS |
| `obligation_Disser2019Pebbles_pebbles_0` | `pebbles` | NOT STATED (hub task 236, 20 Nov 2026: no model, GA-no-pebble; `RESULT_NOT_STATED`; restated after planned hub task 396). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = pebbles`: the graph-agent engine has no pebbles: the view has no slot for a marker, so the agents could not mark nodes. Before: STATED ONLY |
| `obligation_lb_Disser2019Pebbles_pebbles_0` | `pebbles` | NOT STATED (hub task 236, 20 Nov 2026: no model, GA-no-pebble; the withdrawn row read bits where the source bounds pebbles; `RESULT_NOT_STATED`; restated after planned hub task 396). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = pebbles`: the graph-agent engine has no pebbles: the view has no slot for a marker, so the agents could not mark nodes. Before: STATED ONLY |
| `obligation_optimal_memory_pebbles` | `pebbles` | NOT STATED (hub task 236, 20 Nov 2026: no model, GA-no-pebble; the withdrawn row read bits where the source bounds pebbles; `RESULT_NOT_STATED`; restated after planned hub task 396). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = pebbles`: the graph-agent engine has no pebbles: the view has no slot for a marker, so the agents could not mark nodes. Before: STATED ONLY |
| `open_pebbles_exploration_0` | `pebbles` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = pebbles`: the graph-agent engine has no pebbles: the view has no slot for a marker, so the agents could not mark nodes. Before: VACUOUS |
| `obligation_Pattanayak2024Memoryless_memoryless_pebbles_0` | `memoryless-pebbles` | NOT STATED (hub task 235, 20 Nov 2026: no pebble, and the source does not state the row; `RESULT_NOT_STATED`). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = pebbles`: the graph-agent engine has no pebbles: the view has no slot for a marker, so the agents could not mark nodes. Before: STATED ONLY |
| `obligation_Cohen2008Label_designer_labels_0` | `designer-labels` | NOT STATED (hub task 232, 20 Nov 2026: no model, advice = labels unimplemented, `generate_models.py` l. 205-206; `RESULT_NOT_STATED`). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `advice = labels`: the graph-agent engine gives no advice: the designer's node labels would not be seen. Before: STATED ONLY |
| `obligation_Cohen2008Label_designer_labels_1` | `designer-labels` | NOT STATED (hub task 232, 20 Nov 2026: no model, advice = labels unimplemented, `generate_models.py` l. 205-206; `RESULT_NOT_STATED`). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `advice = labels`: the graph-agent engine gives no advice: the designer's node labels would not be seen. Before: STATED ONLY |
| `obligation_optimal_memory_designer_labels` | `designer-labels` | NOT STATED (hub task 232, 20 Nov 2026: no model, advice = labels unimplemented, `generate_models.py` l. 205-206; `RESULT_NOT_STATED`). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `advice = labels`: the graph-agent engine gives no advice: the designer's node labels would not be seen. Before: STATED ONLY |
| `obligation_Ilcinkas2008Ports_designer_ports_0` | `designer-ports` | PROVED (`DesignerPortsIlcinkas.obligation_Ilcinkas2008Ports_designer_ports_0_proved`) — hub task 137, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `advice = ports`: the graph-agent engine gives no advice: the designer's port labelling would be an arbitrary one. Before: STATED ONLY |
| `obligation_Gasieniec2008Periodic_designer_ports_1` | `designer-ports` | PROVED (`DesignerPortsPeriod.obligation_Gasieniec2008Periodic_designer_ports_1`) — hub task 6381, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine `Assemble/GraphAgents/DesignerPorts.lean`, hub task 124; bound; the time is the period); proof submitted 23 Dec 2026 (hub task 6381: `DesignerPortsPeriod.obligation_Gasieniec2008Periodic_designer_ports_1`, MobilityMatters/Survey/Exploration/Rows/DesignerPortsPeriod.lean; independent automated review ok; coordinator acceptance pending) |
| `obligation_Czyzowicz2012Periodic_designer_ports_2` | `designer-ports` | PROVED (`DesignerPortsPeriod.obligation_Czyzowicz2012Periodic_designer_ports_2`) — hub task 6381, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine `Assemble/GraphAgents/DesignerPorts.lean`, hub task 124; bound; the time is the period); proof submitted 23 Dec 2026 (hub task 6381: `DesignerPortsPeriod.obligation_Czyzowicz2012Periodic_designer_ports_2`, MobilityMatters/Survey/Exploration/Rows/DesignerPortsPeriod.lean; independent automated review ok; coordinator acceptance pending) |
| `obligation_Kosowski2012Decomposition_designer_ports_3` | `designer-ports` | PROVED (`DesignerPortsOblivious.obligation_Kosowski2012Decomposition_designer_ports_3`) — hub task 7363, accepted 27 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine `Assemble/GraphAgents/DesignerPorts.lean`, hub task 124; bound; the time is the period); proof submitted 27 Dec 2026 (hub task 7363: `DesignerPortsOblivious.obligation_Kosowski2012Decomposition_designer_ports_3`, MobilityMatters/Survey/Exploration/Rows/DesignerPortsOblivious.lean; independent automated review ok; coordinator acceptance pending) |
| `obligation_lb_Czyzowicz2012Periodic_designer_ports_0` | `designer-ports` | PROVED (`DesignerPortsLower.obligation_lb_Czyzowicz2012Periodic_designer_ports_0_proved`) — hub task 124, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `advice = ports`: the graph-agent engine gives no advice: the designer's port labelling would be an arbitrary one. Before: STATED ONLY |
| `obligation_optimal_memory_designer_ports_upper` | `designer-ports` | PROVED (`DesignerPortsPeriod.obligation_optimal_memory_designer_ports_upper`) — hub task 6381, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine `Assemble/GraphAgents/DesignerPorts.lean`, hub task 124; bound; the time is the period); proof submitted 23 Dec 2026 (hub task 6381: `DesignerPortsPeriod.obligation_optimal_memory_designer_ports_upper`, MobilityMatters/Survey/Exploration/Rows/DesignerPortsPeriod.lean; independent automated review ok; coordinator acceptance pending) |
| `obligation_optimal_time_designer_ports` | `designer-ports` | PROVED (`DesignerPortsTime.obligation_optimal_time_designer_ports_proved`) — hub task 6380, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine `Assemble/GraphAgents/DesignerPorts.lean`, hub task 124; bound; the time is the period) |
| `open_designer_ports_exploration_0` | `designer-ports` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `advice = ports`: the graph-agent engine gives no advice: the designer's port labelling would be an arbitrary one. Before: VACUOUS |
| `open_designer_ports_exploration_1` | `designer-ports` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `advice = ports`: the graph-agent engine gives no advice: the designer's port labelling would be an arbitrary one. Before: VACUOUS |
| `obligation_Fraigniaud2004Digraphs_directed_pebble_0` | `directed-pebble` | NOT STATED (hub task 233, 20 Nov 2026: no model, no pebble, `generate_models.py` l. 201-202, and GA-bidirected; `RESULT_NOT_STATED`). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = one-pebble`: the graph-agent engine has no pebble: the view has no slot for a marker, so the agent could not mark a node. Before: STATED ONLY |
| `open_directed_pebble_exploration_0` | `directed-pebble` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = one-pebble`: the graph-agent engine has no pebble: the view has no slot for a marker, so the agent could not mark a node. Before: VACUOUS |
| `open_directed_pebble_exploration_1` | `directed-pebble` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = one-pebble`: the graph-agent engine has no pebble: the view has no slot for a marker, so the agent could not mark a node. Before: VACUOUS |
| `obligation_Bender2002Pebble_directed_pebble_known_n_0` | `directed-pebble-known-n` | NOT STATED (hub task 234, 20 Nov 2026: no model, GA-no-pebble and GA-bidirected, self-loop padding outside SimpleGraph; the withdrawn row was a placeholder with every bound finite; `RESULT_NOT_STATED`; restated after planned hub tasks 393/396). Before: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = one-pebble`: the graph-agent engine has no pebble: the view has no slot for a marker, so the agent could not mark a node. Before: STATED ONLY |
| `open_directed_pebble_known_n_exploration_0` | `directed-pebble-known-n` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `markers = one-pebble`: the graph-agent engine has no pebble: the view has no slot for a marker, so the agent could not mark a node. Before: VACUOUS |
| `obligation_Erlebach2021Temporal_temporal_offline_0` | `temporal-offline` | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `knowledge = map`: the graph-agent engine gives the agent no map (the value would be read as `none`). Before: STATED ONLY |
| `obligation_Kammer2026Weisfeiler_temporal_offline_1` | `temporal-offline` | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `knowledge = map`: the graph-agent engine gives the agent no map (the value would be read as `none`). Before: STATED ONLY |
| `obligation_Lahtin2026Exploration_temporal_offline_2` | `temporal-offline` | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `knowledge = map`: the graph-agent engine gives the agent no map (the value would be read as `none`). Before: STATED ONLY |
| `obligation_Adamson2026Exploration_temporal_offline_3` | `temporal-offline` | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `knowledge = map`: the graph-agent engine gives the agent no map (the value would be read as `none`). Before: STATED ONLY |
| `obligation_lb_Erlebach2021Temporal_temporal_offline_0` | `temporal-offline` | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `knowledge = map`: the graph-agent engine gives the agent no map (the value would be read as `none`). Before: STATED ONLY |
| `obligation_lb_Carnevale2026Hiding_temporal_offline_1` | `temporal-offline` | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `knowledge = map`: the graph-agent engine gives the agent no map (the value would be read as `none`). Before: STATED ONLY |
| `obligation_optimal_time_temporal_offline` | `temporal-offline` | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `knowledge = map`: the graph-agent engine gives the agent no map (the value would be read as `none`). Before: STATED ONLY |
| `open_temporal_offline_exploration_0` | `temporal-offline` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `knowledge = map`: the graph-agent engine gives the agent no map (the value would be read as `none`). Before: VACUOUS |
| `open_temporal_offline_exploration_1` | `temporal-offline` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `knowledge = map`: the graph-agent engine gives the agent no map (the value would be read as `none`). Before: VACUOUS |
| `open_temporal_offline_exploration_2` | `temporal-offline` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: STATED ONLY — 12 Nov 2026: the variant has no model (defect queue item 38): `knowledge = map`: the graph-agent engine gives the agent no map (the value would be read as `none`). Before: VACUOUS |


## Live survey regeneration — 14 November 2026 (hub task 27)

Pinned problem record copied byte for byte from the live survey. Variant assumptions
and problem axes did not change; no model regeneration was needed. No existing Lean
statement changed and no declaration was removed. Source documentation changed as
listed below. No theorem was proved, and earlier model limitations still apply.

Reproduce this variant only:
`python3 scripts/formalize.py --family exploration --variant temporal-offline`.

| obligation | statement | status | reason |
|---|---|---|---|
| `obligation_Bastide2025Improved_temporal_offline_4` | `Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)` | NOT STATED (hub task 238, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; the variant has no model). Earlier: STATED ONLY — 2026-11-14 | New fifth result, Theorem 1.3; average temporal maximum degree and its time bound are unparsed; no faithful map/temporal model |

Added declaration: old absent; new signature
`def obligation_Bastide2025Improved_temporal_offline_4 (M : Model) (hassumptions : M.assumptions = assumptions_temporal_offline) : Prop :=`
with the body in the table. This is only uniform solvability, not the paper's
`O(n^(3/2) sqrt(average-temporal-maximum-degree log n))` bound.

Existing statements (old = new); only attached source documentation changed:

- `obligation_Adamson2026Exploration_temporal_offline_3`:
  `Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)`.
  Corrects the comparison with Bastide: the square root includes `log n`.
- `obligation_lb_Carnevale2026Hiding_temporal_offline_1`:
  `NeedsOmegaTime M (fun w => ((M.degree w * M.size w) * (1 + Nat.log2 ((M.size w / M.degree w)))))`.
  Source note identifies degree-three/path-snapshot prior work and Problem 5.1.
- `obligation_optimal_time_temporal_offline`:
  `ThetaBoundTimeT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2))) (fun w => (M.size w ^ 2))`.
  Source note adds the bounded-degree gap; worst-case quadratic statement unchanged.
- `open_temporal_offline_exploration_0` and `open_temporal_offline_exploration_1`:
  `True` in both versions. The prose now uses Bastide's square-root-log upper
  bound; these placeholders answer neither question. Both remain STATED ONLY
  under the no-model override above.

Library search found no proof reference to any of these five declarations outside
their generated definitions. There is no changed statement requiring a proof repair.
Second pass against Bastide2025Improved.pdf, Theorem 1.3, Corollaries 1.4/1.5 and
algorithmic-variants paragraph: always-connected graphs with n² snapshots, every
start node, and the average temporal maximum degree. The new abstract proposition
omits these quantitative semantics; this regeneration does not certify them.

## Audit #232 (20 Nov 2026)

Audit #232 (19 Nov 2026): designer-labels has no model (advice = labels unimplemented,
generate_models.py:205-206), so its two results and the memory optimality are NOT STATED (L1 matches
[Cohen2008Label] TALG Thm 2.1 in content; L2 needs a robot per Δ and must read Δ, not D);
designer-ports: all 8 records FAITHFUL ([Gasieniec2008Periodic] Thm 2 < 3.75n−2,
[Czyzowicz2012Periodic] Thm 15 3.5n−2, [Kosowski2012Decomposition] Thm 3 4n−2, lower bound 2n−2 on
trees); the every-start reading is checked for the right-hand rule and argued for
[Gasieniec2008Periodic]. Model notes: MODEL_NOTES of designer-ports (coordinator 2b of #232).

Audit #233 (20 Nov 2026): directed-labelled: the composed engine reads digraphs as bidirected (GA-bidirected: Core.lean:1020-1026, AgentsRound.lean:113-117), so the three results ([Deng1999Exploring] Thm 3, [Albers2000Exploring] Thm 4, [Fleischer2005Exploring] Thm 1) are NOT STATED; the lower bound, optimality and open rows FAITHFUL as unstated/text; MODEL_NOTES on `model_directed_labelled`. directed-pebble: no model (no pebble, generate_models.py:201-202), [Fraigniaud2004Digraphs] Thm 2 NOT STATED; Thm 1 lower bound, optimality and open rows FAITHFUL as unstated/text. Follow-up: directed exploration builder, planned hub task 393.

Audit #235 (20 Nov 2026): dynamic-ring: the composed model is a static ring (GA-static-dynamics; Compose.lean never reads `dynamics`), with no T and no δ, so the [Ilcinkas2018Ring] Thm 3 result is NOT STATED; lower bound (Thm 4) and optimality rows FAITHFUL as text, not stated; goal reading (`CoversBy`, Assemble/GraphAgents/Assumptions/Family/Exploration/Goal.lean l. 35-36) faithful. Follow-up: T-interval/δ-recurrence class on Assemble.DynamicRing, planned #394 (accepted 2 Dec 2026, b258bbd64; generator 2b 3 Dec 2026 routed `model_dynamic_ring` via `VARIANT_MODELS` to `Assemble.DynamicRingInterval.assemble` and restated Thm 3 and Thm 4 as `IlcinkasUpper ℕ` / `IlcinkasLower ℕ`, both STATED ONLY and not `_at_model` credit; `stubborn_explores` proves the T = 1 partial upper bound `(n + 2)·δ`). known-n: model faithful (bound-n = withBoundFixed, GA-known-n; memory is the declared state count, entry port uncounted, GA-boundn-bits); [Reingold2008Undirected] result STATED ONLY (UXS not formalised); [Disser2019Pebbles] Cor. 25 lower bound now STATED (row 52; ∀ ε > 0, not O((log n)^{1−ε}); the survey's ω reading is not stated), proof planned #395; open_known_n_exploration_0 stays PROVED (Survey/Exploration/Proofs.lean:310-312). memoryless-pebbles: no model (no pebble, generate_models.py l. 203-204) and [Pattanayak2024Memoryless] does not state the 2-pebble rows (Thms 3.1-3.2 p. 153), so the result is NOT STATED. Model notes: MODEL_NOTES of dynamic-ring and known-n (coordinator 2b of #235, updated by #394 2b). Survey-data corrections (DR-S, KN3, KN5, MP1-MP3, tight known-n memory) and the G-MP goal docstring are coordinator batches.

Audit #236 (20 Nov 2026): one-pebble, pebbles: no model (engine finding GA-no-pebble: no marker slot in the graph-agent view, no pebble-count measure). NOT STATED: one-pebble result [Fraigniaud2005Space] Thm 3 and lower [Fraigniaud2006Reduced] Cor 5; pebbles result [Disser2019Pebbles] Cor 9, lower Cor 25 and memory optimality (the withdrawn rows read bits where the source bounds pebbles). Open questions stay as text. Restatement after planned hub task 396 (undirected pebble slot). No MODEL_NOTES (no model). Goal docstring G1 and survey-data items S-a..S-d are coordinator batches.

Audit #234 (20 Nov 2026): directed-pebble-known-n: no model (GA-no-pebble, GA-bidirected); the [Bender2002Pebble] Thm 3.1 result NOT STATED; optimality memory/time unknown (no declaration); open 0 text only. dynamic-labelled: model KEPT with MODEL_NOTES DL-M1..M5 (static engine, GA-static-dynamics; KT0 view richer than v2; KT1 absent, GA-nbr-ids; trees admitted vs m ≥ n; one-agent axes inert). [Sudo2026Tight] results 0 (Thm 1, KT0) and 1 (Thm 2, KT1), lower bounds 0 (Thm 4) and 2 (Thm 5) NOT STATED; lower bound 1 (window, Thm 3) already not stated; optimality rows no declaration; opens 0-2 text only. Restated over the planned arbitrary-graph dynamic exploration builder (hub task 397).

## Audit against the sources — 22 Nov 2026 (hub task 238, `temporal-offline`)

Contract of 22 Nov 2026, approved by the coordinator the same day. This section supersedes the status cells of the `temporal-offline` rows in the earlier sections.

* The variant has **no model**: it records `knowledge = map`, which the graph-agent engine does not implement (`Survey/Exploration/Models.lean`; defect item 38), the engine is static (engine finding GA-static-dynamics), and the source algorithm is a centralised offline walk over a known snapshot schedule ([Erlebach2021Temporal] p. 2). All 5 results, both lower bounds and the time optimality are **NOT STATED** (`RESULT_NOT_STATED` of `scripts/formalize.py`); the eight declarations were withdrawn from `Formalization/Claims/Exploration/TemporalOffline.lean`.
* The survey texts are faithful to the sources: [Erlebach2021Temporal] p. 2, Lemma 3.1 p. 9, Thm 4.7 p. 20 (cycles, `2n − 2`); the abstracts of [Kammer2026Weisfeiler], [Lahtin2026Exploration] and [Bastide2025Improved]; [Carnevale2026Hiding] Thm 1.1 p. 2. Read by the coordinator in the PDFs: Erlebach p. 2 and the cycle bound, Carnevale Thm 1.1; the other pages were read by the auditor only.
* The bound `O(n^{4/3} tw^{9/2} log^{5/2} n)` of [Adamson2026Exploration] is **NOT VERIFIED**: it was read from `pdftotext` output whose formula is garbled. The survey data was not changed.
* The withdrawn Carnevale row was wrong beyond the missing model: `M.degree w` is the instance's degree bound `D`, not the maximum degree of the underlying graph, and `NeedsOmegaTime` lets the prover choose `Δ`. A restatement must be per `Δ`.
* The three open questions stay text (`True` placeholders, not counted).
* Restatement waits for a standalone offline temporal-exploration model (not filed as a task yet).

## Audit against the sources — 22 Nov 2026 (hub task 237, `perpetual`, `randomized`, `stop`)

Contract of 22 Nov 2026, sent back once and redone the same day; approved by the coordinator. The first contract, and the coordinator's first ruling on it, called rows 50 and 51 unproved; both were wrong, the rows are proved since 11 Nov 2026. No status of a proved row changed.

* **`perpetual`, rows 1, 50, 51: PROVED, unchanged.** Source: [Fraigniaud2005Automaton], journal version (`papers/Fraigniaud2005Automaton.pdf`; Theorem 4 p. 10, Corollary 5 p. 11, Corollary 7, Theorem 8). The source's robot is a Moore automaton reading the entry port and the degree, on graphs with loops and multiple edges, and must traverse every edge; the model has simple graphs, a view with the reverse ports, and the goal of visiting every node. Row 1 is faithful and weaker: it reads the degree bound `D ≥ Δ` given to the program.
* **Row 50 is proved by another construction than the source's.** The trap of Theorem 4 (multiple edges, padding edges labelled arbitrarily, an unexplored edge) is not transferred. The proof uses the cube-connected cycles `CCC(2m)`: simple, `Δ = 3`, one view at every node, so a repeated (state, light) pair traps the agent on a larger `CCC` before it has visited every node.
* **Row 50 is weaker than Corollary 5 in the degree.** The source: "for any d ≥ 3 and any D, a robot requires Ω(D log d) memory bits to explore all graphs of maximum degree d and diameter D" (p. 4). The row has the worst-case shape `NeedsOmega`, and its witnesses all have `Δ = 3`, where `log₂ Δ = 1`: what is proved is `Ω(D)` bits on cubic graphs, with no dependence on `Δ`. The row is not restated. A lower bound for every `Δ ≥ 3` with one constant is proved separately, not as the row (hub task 707, accepted 22 Nov 2026, commit e6dd7040): `IncDFS/LowerDegree.lean`, `lb_perpetual_each_degree`: one constant `c = 6` such that for every `Δ ≥ 3`, every algorithm of `model_perpetual` solving every admitted instance, and every `N`, an admitted instance of degree `Δ` and diameter `D ≥ N` has `D · log₂ Δ ≤ 6 · bits + 6`. PROVED over the generated model, on lamplighter graphs `Z_{Δ-1} ≀ Z_q` (simple, `Δ`-regular, constant reverse-port map) in place of the source's trap multigraphs; memory counted until the first coverage, as in `Lower.lean`. Sanity facts of the model in the same file: `perpetual_some_solver`, `perpetual_not_every`. The generated row and its status are unchanged. Row 51 (`Θ(D log Δ)`) has the same limit: its lower half is `lb_perpetual_growth`, on the same cubic witnesses, so the proved tightness is in `D`, on cubic graphs.
* **`randomized`, row 7: NOT STATED** (`RESULT_NOT_STATED`): no model (no random source), and the claim shape cannot state an expected time or a success probability. [Aleliunas1979Random] Theorem 4 (p. 219) bounds the expected cover time of a random walk; the Monte Carlo agent of the survey's note is derived from it by Markov's inequality, not stated in the source. The open question stays text.
* **`stop`, rows 2-5: PROVED, unchanged, faithful.** One proposition (no algorithm solves every instance it is admitted on), proved by the source's argument on oriented cycles ([Dieudonne2012Tokens] p. 468).
* Sanity facts: `stop` from library theorems (`stop_nonvacuous`, `cycleAlgorithm_solves_stop_instance`, `no_solver`); `perpetual`: `IncDFS.dfs_solves`, and a scratch check that the idle algorithm fails on some `CCC` (`ownscratch/T237/Sanity.lean`, not in the library).
* Survey-data notes for the coordinator's batch: the two open questions are the survey's own; the Aleliunas note should say "derived from Theorem 4"; the time-optimality note of `stop` describes the variant with a token.

## Audit against the sources — 22 Nov 2026 (hub task 239: `trees-perpetual`, `trees-return`, `trees-stop`)

Sources read by the audit: [Diks2004Tree] (the SODA 2002 extended abstract; model and Prop 2.1, 2.2 p. 590, Thm 3.2 p. 593, Thm 4.1 p. 594, Thm 4.3 p. 596, Section 5 p. 597) and [Ambuhl2011Tree] (p. 17:2, 17:4, 17:5). Contract approved with conditions by the coordinator on 22 Nov 2026; the model notes are generated (`MODEL_NOTES` of `scripts/generate_models.py`).

* **The three models are KEPT.** No row statement changes; rows 14-22 stay PROVED, each by a theorem with the generated row as its statement.
* **Degree: NOT FAITHFUL (declared deviation, finding D-vs-Delta).** `M.degree w` is the adversary's degree bound `D ≥ Δ`, which the program receives; the rows of `trees-perpetual` read `D` where the source has the true maximum degree `Δ`. The upper row is weaker on instances with `D > Δ` (its proof gives `⌊log₂ Δ⌋ + 1` bits with the true `Δ`, `chooseNext_bits_le_maxDeg`).
* **Memory is counted per run, with the entry port (engine finding E6).** The source counts the robot's states. The Θ bounds hold in both accountings, but the lower-bound proofs do not transfer: the Lean lower bounds are one-run arguments (stars, paths, `DiksLower`).
* **Row 15 (perpetual lower bound)** is proved with `⌊log₂ D⌋`; the source has `⌈log Δ⌉` (p. 597), at most one bit more. The row is not restated (a `Nat.clog` row would un-prove it).
* **Row 21 (return lower bound)** states the bound on some admitted tree of every size; [Diks2004Tree] Thm 4.1 (p. 594) states it for every tree. The survey's precondition "every n-node tree" is NOT STATED: the source's pigeonhole runs across start nodes, which the per-run measure does not allow. "Knows the tree up to its start node" holds for paths only (`TreeDiks.path_bits_ge`).
* **Open row of `trees-stop`:** `OPEN_STATED` on the trees of maximum degree at most 3 (the class of row 18), as: some algorithm, admitted on such trees with arbitrarily large `log₂ n`, explores all of them with stop using `bits = o(log n)`. Over all trees the question is false in the model (the stars). Typechecked in scratch by the audit (`ownscratch/lane2/T239Open.lean`); not a counted row.
* Sanity facts: some algorithm solves (`trees_perpetual_upper_nonvacuous`, `TreeDiks.trees_return_solver`, `trees_stop_solver`, library); the idle algorithm fails on an admitted instance (scratch check, `ownscratch/lane2/T239Sanity.lean`, not in the library).
* Docstrings corrected with the audit: `Variants/Exploration/TreesReturn.lean` (`counter_bits` proves only `Nat.clog 2 N ≤ N`; the structure does not state that the tree is connected and acyclic) and `TreeDiks.trees_stop_all_trees_lower` (row 18 is PROVED in `DiksLower.lean`, not STATED ONLY).

## Pattanayak2026Rendezvous audit (hub task 2493, 8 Dec 2026)

| Variant | Row | Source and reading | Status |
|---|---|---|---|
| `known-n` | `obligation_Pattanayak2026Rendezvous_known_n_1` | Remark 5.5 (p. 23). With entry ports and a known upper bound `N`, the agent visits all nodes and stops in `O(N^4 log N)` rounds. The model reads `N` as `M.size w`. Memory is unconstrained. | PROVED (`Part2.obligation_Pattanayak2026Rendezvous_known_n_1`) — exact bound statement; caveat: nonexplicit word, unbounded memory — hub task 6147, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY |
| `known-n` | `obligation_lb_Pattanayak2026Rendezvous_known_n_1` | Corollary 3.6 (p. 14). For `n ≥ 7`, even with known `n` and entry ports, the hard instances require `Ω(n^4)` traversals and hence rounds. The bound is stated with `NeedsOmegaTime`. | PROVED (`Part2.obligation_lb_Pattanayak2026Rendezvous_known_n_1`) — exact bound statement; caveat: four-sheet witness; the constant n^4/64 and edge traversals not stated — hub task 6147, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY |
| `known-n` | `open_known_n_exploration_1` | Section 7, problem 6 (p. 34). An explicit deterministic exploration procedure of length `Õ(n^4)`. | TEXT ONLY (`True` placeholder) |
