# Black hole search: the obligations of the family

**Status:** the *goal* of the family is formalised, once, in
`MobilityMatters/Survey/BlackHoleSearch/Goal.lean` (`Goal`, `Locates`,
`AllSurvivorsKnow`, `KnowsForever`, `LocatesAndHalt`, and the measures `TeamSize`,
`MoveCost`, `SearchTime`, `Lost`); the 46 obligations of the ten original variants are
listed below, and the 15 records of the four variants the survey added on 2 Nov 2026 in the
section *The survey's version of 2 Nov 2026*.
34 of the 46 are **stated** as propositions in `MobilityMatters/Formalization/Claims.lean`
(over the generic model interface of `Formalization/Framework.lean`); the other 12 could
not even be stated, because the model has no quantity for their bound, or because the
survey records the measure as a gap, as unknown, or as a formula.

**The models of the ten variants exist**
(`MobilityMatters/Survey/BlackHoleSearch/Models.lean`, `model_<variant>` and
`model_<variant>_assumptions`), and the obligations are worked on in
`MobilityMatters/Survey/BlackHoleSearch/Proofs.lean`.  **Sixteen obligations are discharged** (fourteen of them over the generated models since 4 Nov 2026),
all in a model built on the **papers' own model** (`Papers/BlackHoleModel.lean`, with the
paper files `Papers/Dobrev2006Searching.lean` and `Papers/Dobrev2007Ring.lean`), and not in
the generated models, for the reasons of the section *Why not through the generated model*.

## The status words

| word | meaning |
|---|---|
| `PROVED (PAPER MODEL)` | the obligation of `Claims.lean` is proved, as stated, for a `Model` built on the papers' model (`paperGraphModel`) with the assumptions of the variant; the model is shown not to be degenerate: an algorithm with fewer agents than the bound exists in it, and an algorithm meets the goal on one of its instances (`paperGraphModel_nonvacuous`: two agents solve the triangle, `BlackHoleModel.triangle_solves`) |
| `PROVED (VACUOUS)` | the obligation is proved in a model in which no algorithm is *shown* to meet the goal (the rule of `OPENCODE.md` §2); the theorem is named `_vacuous`.  This does not say that the model is degenerate: for Theorem 3.4 the paper's own upper bound (Theorem 3.7, `Δ + 1` agents suffice) is simply not formalised |
| `STATED ONLY` | the obligation is stated in `Claims.lean` and not discharged |
| not stated | the survey's record cannot be stated as a proposition (no row in `Claims.lean`) |

## S12: the destructive semantics of the black hole (historical: the graph-agents model, replaced on 4 Nov 2026)

Before S12 the generated model read the timing on the raw schedule -- FSYNC activates every
agent in every round, the fair adversary every agent infinitely often -- while `ExecOk` said
that an agent on the black hole is never activated again, so **every run that reaches the
black hole was excluded**.  The two theorems that said so (`fsync_read_impossible`,
`async_read_impossible`) rested on the flaw and are **withdrawn**.  Since S12
(`Assemble/GraphAgents.lean`):

* an agent on the black hole is **destroyed**: from then on it is never activated and does
  not change (`ExecOk`, last clause); it leaves no trace (the view shows only the agents at
  the agent's own node, a destroyed agent never writes on a whiteboard, and every agent that
  could see it is on the black hole and destroyed too);
* the timing of the family is read on the **live schedule** (`bhSchedule`: the activated
  agents and the destroyed ones), in the task (`bhTask`) and in the time (`bhInstanceTime`);
  the other families keep `graphTask` and `instanceTime` unchanged;
* sanity: the destructive synchronous run (`bhRun`) is admitted by every fault-free variant
  (`bhRun_admitted`), and on the two-node path with the black hole on node `1` the agent of
  the leave program reaches the black hole, is never activated again and never changes, and
  the goal of the model holds (`bhLeave_reaches_and_is_destroyed`; read in the model of
  `async-whiteboards` as `Proofs.reach_admitted`).

## The generated models (4 Nov 2026): `Assemble/BlackHole.lean`

The family was assembled by the graph-agents engine, which cannot host it: its whiteboards
are read-only (the adversary's environment), co-located agents act at once (no mutual
exclusion), it has no home base and no output channel, and its goal was "an agent stands on
the black hole", which one agent meets by walking in.  Since 4 Nov 2026 the generator
assembles the family with its **own assembler**, `Assemble/BlackHole.lean`, built on the
papers' asynchronous whiteboard model (`Papers/BlackHoleModel.lean`): writable whiteboards in
mutual exclusion, a safe home base, transit on the links, the destructive black hole, and the
goal *some agent survives and every survivor terminates reporting a path to the black hole*,
in every fair execution, wherever the black hole is.

Its axis types hold only what the semantics implements: `appearance = initial`,
`direction = undirected`, `dynamics = static`, `faults = none`, `knowledge ∈ {none, map}`
(`none`: the agents know `n`, the survey's level 0; `map`: they know the graph and the home
base), `marking = whiteboards`, `timing = async`, `topology ∈ {arbitrary, ring}`
(`arbitrary`: simple 2-connected graphs; `ring`: the `n`-cycle with every port labelling).
The time measure is the **cost** (moves), as the least uniform bound (`0` without one, the
library's convention); memory and colours are not measured.

**The goal since 10 Nov 2026** (`proof/bhs-goal-repair.md`; the audit
`proof/bhs-goal-repair-audit.md`, repair (c1)): the goal above (a reported port path to the
black hole, `BlackHoleModel.Solved`) stays for every variant **except** the two in which the
agents are asynchronous, know only `n`, and the graph is arbitrary, `async-whiteboards` and
`tokens` (`Assemble.BlackHole.coverGoal`).  There every survivor must terminate with a
**covering walk**: a walk from its node that never enters the black hole and passes through
every other node (`BlackHoleModel.CoversSafe`, `SolvedCover`, `SolvesCover`; the cost
`CostBound` reads the same goal).  The reason: with that knowledge no protocol can certify a
link of the black hole (`Papers/BlackHoleNoLinkCertificate.lean`,
`no_protocol_knows_a_link`: no protocol, with any team, reports a port path to the black hole
on all three of the 5-node wheel and its two chord variants; [Dobrev2013Tokens] §1.1 and §2,
[Balamohan2016Tokens] Lemma 2(3) say the same in words), so the row
`Dobrev2006Searching_async_whiteboards_0` was false in the model for every degree class
`d ≥ 4`.  The covering walk names the black hole (it is the one node the walk misses:
`coversSafe_decodes`), so every lower bound, which reads the output only through unique
decoding, carries over (`lemma2_1_by`, `theorem3_4_by`).  The only proved row that read the old
goal of these two variants, `lb_Dobrev2006Searching_async_whiteboards_0`, is re-proved over
the new goal, with its non-vacuity witness; the other settled rows are definitionally
unchanged (`coverGoal` is `false` for their variants).

So **nine variants have a model**: `async-whiteboards`, `async-ring`, `async-map`,
`sync-map`, `tokens`, `tokens-map`, `async-sod`, `emerging-ring-sync` and `emerging-sync`.  The
other five get none, and `Models.lean` says why: dynamic graphs (`dynamic-ring`,
`dynamic-whiteboards`), Byzantine faults (`byzantine`, `byzantine-whiteboards`), and an
asynchronous emerging black hole (`emerging-ring-async`).  **Emerging black hole** (since
4 Nov 2026, synchronous agents): the adversary picks the node and the time of the appearance
(the home base only from time `1`), an agent at that node from then on is destroyed, and the
goal is that some agent survives and every survivor terminates reporting a path to it
(`Papers/BlackHoleEmerging.lean`, [Bonnet2026Searching]); the cost counts the rounds after the
appearance.  A ring with a sense of direction is admitted when it is **consistently oriented**
(every port `0` clockwise, `OrientedOf`; [Bonnet2026Searching] §2), which every consistently
oriented ring is up to the names of its anonymous nodes.  **Sense of direction** (since 4 Nov 2026): an instance carries a
coding of the port sequences, admitted when it is a weak sense of direction (`WeakSoD`: from
any node, two walks get the same code exactly when they end at the same node); the agents
know `n` and the coding.  **Tokens** (since
4 Nov 2026): a node's whiteboard is its number of tokens; an agent starts with the
algorithm's number of tokens and changes a count only by dropping tokens it carries or
picking up tokens there (`tokenize`), so tokens are conserved.

Since 4 Nov 2026 the assembler also has **synchronous timing**
(`Papers/BlackHoleSyncModel.lean`, [Czyzowicz2006Complexity]: in a round every agent acts, a
move takes one round, co-located agents see each other's states; the cost is the number of
rounds) and **no marking** (every write is discarded).  Their rows stay
STATED ONLY (or keep their papers'-model status); the graph-agents models they had were not
faithful (wrong goal, empty whiteboards).

Proved over the generated models (`Survey/BlackHoleSearch/Generated.lean`,
`GeneratedWhiteboards.lean`): the two-agent lower bounds and the agent optimality of
`async-ring` and `async-map`, and the `Δ + 1` lower bound of `async-whiteboards` (Theorem 3.4,
not vacuous: two agents solve the triangle there).

## The papers' model, read for the variants (`Proofs.lean`, section `PaperModel`)

* `paperGraphModel asm Cls`: an instance is a port-labelled graph on `Fin n` with a home
  base, in the class `Cls` (`SimpleTwoConnected`, or `RingClass`: simple, 2-connected, two
  ports everywhere, every port labelling); an algorithm is a protocol of `BlackHoleModel`
  for every bound on the degrees (states and whiteboard contents coded by natural numbers:
  `encProtocol`, `run_encode`, `solves_encode`) with a team of `k` agents; it solves an
  instance when it locates the black hole wherever it is (`b ≠ h`), against every fair
  schedule.  One algorithm serves every instance, so the algorithm does not know `n`.
* `paperClassModel asm`: an instance is the class of simple 2-connected graphs of `n` nodes
  and maximum degree at most `Δ`, `3 ≤ Δ ≤ n - 4`; the algorithm solves it when it solves
  every graph of the class (Theorem 3.4: "even if `Δ` and `n` are known").
* `paperKnownRingModel asm` (3 Nov 2026): an instance is the ring of `n ≥ 3` nodes with any
  port labelling (`ringL n hn lab`) and a home base; an algorithm is a protocol for every size `n` (the agents know `n`) with
  a team of `k` agents; it solves an instance when it locates the black hole wherever it is
  (`b ≠ h`), against every fair schedule.
* `paperMapModel asm Cls` (3 Nov 2026): as `paperGraphModel`, but an algorithm is a protocol
  for every instance (the map: the agents know the graph and the home base, not the black
  hole).
* Memory, colours and time are not measured in these models (the papers' cost bounds are
  not formalised), so no `time` obligation is discharged.

| variant | the obligation of the survey | the Lean name | status |
| --- | --- | --- | --- |
| `async-whiteboards` | result [Dobrev2006Searching]: `Δ+1` agents, `O(n²)` moves | `Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0` | PROVED — 10 Nov 2026 (`GeneratedIgnoranceR.result_async_whiteboards`, `Survey/BlackHoleSearch/GeneratedIgnoranceR.lean`): the repaired protocol Ignorance-R (`Papers/IgnoranceR*.lean`; requests kept per node at the home base; `proof/bhs-ignorance-repair.md`), team exactly `d + 1`, at most `8n² + 8` moves with the one constant 8 for every degree class, every fair schedule, every simple 2-connected graph of the class; goal: every survivor stops with a covering walk. The printed protocol of the source has two defects (completion rule, termination rule) and its goal is impossible (Theorem U). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: STATED ONLY — **10 Nov 2026, goal repaired:** with the old goal (a port path to the black hole) the row was false in the model for `d ≥ 4` (Theorem U, `BlackHoleNoLinkCertificate.no_protocol_knows_a_link`, `proof/bhs-ignorance-repair.md` §1.4); the model's goal is now the covering walk (`coverGoal`), and the row is no longer refuted.  It needs the repaired protocol Ignorance-R (`proof/bhs-ignorance-repair.md` §3–§4: at most `8n²` moves, every team size) through `GeneratedIgnorance.result_of_degree_class_cost` (`k = d + 1`, `CostBound … (C n² + C)`, now reading `SolvedCover`); not ported yet.  **6 Nov 2026, Ignorance port blocked:** `BlackHoleIgnoranceRun.PrintedTrace` proves a guarded, trace-specific six-node-ring execution in the asynchronous engine, with a fair schedule, in which the interpreted completion step clears an unfilled request without adjusting the home counter and a searcher reaches a state with no requests while a safe transit is delayed; for every number of search cycles, a fair extension repeats that cycle before delivering the delayed agent. The paper places the clear after return to home despite the counter being remote; the trace clears it locally before return, with no intervening action by another agent. This is not a refutation of Theorem 3.7 or a full semantics of the printed algorithm. Retaining requests has an executable local search/claim fragment and conditional bookkeeping and survival lemmas, but no complete repaired protocol, engine safety/progress proof, or uniform-cost certificate yet. An additional, unformalised example with a safe chord suggests `ce = n − 1` alone does not imply every dangerous port leads to the black hole; the output rule must account for delayed safe traversals. **restated 5 Nov 2026 by the generator** (`degree_class` of `scripts/formalize.py`): the claim is now per degree class, `∃ C, ∀ d, ∃ alg, agents alg ≤ d + 1 ∧ ∀ w, admits alg w → degree w ≤ d → Solves alg w ∧ timeBounded alg w ∧ time alg w ≤ C·n² + C` (one constant for every class); consistent with the proved agent lower bound `lb_..._0` (`QuestionOn (degree ≤ d) (agents ≤ d)`).  The earlier shape refutation (`GeneratedShape.not_claim_async_whiteboards_shape`) is now about the legacy statement (`GeneratedShape.legacy_async_whiteboards_0`), not this obligation.  Open: needs Algorithm *Ignorance* ([Dobrev2006Searching] Theorem 3.7), not formalised |
| `async-whiteboards` | lower bound [Dobrev2006Searching] on `agents`: at least `Δ+1` | `Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_whiteboards_0` | PROVED — **re-proved 10 Nov 2026 over the covering goal** (the model's goal since that date, `coverGoal`): `GeneratedWhiteboards.lb_async_whiteboards` now reads `Dobrev2006Searching.theorem3_4_cover` (Theorem 3.4 for any uniquely decoding goal, `theorem3_4_by`) moved to `Fin (d + 4)` by `solvesCover_relabel_iff`; not vacuous: two agents solve the triangle for the covering goal in the same model (`async_whiteboards_nonvacuous`, witness `triangleCoverKnownAlgo`: the survivor reports the walk back to the home base, `BlackHoleModel.triangleCover_solves`).  Before: `GeneratedWhiteboards.lb_async_whiteboards`, over the generated `model_async_whiteboards` (4 Nov 2026): for every `d ≥ 3`, an algorithm with at most `d` agents fails on some simple 2-connected graph of `d + 4` nodes and maximum degree `d` (`Dobrev2006Searching.theorem3_4`, moved to `Fin (d + 4)` by `solves_relabel_iff`); not vacuous: two agents solve the triangle in the same model (`async_whiteboards_nonvacuous`).  Earlier: PROVED (VACUOUS) in `paperClassModel` (`Proofs.lb_agents_async_whiteboards_theorem3_4_vacuous`) |
| `async-whiteboards` | lower bound [Dobrev2006Searching] on `time`: at least `Ω(n²)` | `Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_whiteboards_1` | PROVED — 11 Nov 2026: the generator states the row **per degree class** (fix of 11 Nov 2026, `PROGRAM_CLASS.per_degree` of `scripts/formalize.py`): `∃ d₀, ∀ d ≥ d₀, NeedsOmegaTimeT (M.onPrograms (fun alg => M.agents alg ≤ d + 1)) (fun w => M.size w ^ 2) (fun w => M.degree w ≤ d)`, which is `FaithfulLbTime` verbatim; `GeneratedWhiteboardsTime.row_lb_time := faithful_lb_time` (`d₀ = 4`: the proof covers every class `d ≥ 4`, which the statement allows), not vacuous (`faithful_class_met`: Ignorance-R with `d + 1` agents on every class). The old empty statement is kept as `GeneratedShape.legacy_lb_async_whiteboards_1` (`lb_async_whiteboards_time_vacuous`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Before: PROVED (FAITHFUL PER-CLASS STATEMENT; THE GENERATED STATEMENT IS EMPTY) — 10 Nov 2026: the generated statement `NeedsOmegaTime (M.onPrograms (TeamAtMostDegreeSucc M)) (n²)` quantifies over programs that solve **every** admitted instance, and in `model_async_whiteboards` there are none of any team (`GeneratedWhiteboardsTime.not_programsMet`; Ignorance-R is one program per degree class, so no solver can ever make it non-vacuous); it stays true for that empty reason only, not booked as a result.  The faithful statement, per degree class, `FaithfulLbTime M := ∃ d₀, ∀ d ≥ d₀, NeedsOmegaTimeT (M.onPrograms (agents ≤ d + 1)) (size²) (degree ≤ d)`, is PROVED with `d₀ = 4`, `c = 64 d²` (`GeneratedWhiteboardsTime.faithful_lb_time`), not vacuous: Ignorance-R with `d + 1` agents solves every instance of each class (`faithful_class_met`).  Proof: [Dobrev2006Searching] Theorem 3.6 adapted to the engine (`proof/bhs-time-lower-bound.md`; `Papers/Dobrev2006Time*.lean`, `Dobrev2006TimeLower.lower_bound`): an adaptive adversary on a ring of fan cells blocks the first departure of each node of the open cell and the closed boundary, flips when `d − 1` agents are blocked; a phase that never ends gives a witness ring (black hole moved to the closed boundary, blocked chords redirected) on which the protocol fails (`game_ends`); otherwise the goal is not met before the end (`not_solved_early`) and two consecutive flips share a blocked agent that crosses all explored cells (`count`): at least `(M − 2)(2M − 5)` moves on `2Md + 2` nodes.  The paper's proof needed repairs (free reveals, "stable configurations", the witness of Lemma 3.5, fairness of the blocking): §3 of the report.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  Generator fix needed: see *Generator fix for the per-degree-class time lower bounds* below.  Earlier: STATED ONLY — (10 Nov 2026: over the covering goal the shape is the same; `GeneratedShape.no_solver_async_whiteboards` now reads `exists_failing_cover`, and the vacuous proof below is unchanged and still not booked.)  **5 Nov 2026, model shape (not a result):** no algorithm of the generated model solves every admitted instance (`GeneratedShape.no_solver_async_whiteboards`: a team of `k` agents fails on the Theorem 3.4 graph of maximum degree `max k 3`), so `NeedsOmegaTime` holds vacuously (`GeneratedShape.lb_async_whiteboards_time_vacuous`), not booked. The team admission was rejected (`GeneratedShape`, last section); on 5 Nov 2026 the generator restated the `Δ`-indexed **claims** per degree class (`degree_class`), but this `NeedsOmegaTime` shape (over the algorithms that solve every admitted instance) is unchanged, so it is still vacuous here; a per-degree-class time lower bound is the remaining fix. **6 Nov 2026, program class** (`PROGRAM_CLASS` of `scripts/formalize.py`, `proof/generator-preconditions-2026-11-06.md`): the precondition "size-optimal generic solutions" is now in the statement, `NeedsOmegaTime (M.onPrograms (TeamAtMostDegreeSucc M)) (n²)` (the programs with at most `Δ + 1` agents on every admitted instance); the vacuous proof restricts (`NeedsOmegaTime.onPrograms`, `GeneratedShape.lb_async_whiteboards_time_vacuous`) and stays not booked; a result needs a solver in the class (`Model.ProgramsMet`) |
| `async-whiteboards` | lower bound [Dobrev2006Searching] on `agents`: impossible (if `n` is unknown, or the graph is not 2-connected) -- the preconditions restrict the claim to a sub-family | -- | not stated |
| `async-whiteboards` | optimality of `time`: `Θ(n²)` moves | `Claims.black_hole_search.obligation_optimal_time_async_whiteboards` | PROVED — 11 Nov 2026: generated since the fix of 11 Nov 2026 as the per-class upper half `∧` the per-class lower half (`FaithfulOptimalTime` verbatim); `GeneratedWhiteboardsTime.row_optimal_time := faithful_optimal_time` (upper half Ignorance-R, lower half `d ≥ 4`). The legacy shape diagnostic `GeneratedIgnorance.optimal_iff_upper_shape` now speaks of the legacy lower half. Before: PROVED (FAITHFUL PER-CLASS STATEMENT; THE GENERATED LOWER HALF IS EMPTY) — 10 Nov 2026: `GeneratedWhiteboardsTime.faithful_optimal_time : FaithfulOptimalTime model_async_whiteboards _` = the generated upper half (`GeneratedIgnoranceR.result_async_whiteboards`: `d + 1` agents, at most `8n² + 8` moves, one constant for every degree class) ∧ the faithful lower half (`faithful_lb_time`, the row above).  The generated proposition itself is equivalent to its upper half (`GeneratedIgnorance.optimal_iff_upper_shape`), its lower half being true only because its program class has no solver (`not_programsMet`); that equivalence is not booked as the result.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.  Earlier: STATED ONLY — (10 Nov 2026: the goal is the covering walk; the upper half is the row `Dobrev2006Searching_async_whiteboards_0`, no longer refuted, needing Ignorance-R; the lower half is still vacuous by the team shape.)  **restated 5 Nov 2026 by the generator** (`degree_class` of `scripts/formalize.py`): the claim is now per degree class, its upper half is the per-degree-class claim of `Dobrev2006Searching_async_whiteboards_0`; its lower half `NeedsOmegaTime M (n²)` is unchanged and still vacuous in this model (`GeneratedShape.lb_async_whiteboards_time_vacuous`, not booked).  The earlier shape refutation (`GeneratedShape.not_optimal_time_async_whiteboards_shape`) is now about the legacy statement (`GeneratedShape.legacy_optimal_time_async_whiteboards`), not this obligation.  Open: needs Theorem 3.7 for the upper half and a non-vacuous `Ω(n²)`, not formalised. **6 Nov 2026:** the lower half is stated over the size-optimal programs (`TeamAtMostDegreeSucc`, as the lower bound above, `PROGRAM_CLASS`); `GeneratedIgnorance.optimal_iff_upper_shape` still holds |
| `async-whiteboards` | optimality of `agents` (tight): `Δ+1` | `Claims.black_hole_search.obligation_optimal_agents_async_whiteboards` | PROVED (`RowsAsyncWhiteboards.obligation_optimal_agents_async_whiteboards`) — hub task 399, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'): `Survey/BlackHoleSearch/Rows/AsyncWhiteboards.lean` = ⟨upper (Ignorance-R, `d+1` agents, `8n²+8`, one `C` for all classes; D06 Thm 3.7), lower (`d₀ = 3`, hard instance of Thm 3.4 on `d+4` nodes)⟩ over `model_async_whiteboards`. Goal: covering walk (audit #170 W0, weaker than the §2.1 per-edge goal; in-range follow-up #344); knowledge `n`, `D`, `d` per class (E4); memory not measured (E2). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Earlier: STATED ONLY — 14 Nov 2026 (hub task 39: new definition, no proof asked): the conjunction of the result row and the agent lower-bound row of the variant, per degree class ([Dobrev2006Searching] Theorems 3.7 and 3.4). Both conjuncts are PROVED rows, so the row follows by `And.intro`; not booked until that theorem is written and audited. |
| `async-ring` | result [Dobrev2007Ring]: 2 agents, `2n log n + O(n)` moves | `Claims.black_hole_search.obligation_Dobrev2007Ring_async_ring_0` | PROVED — `GeneratedRingDivide.result_async_ring_divide` (5 Nov 2026), over the generated model: two agents running DIVIDE ([Dobrev2007Ring], Thm 2, symmetric version) need at most `2n⌊log₂ n⌋ + 5n + 5` moves against every fair schedule, on every port labelling of the ring (C = 5; `Papers/BlackHoleRingDivide.divide_coded_moves`). The O(n²) protocol's solving half stays as `GeneratedResults.result_async_ring`. |
| `async-ring` | lower bound [Dobrev2007Ring] on `agents`: at least 2 | `Claims.black_hole_search.obligation_lb_Dobrev2007Ring_async_ring_0` | PROVED — `Generated.lb_async_ring`, over the generated `model_async_ring` (4 Nov 2026); earlier also in the papers' model (`Proofs.lb_agents_async_ring`) |
| `async-ring` | lower bound [Dobrev2007Ring] on `time`: at least `Ω(n log n)` | `Claims.black_hole_search.obligation_lb_Dobrev2007Ring_async_ring_1` | PROVED — `GeneratedRingLower.lb_async_ring_time` (5 Nov 2026), over the generated model, for every algorithm (every team: the constant `c = 64` does not depend on it) that solves every instance: on the oriented ring of `n ≥ 64` nodes (home base `0`), some position of the black hole and some fair schedule force `⌊n/4⌋(⌊log₂⌊n/4⌋⌋ − 1)` moves before a solved configuration (`Papers/BlackHoleRingLower.lower_bound`, [Dobrev2007Ring] Thm 1 in its `Ω` form; constant `1/4` instead of the paper's `1`); an algorithm with no uniform cost bound counts as meeting the bound. Not vacuous: DIVIDE solves every instance with finite cost (`GeneratedRingLower.lb_nonvacuous`). The proof replaces the paper's combination of two one-sided virtual executions (whose sides are not independent) by freezing the taint of one side of a single two-sided execution |
| `async-ring` | lower bound [Dobrev2007Ring] on `agents`: impossible (if `n` is unknown) | -- | not stated (4 Nov 2026): the precondition is about what the agents know, and the variant's agents know `n` (the survey's level 0 of `knowledge`), so the unconditional statement the generator wrote was false of the variant (`PER_INSTANCE_UNIFORM` in `scripts/formalize.py`); the impossibility without `n` stays proved in the papers' model, `Proofs.lb_unknown_n_async_ring` |
| `async-ring` | optimality of `agents`: two | `Claims.black_hole_search.obligation_optimal_agents_async_ring` | PROVED — `Generated.optimal_agents_async_ring`, over the generated `model_async_ring`: two agents solve every ring of known size with every port labelling (`two_agents_solve_ringL_coded`), one agent solves none (4 Nov 2026) |
| `async-ring` | optimality of `time`: `Θ(n log n)` moves | `Claims.black_hole_search.obligation_optimal_time_async_ring` | PROVED — `GeneratedRingLower.optimal_time_async_ring` (5 Nov 2026), over the generated model: upper half DIVIDE, two agents, cost `≤ 2n⌊log₂ n⌋ + 5n + 5 ≤ 7·n log₂ n + 7` with a uniform bound on every instance (`GeneratedRingDivide.divideAlgo_cost_le`); lower half `lb_async_ring_time` |
| `async-sod` | result [Dobrev2006Searching]: 2 agents, `O(n²)` moves | `Claims.black_hole_search.obligation_Dobrev2006Searching_async_sod_0` | PROVED — `GeneratedSod.result_async_sod`, over the generated `model_async_sod` (4 Nov 2026): the claims protocol (two agents, `n` and the sense of direction known) solves every admitted instance after at most `16n² + 6` moves in every fair run (`BlackHoleSodTwoAgents.two_agents_solve_sod_moves`: every move raises a bounded potential), so the model's cost (moves) is `O(n²)` |
| `async-sod` | lower bound [Dobrev2006Searching] on `agents`: at least 2 | `Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_sod_0` | PROVED — `GeneratedSod.lb_async_sod`, over the generated `model_async_sod` (4 Nov 2026): an instance carries a coding, admitted when it is a weak sense of direction (`WeakSoD`), the agents know `n` and the coding; `one_agent_fails` holds for every protocol.  Not vacuous: the oriented triangle with the coding "net `+1` steps mod 3" has a weak sense of direction, and two agents solve it (`async_sod_nonvacuous`).  Earlier: PROVED (PAPER MODEL), `Proofs.lb_agents_async_sod` |
| `async-sod` | optimality of `agents`: two | `Claims.black_hole_search.obligation_optimal_agents_async_sod` | PROVED — `GeneratedSod.optimal_agents_async_sod`, over the generated `model_async_sod` (4 Nov 2026): agents that know `n` and a weak sense of direction, not the graph; two agents keep a shared partial map on the home base's whiteboard (nodes named by their codes) and claim a frontier node before entering it, so the other never enters it by any link (`Papers/BlackHoleSodTwoAgents.lean`, `two_agents_solve_sod_coded`); one agent solves none (`sod_needs_two`) |
| `async-sod` | optimality of `time`: `Θ(n²)` | `Claims.black_hole_search.obligation_optimal_time_async_sod_upper` | PROVED (GENERATOR STATES ONLY THE UPPER HALF) — `GeneratedSod.optimal_time_async_sod` (4 Nov 2026): the survey records no time lower bound for the variant, so the generated statement is the upper half (two agents, `O(n²)` moves), proved as `result_async_sod`; the `Ω(n²)` half is not stated **5 Nov 2026:** the lower half should stay unstated: the paper's `Ω(n²)` (Dobrev et al. 2006, Thm 4.2) is for two-agent algorithms under the *neighbouring* sense of direction with free labels; the generated model has port labels `0..deg−1`, under which that sense of direction does not exist on any admitted instance (`GeneratedSodLower.no_neighbouring`, `model_async_sod_no_lastLabel`), and the coding is given in advance; whether `Ω(n²)` holds in this model is open. |
| `async-map` | result [Dobrev2006Searching]: 2 agents, `Θ(n log n)` moves | `Claims.black_hole_search.obligation_Dobrev2006Searching_async_map_0` | PROVED — `GeneratedMapLogMoves.result_async_map`, over the generated `model_async_map` (6 Nov 2026): Algorithm 3 *CompleteKnowledge* with *PartitionC* (`Papers.BlackHoleMapLogMoves.logProtocolCoded`): balanced phases split the unexplored nodes by Lemma 5.2 (`ConnectedPartition.exists_partition`), each agent explores its part cautiously along a tour, the finisher follows the other's trail and writes the next phase there; every fair run is solved after at most `2 (log₂ n + 2)(16 n + 16)` moves (`two_agents_solve_log_moves`), so the cost is `O(n log n)` (constant 192).  Partitions and tours are chosen classically from the map (moves are charged, not local computation) |
| `async-map` | lower bound [Dobrev2006Searching] on `agents`: at least 2 | `Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_map_0` | PROVED — `Generated.lb_async_map`, over the generated `model_async_map` (4 Nov 2026); earlier also in the papers' model (`Proofs.lb_agents_async_map`) |
| `async-map` | optimality of `agents`: two | `Claims.black_hole_search.obligation_optimal_agents_async_map` | PROVED — `Generated.optimal_agents_async_map`, over the generated `model_async_map`: with a map two agents solve every simple 2-connected graph (`two_agents_solve_st_coded`, `stNumbering_exists`), one agent solves none (4 Nov 2026) |
| `async-map` | optimality of `time`: `Θ(n log n)` | `Claims.black_hole_search.obligation_optimal_time_async_map` | PROVED — `GeneratedMapLogMoves.optimal_time_async_map` = `GeneratedMapLower.optimal_time_async_map_theta` (hub task 339, accepted 20 Nov 2026, commit fee20b9c; user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'), over the generated model, now stated as `ThetaBoundTimeT` (hub task 169 M4, `formalize.py` `OPTIMALITY_THETA_FROM_SOURCE`, 20 Nov 2026): upper half two agents, [Dobrev2006Searching] Alg 3-4, ≤ 2(log₂ n+2)(16n+16) moves (`claim_log`, as `result_async_map`); lower half `lb_async_map_time` ([Dobrev2006Searching] Thm 5.3 p.25 → [Dobrev2007Ring] Thm 1 p.72, on the oriented rings as admitted instances, c = 64). Memory/whiteboards not measured (E2); the lower bound holds a fortiori for the paper's agents. Earlier: PROVED (GENERATOR STATES ONLY THE UPPER HALF), 6 Nov 2026 |
| `tokens-map` | result [Flocchini2012PingPong]: 2 agents, `Θ(n log n)` moves | `Claims.black_hole_search.obligation_Flocchini2012PingPong_tokens_map_0` | PROVED (`RowsTokensMap.obligation_Flocchini2012PingPong_tokens_map_0`) — hub task 401, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — the pebble budget is not stated (hub task 173, TM1): [Flocchini2012PingPong] uses one identical pebble per agent, at most one per node, presence only (p. 5); the model's tokens are counts, stackable, visible and unbudgeted (E10, `Assemble/BlackHole.lean:347-375`), so a proof here would not certify the one-pebble result. Restate with at most one token per agent once the token measure of hub task 87 exists. |
| `tokens-map` | lower bound [Dobrev2006Searching] on `agents`: at least 2 | `Claims.black_hole_search.obligation_lb_Dobrev2006Searching_tokens_map_0` | PROVED — `Generated.lb_tokens_map`, over the generated `model_tokens_map` (4 Nov 2026): a token protocol is a protocol of the papers' model (`Assemble.BlackHole.tokenize`: the whiteboard is a token count, changed only by dropping carried tokens or picking up tokens there), and `one_agent_fails` holds for every protocol.  Not vacuous: two agents with no tokens solve the triangle in the same model (`GeneratedTokens.tokens_map_nonvacuous`), and two agents with four tokens each solve every instance (`GeneratedTokensMap.tokensMapAlgo_solves`, 5 Nov 2026), so the bound is tight.  Earlier: PROVED (PAPER MODEL), `Proofs.lb_agents_tokens_map` The model's token agents are stronger than the paper's (E10), so the lower bound holds for the paper's agents (hub task 173, TM2: FAITHFUL). |
| `tokens-map` | optimality of `agents`: two | `Claims.black_hole_search.obligation_optimal_agents_tokens_map` | PROVED — `GeneratedTokensMap.optimal_agents_tokens_map` (5 Nov 2026), over the generated `model_tokens_map`: two agents with the map and **four tokens each** (`tokensMapAlgo.tokens = 4`, whatever the graph) solve every simple 2-connected instance (`tokensMapAlgo_solves`); one agent solves none (`Generated.tokens_map_needs_two`).  The protocol (`Papers/BlackHoleTokensMapTwoAgents.lean`, `tokProto_solves`) explores the two orders of an st-numbering as `BlackHoleMapTwoAgents` does, but keeps each count in the graph: a frontier marker token on the agent's last safe node (dropped on the new node before the old one is picked up) and a home flag of weight `i + 1`; a reader walks the other's explored region while no marker lies there.  A committed agent's tokens are final, so the other never commits against it (at most one dies).  The bridge `run_tokenize_code`: every action changes the tokens on its node by exactly the change of `used ≤ 4`, so `tokenize` never clamps.  Not the one-pebble algorithm of [Flocchini2012PingPong]; its cost is not bounded, so the time rows stay open (E10: the paper's one-pebble two-agent algorithm is not formalised; hub task 173, TM3.) |
| `tokens-map` | optimality of `time`: the same as with whiteboards | `Claims.black_hole_search.obligation_optimal_time_tokens_map` | PROVED (`RowsTokensMap.obligation_optimal_time_tokens_map`) — hub task 401, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — restated as Θ (hub task 173, TM4): `ThetaBoundTimeT … (n·log2 n)`, the Ω half from the source ([Flocchini2012PingPong] p. 22 → [Dobrev2006Searching] Thm 5.3 → [Dobrev2007Ring] Thm 1 on rings, transfer through `tokenize`), reviewed table `OPTIMALITY_THETA_FROM_SOURCE`; the earlier statement was the result's O-bound with the Ω half dropped. Proof follows hub task 339. |
| `tokens` | result [Dobrev2013Tokens]: `Δ+1` agents | `Claims.black_hole_search.obligation_Dobrev2013Tokens_tokens_0` | STATED ONLY — (10 Nov 2026: the goal of `model_tokens` is the covering walk, `coverGoal`; with the old goal the row was false for `d ≥ 4` by Theorem U, a token protocol being a protocol; it is no longer refuted, but needs a token protocol: Ignorance-R uses unbounded whiteboards, `proof/bhs-goal-repair-audit.md` §4.2.)  **restated 5 Nov 2026 by the generator** (`degree_class` of `scripts/formalize.py`): the claim is now per degree class, `∀ d, ∃ alg, agents alg ≤ d + 1 ∧ ∀ w, admits alg w → degree w ≤ d → Solves alg w` (no time bound recorded).  The earlier shape refutation (`GeneratedShape.not_claim_tokens_0_shape`) is now about the legacy statement (`GeneratedShape.legacy_tokens_0`), not this obligation.  Open: needs the token algorithm of [Dobrev2013Tokens], not formalised |
| `tokens` | result [Balamohan2016Tokens]: `Δ+2` agents, `O(mn)` moves | `Claims.black_hole_search.obligation_Balamohan2016Tokens_tokens_1` | PROVED (`RowsTokens.obligation_Balamohan2016Tokens_tokens_1`) — hub task 6146, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — (10 Nov 2026: the goal is the covering walk; no longer refuted by Theorem U; needs a port of the 3-token protocol.)  **restated 5 Nov 2026 by the generator** (`degree_class` of `scripts/formalize.py`): the claim is now per degree class, `∃ C, ∀ d, ∃ alg, agents alg ≤ d + 2 ∧ ∀ w, admits alg w → degree w ≤ d → Solves alg w ∧ timeBounded alg w ∧ time alg w ≤ C·m·n + C`; consistent with the agent lower bound `lb_Balamohan2016Tokens_tokens_0` (`QuestionOn (degree ≤ d) (agents ≤ d + 1)`).  The earlier shape refutation (`GeneratedShape.not_claim_tokens_1_shape`) is now about the legacy statement (`GeneratedShape.legacy_tokens_1`), not this obligation.  Open: needs the algorithm of [Balamohan2016Tokens], not formalised; proof submitted 22 Dec 2026 (hub task 6146: `RowsTokens.obligation_Balamohan2016Tokens_tokens_1`, MobilityMatters/Survey/BlackHoleSearch/Rows/Tokens.lean; independent automated review ok; coordinator acceptance pending) |
| `tokens` | lower bound [Balamohan2016Tokens] on `agents`: at least `Δ+2` | `Claims.black_hole_search.obligation_lb_Balamohan2016Tokens_tokens_0` | STATED ONLY — (10 Nov 2026: the goal is the covering walk; the source's proof reads the goal only through exploration, so it survives, but non-vacuity needs a token solver.)  **statement corrected 24 Oct** (uniform: `∃ d₀, ∀ d ≥ d₀, QuestionOn (degree ≤ d) (agents ≤ d + 1)`, the adversary choosing the graph for every large enough `Δ` (Theorem 1 of [Balamohan2016Tokens]); the per-graph reading was false; `verify/ranking-notes.md`, "Needs rows: audit 24 Oct") |
| `tokens` | lower bound [Balamohan2016Tokens] on `time`: at least `Ω(n²/Δ)` | `Claims.black_hole_search.obligation_lb_Balamohan2016Tokens_tokens_1` | PROVED (`RowsTokensLower.obligation_lb_Balamohan2016Tokens_tokens_1`) — hub task 6194, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'); every ratio below 2 is `RowsTokensLower.time_lower_ratio`, and `RowsTokens.class_met` (hub task 6146) gives a solver of the class for Δ ≥ 4, so the row is not vacuous. Earlier: STATED ONLY — 11 Nov 2026: restated per degree class by the generator fix: `∃ p q, p < 2q ∧ ∃ d₀, ∀ d ≥ d₀, NeedsOmegaTimeT (M.onPrograms (fun alg => q * M.agents alg ≤ p * d)) (fun w => M.size w ^ 2 / d) (fun w => M.degree w ≤ d)`; no longer vacuous by shape, not proved (needs [Balamohan2016Tokens] Theorem 3 in the engine, and a token solver of fewer than `2Δ` agents for non-vacuity). The old statement is `GeneratedShape.legacy_lb_tokens_1` (`lb_tokens_time_vacuous`). Before: STATED ONLY — (10 Nov 2026: over the covering goal the shape is the same; `GeneratedShape.no_solver_tokens` now reads `exists_failing_cover`; still vacuous, not booked.)  **5 Nov 2026, model shape (not a result):** no algorithm of the generated model solves every admitted instance (`GeneratedShape.no_solver_tokens`: a team of `k` agents fails on the Theorem 3.4 graph (a token protocol is a protocol, `tokenize`) of maximum degree `max k 3`), so `NeedsOmegaTime` holds vacuously (`GeneratedShape.lb_tokens_time_vacuous`), not booked. The team admission was rejected (`GeneratedShape`, last section); on 5 Nov 2026 the generator restated the `Δ`-indexed **claims** per degree class (`degree_class`), but this `NeedsOmegaTime` shape (over the algorithms that solve every admitted instance) is unchanged, so it is still vacuous here; a per-degree-class time lower bound is the remaining fix. **6 Nov 2026, program class** (`PROGRAM_CLASS`): the precondition "teams of `(2 − ε)Δ` agents" ([Balamohan2016Tokens] Theorem 3) is now in the statement, `NeedsOmegaTime (M.onPrograms (TeamBelowTwiceDegree M)) (n²/Δ)`; the vacuous proof restricts (`GeneratedShape.lb_tokens_time_vacuous`) and stays not booked; the bound statement is proved in Lean (hub task 6194, 22 Dec 2026: `RowsTokensLower.obligation_lb_Balamohan2016Tokens_tokens_1`, MobilityMatters/Survey/BlackHoleSearch/Rows/TokensLower.lean; content in `time_lower_ratio`), but not booked: non-vacuity of the class (`class_met`, hub tasks 6146/6155) is still open |
| `tokens` | optimality of `agents` (tight): `Δ+2` with `O(1)` tokens | -- (`obligation_optimal_agents_tokens` withdrawn) | WITHDRAWN — 16 Nov 2026 (hub task 86, review of 15 Nov, #39): not stated.  Hub task 39 (14 Nov) had stated it as the conjunction of `obligation_Balamohan2016Tokens_tokens_1` and `obligation_lb_Balamohan2016Tokens_tokens_0`, which contradicts `obligation_Dobrev2013Tokens_tokens_0` in the same model.  The lower half, [Balamohan2016Tokens] Theorem 1 (p. 5), holds only for a constant token load `t = O(1)` (sect. 1.2, p. 170: "if t = O(1), then Delta+1 agents are not sufficient"); [Dobrev2013Tokens] solves the variant with `Δ+1` agents and `O(Δ²)` tokens.  The model has no token-load measure on `M.Algo`, so a per-degree-class lower half without a token budget contradicts that row.  Needs the token model (tasks 16-18, 25).  The generator records the reason (`OPTIMALITY_NOT_STATED` of `scripts/formalize.py`).  The pre-existing row `lb_Balamohan2016Tokens_tokens_0` has the same defect and is left to a separate task |
| `tokens` | optimality of `time`: a gap, `O(mn)` versus `Ω(n²/Δ)` | -- | not stated |
| `sync-map` | result [Czyzowicz2006Complexity]: 2 agents, a `9.3`-approximation | `Claims.black_hole_search.obligation_Czyzowicz2006Complexity_sync_map_0` -- (withdrawn, `RESULT_NOT_STATED`) | NOT STATED (hub task 173, SM1/SM2) — the papers' results are polynomial-time approximation algorithms (Czyzowicz Thm 5.1 p. 241; Klasing Thm 2 p. 218, p. 220); the model does not count computation, so the ratio holds trivially by the instance-wise optimal protocol (`GeneratedSyncOptimal.optimal_spec`) and certifies nothing; the time also differs (no return to s, the black-hole-free graph excluded). The degenerate proofs `result_sync_map_93`, `result_sync_map_27_8` were removed with the statements. |
| `sync-map` | result [Klasing2007Hardness]: 2 agents, a `3 3/8`-approximation | `Claims.black_hole_search.obligation_Klasing2007Hardness_sync_map_1` -- (withdrawn, `RESULT_NOT_STATED`) | NOT STATED (hub task 173, SM1/SM2) — the papers' results are polynomial-time approximation algorithms (Czyzowicz Thm 5.1 p. 241; Klasing Thm 2 p. 218, p. 220); the model does not count computation, so the ratio holds trivially by the instance-wise optimal protocol (`GeneratedSyncOptimal.optimal_spec`) and certifies nothing; the time also differs (no return to s, the black-hole-free graph excluded). The degenerate proofs `result_sync_map_93`, `result_sync_map_27_8` were removed with the statements. |
| `sync-map` | lower bound [Klasing2007Hardness] on `time`: NP-hard (the bound mentions quantities the model does not have) | -- | not stated Klasing Thm 1 p. 208 (planar dBHS NP-hard), Czyzowicz Thm 4.1 p. 238; the 389/388 inapproximability is not in [Klasing2007Hardness] (p. 220 still asks it); source being verified by the coordinator (hub task 173, SM3/SM5). |
| `sync-map` | optimality of `agents`: two | `Claims.black_hole_search.obligation_optimal_agents_sync_map` | PROVED — `Generated.optimal_agents_sync_map`, over the generated `model_sync_map` (4 Nov 2026): synchronous agents with a map and no marking; two agents (a prober and a waiter that sees whether the prober came back) solve every simple 2-connected graph (`BlackHoleSyncModel.two_agents_solve_sync_map_coded`), one agent solves none (`sync_one_agent_fails`) On simple 2-connected graphs (E7); FAITHFUL (hub task 173, SM4). |
| `sync-map` | optimality of `time`: a gap, `3 3/8` versus `389/388` | -- | not stated The the 389/388 inapproximability is not in [Klasing2007Hardness] (p. 220 still asks it); source being verified by the coordinator (hub task 173, SM3/SM5). |
| `dynamic-ring` | result [DiLuna2025DynamicBHS]: 3 agents, `O(n^1.5)` moves | `Claims.black_hole_search.obligation_DiLuna2025DynamicBHS_dynamic_ring_0` | PROVED (`DynamicRingUpper.obligation_DiLuna2025DynamicBHS_dynamic_ring_0`) — hub task 6384, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine `Assemble/BlackHoleDynamic.lean`, hub task 340; bound). Audit #171: FAITHFUL to [DiLuna2025DynamicBHS] Thm 17 p.20 (three co-located agents, Pebble model, O(n^1.5) rounds); model readings needed: oriented ring, n known, pebbles, seeing agents, weak termination (engine brief D3-D7, task #340). Earlier: 6 Nov 2026 the time slot became `O(Nat.sqrt (n^3))`. proof submitted 23 Dec 2026 (hub task 6384: `DynamicRingUpper.obligation_DiLuna2025DynamicBHS_dynamic_ring_0`, MobilityMatters/Survey/BlackHoleSearch/Rows/DynamicRingUpper.lean; independent automated review ok; coordinator acceptance pending) |
| `dynamic-ring` | lower bound [DiLuna2025DynamicBHS] on `agents`: at least 3 | `Claims.black_hole_search.obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_0` | PROVED (`DynamicRingAgentsLower.lb_agents_dynamic_ring`) — hub task 6383, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine `Assemble/BlackHoleDynamic.lean`, hub task 340; bound) — uniform `QuestionOn`, at most two agents (corrected 24 Oct, `verify/ranking-notes.md`). Audit #171: FAITHFUL to Thm 2 p.6 (n > 3); 'n must be known' is Thm 3 p.6, its own record (survey-data batch). |
| `dynamic-ring` | lower bound [DiLuna2025DynamicBHS] on `time`: at least `Ω(n^1.5)` | `Claims.black_hole_search.obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_1` | PROVED (`DynamicRingTimeLower.obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_1`) — hub task 6389, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine `Assemble/BlackHoleDynamic.lean`, hub task 340; bound). Audit #171: restated over the three-agent programs, `NeedsOmegaTime (M.onPrograms (fun alg => M.agents alg = 3)) (√n³)` (Lean 0c88a1d4): Thm 11 p.12 is 'with three agents'; the old form claimed Ω(n^1.5) for every team, which no source states. Non-vacuity needs `Model.ProgramsMet` (Thm 17's solver). proof submitted 23 Dec 2026 (hub task 6389: `DynamicRingTimeLower.obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_1`, MobilityMatters/Survey/BlackHoleSearch/Rows/DynamicRingTimeLower.lean; independent automated review ok; coordinator acceptance pending) |
| `dynamic-ring` | optimality of `agents`: three | `Claims.black_hole_search.obligation_optimal_agents_dynamic_ring` | PROVED (`DynamicRingAgentsOptimal.obligation_optimal_agents_dynamic_ring`) — hub task 6388, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine `Assemble/BlackHoleDynamic.lean`, hub task 340; bound). Audit #171: FAITHFUL (Thm 18 p.20 = Thm 2 + Thm 17). proof submitted 23 Dec 2026 (hub task 6388: `DynamicRingAgentsOptimal.obligation_optimal_agents_dynamic_ring`, MobilityMatters/Survey/BlackHoleSearch/Rows/DynamicRingAgentsOptimal.lean; independent automated review ok; coordinator acceptance pending) |
| `dynamic-ring` | optimality of `time`: `Θ(n^1.5)` | `Claims.black_hole_search.obligation_optimal_time_dynamic_ring` | PROVED (`DynamicRingTimeLower.obligation_optimal_time_dynamic_ring`) — hub task 6389, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine `Assemble/BlackHoleDynamic.lean`, hub task 340; bound). Audit #171: restated: `ClaimT M (atMost 3) … (bigO √n³) ∧ NeedsOmegaTimeT (M.onPrograms (fun alg => M.agents alg = 3)) (√n³)`; Thm 18 p.20 is optimality among three-agent algorithms. proof submitted 23 Dec 2026 (hub task 6389: `DynamicRingTimeLower.obligation_optimal_time_dynamic_ring`, MobilityMatters/Survey/BlackHoleSearch/Rows/DynamicRingTimeLower.lean; independent automated review ok; coordinator acceptance pending) |
| `byzantine` | result [DiLuna2025Byzantine]: `2f+2` agents, `O(n+f)` rounds | `Claims.black_hole_search.obligation_DiLuna2025Byzantine_byzantine_0` -- (withdrawn, `RESULT_NOT_STATED`) | NOT STATED (hub task 170, 18 Nov 2026: the unconstrained `Claim M .finite` obligation withdrawn through `RESULT_NOT_STATED`; no model, the engine's `faults` axis has no weak-Byzantine value; [DiLuna2025Byzantine] Thm 2/4 p. 357/359 and Thm 3/5 p. 358/360; engine extension planned as hub task 343) |
| `byzantine` | optimality of `agents`: asymptotically optimal (the survey records it as `near`) | -- | not stated (hub task 170: the agent bound is tight by [DiLuna2025Byzantine] Thm 1 p. 356; survey-data correction near -> tight pending) |
| `byzantine` | optimality of `time`: unknown (no time lower bound recorded) | -- | not stated |
| `byzantine-whiteboards` | result [DiLuna2025Byzantine]: `(f+1)(Δ+1)` agents, `O(m+f)` rounds | `Claims.black_hole_search.obligation_DiLuna2025Byzantine_byzantine_whiteboards_0` -- (withdrawn, `RESULT_NOT_STATED`) | NOT STATED (hub task 170, 18 Nov 2026: the unconstrained `Claim M .finite` obligation withdrawn through `RESULT_NOT_STATED`; no model, the engine's `faults` axis has no weak-Byzantine value; [DiLuna2025Byzantine] Thm 2/4 p. 357/359 and Thm 3/5 p. 358/360; engine extension planned as hub task 343) |
| `byzantine-whiteboards` | optimality of `agents`: asymptotically optimal (the survey records it as `near`) | -- | not stated (hub task 170: the agent bound is tight by [DiLuna2025Byzantine] Thm 1 p. 356; survey-data correction near -> tight pending) |
| `byzantine-whiteboards` | optimality of `time`: unknown (no time lower bound recorded) | -- | not stated |
| `dynamic-whiteboards` | result [Kaur2026Dynamic]: 6 agents, `O(m²)` rounds | `Claims.black_hole_search.obligation_Kaur2026Dynamic_dynamic_whiteboards_0` | PROVED (`DynamicWhiteboardsUpper.obligation_Kaur2026Dynamic_dynamic_whiteboards_0`) — hub task 6385, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine `Assemble/BlackHoleDynamic.lean`, hub task 340; bound). Audit #171: FAITHFUL to [Kaur2026Dynamic] Thm 6.3 p.31 (6 agents, O(|E|²) rounds, μ = 1); μ = 1 and O(log n) bits per agent and node are text only until the engine (#340). |
| `dynamic-whiteboards` | lower bound [Kaur2026Dynamic] on `agents`: at least 4 (Theorem 4.1, `K₃`, `μ = 1`) | `Claims.black_hole_search.obligation_lb_Kaur2026Dynamic_dynamic_whiteboards_0` | PROVED (`DynamicWhiteboardsLower.obligation_lb_Kaur2026Dynamic_dynamic_whiteboards_0`) — hub task 6382, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (engine `Assemble/BlackHoleDynamic.lean`, hub task 340; bound) — uniform `QuestionOn` (at most three agents). Audit #171: FAITHFUL to Thm 4.1 p.21 (K_3, μ = 1) in K's blind-agent model (an agent learns a missing edge only by failing to cross it).; proof submitted 23 Dec 2026 (hub task 6382: `DynamicWhiteboardsLower.obligation_lb_Kaur2026Dynamic_dynamic_whiteboards_0`, `MobilityMatters/Survey/BlackHoleSearch/Rows/DynamicWhiteboardsLower.lean`; independent automated review ok; coordinator acceptance pending) |
| `emerging-ring-sync` | result [Bonnet2026Searching]: 3 agents, `O(n)` rounds | `Claims.black_hole_search.obligation_Bonnet2026Searching_emerging_ring_sync_0` | PROVED — `GeneratedEmerging.result_emerging_ring_sync`, over the generated `model_emerging_ring_sync` (4 Nov 2026): Algorithm A3 with three agents; every run is solved at most `8n + 10` rounds after the appearance (`BlackHoleEmergingThree.three_agents_solve_emerging_time`), so the model's cost (rounds after the appearance) is `O(n)` (the paper: `4n`; a simulation for `n ≤ 12` gives `4n − 5`) |
| `emerging-ring-sync` | lower bound [Bonnet2026Searching] on `agents`: at least 3 (Theorem 1) | `Claims.black_hole_search.obligation_lb_Bonnet2026Searching_emerging_ring_sync_0` | PROVED — `GeneratedEmerging.lb_emerging_ring_sync`, over the generated `model_emerging_ring_sync` (4 Nov 2026): uniform (no algorithm with at most two agents solves every admitted instance); it fails on the ring of five nodes by Theorem 1 of [Bonnet2026Searching] (`BlackHoleEmerging.two_agents_fail_emerging`, proved for every ring of at least five nodes, even with a safe home base) and, for one agent, by the initial black hole (`erun_zero`, `sync_one_agent_fails`).  Not vacuous: four agents solve the triangle (`triProtocol_solves`).  The proved row is weaker than Theorem 1 (hub task 172 audit, 18 Nov 2026): the goal is `ESolves`, which asks every survivor to terminate (`Papers/BlackHoleEmerging.lean:94`), a view lists only the agents still at the node (E8, `Papers/BlackHoleSyncModel.lean:106-107`), and the model has no whiteboards; Theorem 1 holds in the paper's stronger reading, so it implies this one |
| `emerging-ring-sync` | optimality of `agents`: three | `Claims.black_hole_search.obligation_optimal_agents_emerging_ring_sync` | PROVED — `GeneratedEmerging.optimal_agents_emerging_ring_sync`, over the generated `model_emerging_ring_sync` (4 Nov 2026): Algorithm A3 of [Bonnet2026Searching] (traveler, waiter, next traveler rotating roles; a cautious walk after a detection) solves every consistently oriented ring of `n ≥ 3` nodes for every home base, without whiteboards (`Papers/BlackHoleEmergingThree.lean`, `three_agents_solve_emerging_home`; A3 needs no pre-processing for `n ∈ {3, 4}` when `n` is known); no algorithm with at most two agents solves the ring of five nodes (Theorem 1).  The lower half carries the qualification of the row above (stronger goal, agents blind to terminated mates, E8; hub task 172) |
| `emerging-ring-async` | result [Bonnet2026Searching]: `n` agents, `O(n)` epochs | `Claims.black_hole_search.obligation_Bonnet2026Searching_emerging_ring_async_0` | PROVED (`EmergingRingAsyncModel.result_emerging_ring_async`) — hub task 6904, accepted 24 Dec 2026, Lean fca38c8eb; bound 24 Dec 2026 to the hand-written `model_emerging_ring_async`. Caveat: `n ≥ 3`; our A5 reads `n`; `n = 2` NOT FORMALISED |
| `emerging-ring-async` | lower bound [Bonnet2026Searching] on `agents`: at least 3 (derived from Theorem 1) | `Claims.black_hole_search.obligation_lb_Bonnet2026Searching_emerging_ring_async_0` | PROVED (`EmergingRingAsyncModel.lb_emerging_ring_async`) — hub task 6904, accepted 24 Dec 2026, Lean fca38c8eb; bound 24 Dec 2026 to the hand-written `model_emerging_ring_async`. Caveat: the survey's derivation; the paper states Theorem 1 for synchronous agents (hub task 172) |
| `emerging-sync` | result [Kaur2026Black]: 4 agents, `poly(n)` rounds | `Claims.black_hole_search.obligation_Kaur2026Black_emerging_sync_0` | PROVED (`RowsEmergingSync.obligation_Kaur2026Black_emerging_sync_0`) — hub task 400, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Qualified: over simple 2-connected graphs only (E7/ES1; Kaur: all connected graphs); memory not measured (E2); agents blind to terminated mates (E8); goal stricter than the paper (C1/ES0). Route: a UXS of length at most (n+1)^9 by the random-walk union bound (hub tasks 448, 453, 454) and the cautious chain movement of four agents along it (Remark 3.2; hub tasks 449, 458-460, 472, 473); time C*(n+1)^9 + C rounds after the appearance. Earlier: STATED ONLY (hub task 173, ES1: open) — over simple 2-connected graphs (E7; Kaur: all connected graphs), memory O(log n) not measured (E2); the depth-first `O(m)` bound with `O(log Δ)` bits per node (Remark 3.3) needs node storage and stays text. Earlier: 6 Nov 2026 the time slot became `∃ p, O((n+1)^p)`. |
| `emerging-sync` | lower bound [Bonnet2026Searching] on `agents`: at least 3 (the ring bound) | `Claims.black_hole_search.obligation_lb_Bonnet2026Searching_emerging_sync_0` | PROVED — `GeneratedEmerging.lb_emerging_sync`, over the generated `model_emerging_sync` (4 Nov 2026): uniform (no algorithm with at most two agents solves every admitted instance); it fails on the ring of five nodes by Theorem 1 of [Bonnet2026Searching] (`BlackHoleEmerging.two_agents_fail_emerging`, proved for every ring of at least five nodes, even with a safe home base) and, for one agent, by the initial black hole (`erun_zero`, `sync_one_agent_fails`).  Not vacuous: four agents solve the triangle (`triProtocol_solves`) (hub task 173, ES2, with #172's S2 qualification: the goal asks every survivor to terminate, views omit terminated mates (E8), no whiteboards; the unsafe home base only strengthens the adversary.) |
| `emerging-sync` | optimality of `agents` (tight): "3 or 4" | `Claims.black_hole_search.obligation_optimal_agents_emerging_sync` | PROVED (`RowsEmergingSync.obligation_optimal_agents_emerging_sync`) — hub task 400, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). The conjunction as generated (four agents suffice, with the qualifications of the upper row; two do not, [Bonnet2026Searching] Theorem 1); whether three suffice stays open (ES3, `open_emerging_sync_black_hole_search_0`). Earlier: STATED ONLY — 14 Nov 2026 (hub task 37: new definition, no proof asked): the conjunction of the two rows above (four agents suffice in polynomial time, [Kaur2026Black] Theorem 3.1; two agents do not, [Bonnet2026Searching] Theorem 1); whether three suffice stays open. The lower half is PROVED, the upper half STATED ONLY. |

## Audit of hub task 170 (18 Nov 2026): `async-whiteboards`, `byzantine`, `byzantine-whiteboards`

Source-contract audit (contract approved 18 Nov 2026; generator changes in Lean 879d6d59).

* `async-whiteboards`: the model's goal is `SolvedCover` only (the node reading of [Dobrev2006Searching] §1.1, p. 2). The result row W1 is FAITHFUL **to the §1.1 node reading**; it is weaker than the per-edge goal of §2.1 (p. 5). Dropping the per-edge goal is justified by Theorem U (`no_protocol_knows_a_link`, `BlackHoleNoLinkCertificate.lean`), proved in Lean only at the instance Δ = n − 1 = 4, inside footnote 1's relaxed range; the in-range case 3 ≤ Δ ≤ n − 4 (C8+b) is only on paper (`proof/bhs-ignorance-repair.md`; planned hub task 344). The lower bounds W2 (agents) and W3 (time) are FAITHFUL for the weaker goal, hence imply the per-edge versions; the hard instances of W3 assume n ≥ Δ + 4. W3: the constant is n²/(64d²) per degree class, not uniform in Δ. The "impossible" row (n unknown, or not 2-connected) stays not stated (outside the instances and the knowledge of the model). The duplicate "optimality of `agents`: not stated" row was deleted (the row is stated, see above).
* `byzantine`, `byzantine-whiteboards`: the result rows are NOT STATED (no weak-Byzantine model; planned hub task 343). The agent optimality reads "near" in the survey but is tight by [DiLuna2025Byzantine] Thm 1 p. 356 (survey-data correction for the coordinator's survey batch); time optimality unknown.
* Sources: [Dobrev2006Searching], [DiLuna2025Byzantine] (both in `papers/`). The optimality refs `[agents]`/`[time]` are survey-internal notes with no PDF; their content is D06 Thm 3.4/3.6/3.7 and DL25 Thm 1.

## The survey's version of 2 Nov 2026 (regenerated 3 Nov 2026)

* **A new axis, `appearance`** (`eventual`: the black hole may appear at any time and at
  any node [Bonnet2026Searching]; `initial`: present from the start, the home base safe).
  Every variant records it, so the ten original variants now carry
  `appearance = initial` in their assumptions.  The assembler has the field
  (`GraphAgentAxes.appearance`, `BlackHoleAppearance`) and writes it down in every variant
  (`blackHoleSearchAssumptions`); **only `initial` is assembled** (the destructive
  semantics of S12, from round 0).  Of the three variants with
  `eventual` (`emerging-ring-sync`, `emerging-ring-async`, `emerging-sync`), only
  `emerging-ring-async` has **no model** (`Models.lean` says why); `emerging-ring-sync` and
  `emerging-sync` are assembled over `BlackHoleEmerging` (hub tasks 172, 173).
* **Four new variants**: `dynamic-whiteboards` ([Kaur2026Dynamic]; no model: the assembler has no `1-interval`
  dynamics, `Models.lean`, as for `dynamic-ring`) and the three emerging ones.  Their 15 records give 9 obligations (rows above)
  and 6 open questions (`open_dynamic_whiteboards_black_hole_search_0..2`,
  `open_emerging_*_black_hole_search_0`).
* **The four new agent lower bounds are stated uniformly** (`PER_INSTANCE_UNIFORM` in
  `scripts/formalize.py`), as the audit of 24 Oct did for `dynamic-ring`: each is an
  adversary's choice of a graph (`K₃` for [Kaur2026Dynamic], Theorem 4.1; a large enough
  ring for [Bonnet2026Searching], Theorem 1), and the per-instance `Needs` the generator
  wrote first claimed the bound on every graph, the small ones included, where the black
  hole is located by elimination.  The uniform reading is implied by any true
  per-instance one, so this choice never states more than the papers.
* The proofs of `Proofs.lean` are unaffected: the papers' models take the assumptions as a
  parameter, and the obligations they discharge did not change.

## Validation of the discharged results (3 Nov 2026)

Each of the six discharged rows was re-checked against the Lean source:

| row | checked |
|---|---|
| all six | `#print axioms`: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry` in `Papers/BlackHoleModel.lean`, `Papers/Dobrev2006Searching.lean`, `Papers/Dobrev2007Ring.lean`, `Survey/BlackHoleSearch/Proofs.lean`; the types are the obligations of `Claims.lean`, with the assumptions of the variant (`rfl`) |
| the papers' model | the black hole destroys an agent on arrival and leaves no trace (`arriveStep`); the view is the degree, the whiteboard and the entry port, never the other agents; whiteboards are read and written in one atomic action; a fair schedule activates every agent infinitely often; an agent in transit is delivered only by its own events.  The goal is *weaker* than the papers' (one reported path to the black hole, not the status of every edge), so every impossibility is at least the papers' |
| `lb_agents_async_sod`, `_async_map`, `_tokens_map`, `_async_ring` (`Needs … 2`) | `one_agent_fails` is the papers' argument (the black hole behind the first move; Lemma 2.1 if the agent never moves), on every simple graph with two nodes besides the home base; `TwoConnected` includes `3 ≤ n`; the team `0` is handled (`not_solves_zero`).  The per-instance reading is correct here (`PER_INSTANCE_OK`) |
| `lb_unknown_n_async_ring` (`Question`) | `rings_size_unknown`: one protocol fails on the 3-ring or on the 5-ring (a simulation `f35`/`g53` of the 3-ring in the 5-ring with slow links); the algorithm is one object for every ring, as "`n` unknown" requires; both instances use port bound `D = 2`, so the bound does not leak `n` |
| `lb_agents_async_whiteboards_theorem3_4_vacuous` (`∃ d₀, ∀ d ≥ d₀, QuestionOn`) | `theorem3_4` builds, for every protocol with at most `Δ` agents, a simple 2-connected graph of `n` nodes and maximum degree `Δ` on which it fails; the witness class `⟨d + 4, d⟩` has degree `d`; the name `_vacuous` is correct: no solver of a class is formalised |
| non-vacuity | `triangle_solves` (two agents, every labelling, every home base and black hole, every fair schedule) is a real protocol proof; `paperGraphModel_nonvacuous` gives the one-agent algorithm for every instance, so the smaller values exist |

Verdict: the six results hold as recorded.  The known gap stays: no result is
transported to the generated `Models.model_<variant>` (section *Why not through the
generated model*).

## What is discharged, exactly

| survey obligation | Lean declaration (in `MobilityMatters/Survey/BlackHoleSearch/Proofs.lean`) | status |
|---|---|---|
| `lb_Dobrev2006Searching_async_whiteboards_0`: at least `Δ + 1` agents | `lb_agents_async_whiteboards_theorem3_4_vacuous` (from `Dobrev2006Searching.theorem3_4`) | PROVED (VACUOUS): proved in `paperClassModel` on the classes `3 ≤ Δ ≤ n - 4`; no solver of a class is formalised (Theorem 3.7 is not); the case `n - 4 < Δ < n` (`Δ` agents) is not covered |
| `lb_Dobrev2006Searching_async_sod_0`: at least 2 agents | `lb_agents_async_sod` (from `BlackHoleModel.one_agent_fails`) | PROVED (PAPER MODEL); the model has no separate sense of direction: the bound holds on every simple 2-connected graph, whatever its labelling |
| `lb_Dobrev2006Searching_async_map_0`: at least 2 agents | `lb_agents_async_map` | PROVED (PAPER MODEL); the bound is per instance and for every protocol, so it holds for protocols that know the map |
| `lb_Dobrev2006Searching_tokens_map_0`: at least 2 agents | `lb_agents_tokens_map` | PROVED (PAPER MODEL); a token is a mark on a whiteboard, so the impossibility with whiteboards implies the one with tokens |
| `lb_Dobrev2007Ring_async_ring_0`: at least 2 agents (Lemma 1) | `lb_agents_async_ring` | PROVED (PAPER MODEL), on every ring (every port labelling) |
| `lb_Dobrev2007Ring_async_ring_2`: impossible if `n` is unknown (Lemma 2) | `lb_unknown_n_async_ring` (from `Dobrev2007Ring.lemma2`) | PROVED (PAPER MODEL): no algorithm solves both the 3-node and the 5-node ring; the 3-node ring alone is solved (`triangleAlgo_solves`) |
| `optimal_agents_async_ring`: the agent complexity is two | `optimal_agents_async_ring_knownRing` (from `BlackHoleRingTwoAgents.two_agents_solve_ring_coded` and `one_agent_fails`) | PROVED (PAPER MODEL, `n` KNOWN): `AgentComplexityIs (paperKnownRingModel …) 2`.  The model reads the variant with `n` known (the survey's record: "$n$ known"): an instance is a ring size and a home base, an algorithm a protocol for every size.  The rings carry every port labelling (`ringL n hn lab`: at `x` the port `lab x` leads to `x + 1`), which the agents do not know; away from home an agent steers by its entry port, and it records the ports of its path to report it.  The whiteboard holds two counts below `n`, so `O(log n)` bits, as the survey's record assumes.  It is still a paper-model result, not one in the generated model.  The protocol is not the paper's DIVIDE (cost `2n log n + O(n)`) but a simpler one (`O(n²)` moves): each agent explores its own side one new node per trip and reports its count on the home base's whiteboard in the same atomic action in which it reads the other's; it stops when the counts add up to `n − 2`.  At most one agent dies (an agent heads into the black hole only after reading that the other has not finished its side).  The cost is not formalised, so the time rows stay STATED ONLY |
| `lb_Dobrev2007Ring_async_ring_0` in the known-size model | `lb_agents_async_ring_knownRing` | the same lower bound, in a model where two agents solve **every** instance, so it is tight there |
| `optimal_agents_async_map`: the agent complexity with a map is two | `optimal_agents_async_map_paper` (from `BlackHoleMapTwoAgents.two_agents_solve_st_coded`, `BlackHoleStNumbering.stNumbering_exists` and `one_agent_fails`) | PROVED (PAPER MODEL): `AgentComplexityIs (paperMapModel …) 2`.  In `paperMapModel` an algorithm is a protocol for every instance: the agents know the graph and the home base (the map), not the black hole.  Every 2-connected graph has an st-numbering from its home base (Lempel–Even–Cederbaum; proved by inserting ears, positions in `ℚ`); one agent explores it forwards, the other backwards, each along paths inside its own explored region, and they report counts at home as on the ring, so at most one dies.  Not the paper's `Θ(n log n)`-move algorithm; the cost is not formalised |
| `lb_Dobrev2006Searching_async_map_0` in the map model | `lb_agents_async_map_paperMap` | the same lower bound, tight in this model |
| non-degeneracy of `paperGraphModel` | `paperGraphModel_nonvacuous`, `triangleAlgo_solves` | two agents solve the triangle, an instance of both classes |
| the time bounds `lb_..._async_whiteboards_1`, `lb_..._async_ring_1`, the results (`Claim`s) and the optimality rows | -- | Historical paper-model assessment: these were not discharged by `Proofs.lean`; see the current generated-model table above for subsequent proofs. |

Corollaries 2.3 (a cut vertex) and 2.4 (unknown `n`) of [Dobrev2006Searching] are proved in
`Papers/Dobrev2006Searching.lean`; the survey's matching row of `async-whiteboards`
("impossible if `n` is unknown, or the graph is not 2-connected") has no proposition in
`Claims.lean`, so there is nothing to discharge.

The papers' agents are anonymous in [Dobrev2007Ring] and the model gives them identifiers;
the model asks a survivor for one path to the black hole rather than the status of every
edge.  Both make the impossibilities stronger than the papers' statements.

## What the goal file gives, and what is still missing

| piece | where it is | state |
| --- | --- | --- |
| the goal of the family | `Survey.BlackHoleSearch.Goal` (= `Specs.LocatesBlackHole` read over a run) | done |
| the readings of the goal | `Locates`, `AllSurvivorsKnow`, `KnowsForever`, `LocatesAndHalt` | done |
| the measures | `TeamSize`, `MoveCost`, `SearchTime`, `Lost` | done |
| the destructive semantics of the black hole | `Destroys`; the aliveness forced by the black hole, `aliveForced`, `runOfForced_destroys` | done |
| the Look–Compute–Move system of the family | `Survey.BlackHoleSearch.searchSystem`, `runOf` | done |
| the agent system on graphs (whiteboards, tokens, communication) | `MobilityMatters/Graphs/AgentsRound.lean` | exists; the black-hole instantiation is PENDING |
| the model of each of the ten variants | `MobilityMatters/Survey/BlackHoleSearch/Models.lean` | done (`model_<variant>`) |
| the number of *moves* of the asynchronous variants (an epoch-based count) | `MobilityMatters/Graphs/AgentsRound.lean` | PENDING: the time measure of the model counts rounds |
| the *answer* of an agent (the output channel of the black hole) | `MobilityMatters/Graphs/AgentsRound.lean` | PENDING: the model of the family has no output channel |
| the destructive semantics of the black hole in the generated model | `Assemble/GraphAgents.lean` (`ExecOk`, `bhSchedule`, `bhTask`) | done (S12): the destroyed agent never acts again, the run is admitted |
| the *home base*: the team starts at a safe node | -- | PENDING: the model does not require it |

## The variant modules of 23 Oct (`Variants/BlackHoleSearch/`): what they add to the obligations

Reviewed by the obligations lane; **no row changes status**, for these reasons.

| module result | closest obligation | verdict |
|---|---|---|
| `AsyncWhiteboards.theorem3_4_team` (Theorem 3.4), `survey_agent_lower_bound_vacuous` | `lb_Dobrev2006Searching_async_whiteboards_0` | already `PROVED (VACUOUS)` (`Proofs.lb_agents_async_whiteboards_theorem3_4_vacuous`); the module only re-exports it; no solver of the class (Theorem 3.7) is formalised |
| `Papers.BlackHoleModel.lemma2_1` (Lemma 2.1) | none (a step of the lower bounds already discharged) | no survey row of its own |
| `SyncMap.Czyzowicz2006Complexity.lemma3_1_fatal_crossing` | `result_Czyzowicz2006Complexity_sync_map_0` (`9.3`-approximation), `optimal_agents_sync_map` | Historical assessment of the lemma: it is a fragment of the approximation scheme, not a proof of the ratio. The generated ratio row has a degenerate proof, not booked — 6 Nov 2026: `GeneratedSyncOptimal.result_sync_map_93`, via a separate minimum-cost selection; the agent optimality row was already proved. Its `Scheme` has no goal, no map, no cost |
| `SyncMap.Klasing2007Hardness.lemma1_meetingNode_old` | `result_Klasing2007Hardness_sync_map_1` (`3 3/8`-approximation) | Historical assessment: a phase-level fragment, not the ratio. The generated ratio row has a degenerate proof, not booked — 6 Nov 2026: `GeneratedSyncOptimal.result_sync_map_27_8`, via a separate minimum-cost selection; NP-hardness is not stated |
| `Tokens.Balamohan2016Tokens.theorem1_counting_step` (pigeonhole) | `lb_Balamohan2016Tokens_tokens_0` (at least `Δ+2` agents) | STATED ONLY: the pigeonhole step is hypothesis-driven (the cardinal inequality and the encoding of a run by a token placement are assumed, `PROVED (CONDITIONAL)` at best as a lemma) and the adversarial graph family, the asymptotic choice of `Δ` and the model (tokens, agents with the homebase start) are not formalised; it is not the lower bound |

Model mismatches found: the sync-map and tokens modules carry their own local models (a
`Scheme` with `alive`/`move` fields, a counting abstraction) that agree with the generated
`model_sync_map` / `model_tokens` in neither the goal (the generated goal is "an agent stands on
the black hole", the paper's is "a survivor knows where it is"), the output channel, the home base,
nor the measure (rounds versus the approximation ratio of the length of a scheme).  Hence no
bridge is built, and no refutation is recorded.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `open_dynamic_whiteboards_black_hole_search_0` | `dynamic-whiteboards` | With at most one missing edge per round, do four or five co-located agents suffice? Three do not [Kaur2026Dynamic]. | STATED ONLY (no model: 1-interval not assembled): `ClaimT M (atMost 5) finite finite finite` (audit #171, OPEN_STATED, Lean 0c88a1d4); its four-agent version is the same with 4. |
| `open_dynamic_whiteboards_black_hole_search_1` | `dynamic-whiteboards` | With scattered agents and at most one missing edge per round, do $2\deg(v_{BH})+1$ or $2\deg(v_{BH})+2$ agents suffice? $2\deg(v_{BH})$ do not [Kaur2026Dynamic] and $2\deg(v_{BH})+3$ do [Bileski2026Don]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_dynamic_whiteboards_black_hole_search_2` | `dynamic-whiteboards` | With up to $\mu$ missing edges per round, can $O(\mu)$ co-located agents locate the black hole in polynomial time? The known algorithm with $6\mu$ agents takes exponential time [Kaur2026Dynamic]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_emerging_ring_async_black_hole_search_0` | `emerging-ring-async` | How many asynchronous agents without pebbles are needed with implicit termination: between 3 and $n$? With two pebbles four suffice [Bonnet2026Searching]. | NOT STATED (no model; hub task 172): the variant has no model, so the question stays text only (placeholder `True`, not a discharged row); it is the survey's reading of Table 1 (p. 18:3), Theorem 1 and Theorems 7/8, not a sentence of [Bonnet2026Searching]. |
| `open_emerging_ring_sync_black_hole_search_0` | `emerging-ring-sync` | Is one algorithm optimal in every respect at once: three agents, no knowledge of $n$, no pebble and $O(n)$ rounds? Left open by [Bonnet2026Searching]. | NOT STATED (hub task 172): no knowledge level of the engine is without `n` (`Assemble/BlackHole.lean:47`; `KnownAlgo`, `SodAlgo` and `MapAlgo` all take `n`) and the engine has no pebble (`marking` has no pebble value), so "no knowledge of $n$" is not expressible; the row stays the placeholder `True`, not a discharged row. |
| `open_emerging_sync_black_hole_search_0` | `emerging-sync` | The survey asks whether three synchronous agents suffice on arbitrary graphs [Kaur2026Black]; the generated obligation asserts that they do not. | STATED ONLY — no proof found for the generated obligation. The answer is for the Lean class only (n known, no node storage, simple 2-connected graphs); source [Kaur2026Black] §4 p. 27 (hub task 173, ES5). |

## Implementation pass — 6 Nov 2026

The two synchronous-map approximation rows are proved exactly. For each map,
finite choice over the possible black-hole nodes bounds the running time of the
existing two-agent solver; well-ordering chooses a least feasible time and a
protocol that attains it. The selected map-dependent protocol has the same
minimum cost as any feasible competitor with at most two agents (one agent is
impossible). This uses classical choice and is not a proof of either paper's
polynomial-time algorithm. `lake build MobilityMatters.Survey.BlackHoleSearch.GeneratedSyncOptimal`
and a separate `#print axioms` check for both row theorems passed; the only
axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Rows examined and not discharged:

- `async-whiteboards` result and optimal time: Ignorance and its quadratic
  cost certificate remain missing; its global time lower-bound statement is
  vacuous because there is no fixed-team solver for unbounded degrees.
  (Superseded — 10 Nov 2026: the result is proved with Ignorance-R; the time lower
  bound and the optimality are proved in their faithful per-class form,
  `GeneratedWhiteboardsTime.faithful_lb_time`, `faithful_optimal_time`.)
- `tokens` two results and agent/time lower bounds: require the token algorithms
  or their lower-bound constructions; the current global time bound is vacuous.
- `async-map` and `tokens-map` time result and optimality rows: the existing
  two-agent solvers do not establish the required n log n cost bounds.
- `dynamic-ring`, `dynamic-whiteboards`, `byzantine`, `byzantine-whiteboards`,
  and `emerging-ring-async`: no generated model exists for the relevant dynamics,
  faults or asynchronous emerging black hole. An assembler must represent those
  semantics before a generated-model proof can be attempted.
- `emerging-sync` polynomial-time result and its three-agent open-question
  statement: no general graph protocol with a polynomial cost certificate or
  impossibility theorem is available here; the latter statement asserts a
  negative answer, although the survey asks an open question.

The text-only open-question rows reduce to `True` and do not represent answers.


**6 Nov 2026 (evening): the sync-map ratio rows are not booked.** `GeneratedSyncOptimal` picks an optimal protocol per map (ratio 1) because the model charges nothing for computing it; the sources' results are polynomial-time approximation algorithms (the exact problem is NP-hard, Klasing 2007). By user decision, modelling the planner's computation is deferred. The free-planner proofs remain recorded but unbooked, and the rows stay STATED ONLY.

## Generator fix for the per-degree-class time lower bounds (10 Nov 2026)

**Done — 11 Nov 2026** (fix-queue lane): `PROGRAM_CLASS` entries of the three rows carry
`per_degree` (`scripts/formalize.py`); the regenerated `Claims.lean` changes those three
obligations only (dry run diff). `async-whiteboards`: both rows are now the faithful statements
verbatim and are bound to `GeneratedWhiteboardsTime.row_lb_time` / `row_optimal_time` (PROVED);
`tokens`: restated, STATED ONLY. The old statements are `GeneratedShape.legacy_lb_*`.

`obligation_lb_Dobrev2006Searching_async_whiteboards_1`, the lower half of
`obligation_optimal_time_async_whiteboards`, and `obligation_lb_Balamohan2016Tokens_tokens_1` are
generated as `NeedsOmegaTime (M.onPrograms C) f` with `C` a team class read on **every**
instance (`TeamAtMostDegreeSucc`, `TeamBelowTwiceDegree`) and the solvers required to solve **every**
admitted instance.  In `model_async_whiteboards` and `model_tokens` every instance is admitted
and no program solves them all (Theorem 3.4 on a graph of degree `max k 3`), so these statements
are true for an empty reason and can never become non-vacuous
(`GeneratedWhiteboardsTime.not_programsMet`, `GeneratedShape.no_solver_tokens`).  The fix in
`scripts/formalize.py` (`degree_class` + `PROGRAM_CLASS`): state the `Δ`-indexed time lower bounds
per degree class, as the claims already are since 5 Nov 2026,

  `∃ d₀, ∀ d ≥ d₀, NeedsOmegaTimeT (M.onPrograms (fun alg => M.agents alg ≤ d + 1)) (fun w => M.size w ^ 2) (fun w => M.degree w ≤ d)`

for `async-whiteboards` (team bound `Δ + 1` read at the class: `agents ≤ d + 1`), and for the
optimality row the conjunction of the generated per-class upper half with it.  For `tokens`
(`[Balamohan2016Tokens]` Theorem 3: teams below `(2 − ε)Δ`) the analogue is
`∃ p q, p < 2q ∧ ∃ d₀, ∀ d ≥ d₀, NeedsOmegaTimeT (M.onPrograms (fun alg => q * M.agents alg ≤ p * d)) (fun w => M.size w ^ 2 / d) (fun w => M.degree w ≤ d)`
(non-vacuous only with a token solver of `Δ + 2 … (2 − ε)Δ` agents, not formalised).  The exact
faithful statements proved for `async-whiteboards` are `FaithfulLbTime` and
`FaithfulOptimalTime` in `Survey/BlackHoleSearch/GeneratedWhiteboardsTime.lean`; once the
generator emits them, `faithful_lb_time` and `faithful_optimal_time` discharge the rows as stated.

## The `tokens` rows after Ignorance-R (10 Nov 2026)

None of the four `tokens` rows follows cheaply from Ignorance-R or from the proved lower bounds:

* `Dobrev2013Tokens_tokens_0` (`Δ + 1` agents) and `Balamohan2016Tokens_tokens_1` (`Δ + 2` agents,
  `O(mn)` moves) need token protocols.  Ignorance-R cannot be simulated with tokens by marking:
  a token algorithm has a fixed number of tokens per agent (`KnownAlgo.tokens`, independent of
  `n`), so every count is at most `k · tokens`, while Ignorance-R keeps at the home base request
  counters up to `n` and, at every node, the states of up to `d` ports (`Ω(log n)` bits); the
  token algorithms of [Dobrev2013Tokens] and [Balamohan2016Tokens] use different cautious-walk
  schemes and are not formalised.
* `lb_Balamohan2016Tokens_tokens_0` (`Δ + 2` agents needed) is [Balamohan2016Tokens] Theorem 1, a
  counting argument over token placements on an adversarial family; it is not implied by Theorem
  3.4 (which gives only `Δ + 1`), and its non-vacuity needs a token solver.
* `lb_Balamohan2016Tokens_tokens_1` (`Ω(n²/Δ)` for teams below `(2 − ε)Δ`) has the empty-class
  defect described above; the faithful per-class statement needs a token solver to be
  non-vacuous.  `Papers/Dobrev2006TimeLower.lower_bound` holds for every protocol, token ones
  included (`tokenize`), but only for teams of at most `Δ + 1` agents, which by Theorem 1 of
  [Balamohan2016Tokens] solve no class with tokens; it does not reach the row's team range.

### Read on the admitted instances (defect queue item 30) — 12 Nov 2026

The generator now emits these rows as `ClaimT` with the same four bounds (`scripts/formalize.py`, `CLAIM_ADMITTED_FAMILIES`): a `Claim` read its memory and time bounds, and any agent or colour bound that reads the instance, on **every** world of the model, the non-admitted ones included.  The proofs of the rows booked PROVED carry over unchanged by `Claim.claimT_of_admitted` (`Formalization/TeamFromInstance.lean`; on the admitted instances the team of the run is the algorithm's and the colours do not depend on the instance); no booking changed.  Rows: `obligation_Dobrev2007Ring_async_ring_0`, `obligation_Dobrev2006Searching_async_sod_0`, `obligation_optimal_time_async_sod_upper`, `obligation_Dobrev2006Searching_async_map_0`, `obligation_optimal_time_async_map`, `obligation_Flocchini2012PingPong_tokens_map_0`, `obligation_optimal_time_tokens_map`, `obligation_DiLuna2025DynamicBHS_dynamic_ring_0`, `obligation_Kaur2026Dynamic_dynamic_whiteboards_0`, `obligation_Bonnet2026Searching_emerging_ring_sync_0`, `obligation_Bonnet2026Searching_emerging_ring_async_0`, `obligation_Kaur2026Black_emerging_sync_0`.  (18 Nov 2026, hub task 172: `obligation_Bonnet2026Searching_emerging_ring_async_0` has since been restated per size class, see its row.)

### The old optimality and class shapes, read on the admitted instances (item 30, second batch) — 12 Nov 2026

The generator now emits `ThetaBound` as `ThetaBoundT`, `ThetaBoundTime` as `ThetaBoundTimeT` and `ClaimOn` as `ClaimTOn` (`scripts/formalize.py`, `OLD_SHAPES`): the claim is read on the admitted instances, and the lower half grows the bound itself, not the size of the instance (`NeedsOmega.toT`, `NeedsOmegaTime.toT` carry an old proof when the bound tends to infinity with the size).  No booking changed. `optimal_time_async_ring` keeps PROVED (`NeedsOmegaTime.toT`: `n log₂ n ≥ n`). Rows: `obligation_optimal_time_async_ring`, `obligation_optimal_time_dynamic_ring`.

