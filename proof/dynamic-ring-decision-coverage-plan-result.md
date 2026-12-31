# W2 checkpoint: decision coverage and port arbitration (6 November 2026)

**Current status, follow-up:** partial Lean invariants only; the all-schedules coverage assertion and both requested upper/optimality rows remain open. The earlier status paragraphs below record the previous checkpoint.

**Status:** stopped at the W2 arbitration checkpoint. No coverage theorem or generated row has been proved. This is a discrepancy in the set of executions represented by the model, not a counterexample to the exploration algorithm or to `KnownNDecisionCoverage` as currently defined.

## Exact trace and model

Take `w.n = 0`, `w.team = 2`, `w.boundSlack = 0`, both starts at node 0, and both private orientations `false`. The admitted pair is `knownNAlgorithm` and this world, with `w.team = knownNAlgorithm.k`. Initially both ports are empty, both agents have phase `init`, clock and blocked counter 0, and no failed access. Both request their local port 0, i.e. physical port `false` at node 0. Choose no edge deletion in this round. Both are eligible for this port; the paper's mutual-exclusion rule permits either one to gain access. In particular a legal first round grants agent 1 access, so agent 1 moves to node 1 and agent 0 remains at node 0 with failed access. The fixed `winner` definition selects the minimum eligible index, 0, for this very same configuration, so **no deletion schedule represents that agent-1-winning round**. The paper's §2.1 permits arbitrary initial placement and states only that one of several contenders succeeds; §3.1 explicitly analyses this co-located case. See local `DiLuna2020Dynamic.pdf`, pages 4–5 and Theorem 3 proof.

`KnownNDecisionCoverage` quantifies over all worlds and deletion schedules, but `run` uses this fixed winner. Hence its proof would not by itself establish the required all-arbitration result. Renaming the agents can match this particular initial choice but no argument is supplied that one global renaming matches all future choices, so that is not a valid replacement for quantification. Whether the algorithm actually fails under any permitted arbitration remains open here.

## Required coordinator repair

In the shared `MobilityMatters/Assemble/DynamicRing.lean`, parameterise `step`/`run` and the goals by a per-round, per-physical-port arbitration choice satisfying: a winner is eligible, an eligible nonempty set has exactly one winner, an occupied port is reserved for the round, and no winner exists when no eligible requester exists. Quantify `Solves`, `UniformBound`, `CoveredBy` and the coverage assertion over every such admissible arbitration schedule as well as every deletion schedule. Preserve the no-index-in-view restriction. Adapt the existing port-exclusivity, lower-bound and witness proofs and recheck the source's within-round port-switch semantics. The shared assembler and existing bridge are outside W2 ownership. A symmetry theorem reducing arbitrary histories to fixed priority would also have to prove equivalence of the complete observable executions; the one-round trace alone does not establish such a theorem.

The missing mathematical step after repair is a reachable-state, all-arbitration coverage invariant handling blocked streaks, failed access, catches and both relative orientations for arbitrary starts and bound slack. The existing reciprocal-catch and conditional forward-progress lemmas are not this invariant.

## Rows, measures, and timing

`obligation_DiLuna2020Dynamic_ring_0` and `obligation_optimal_agents_ring` remain **STATED ONLY**; no rows are proved by this checkpoint. The former's current generated body requires at most two agents but drops the source's `3N−6` time bound, so a future proof of that body needs the stated missing-time qualification. The two three-agent sibling exports have not been checked or claimed. The model's admission is equality of world team and algorithm team; the existing triangle witness is a same-model solvable instance, not a uniform upper bound.

Existing `knownN_stopped_iff` establishes, in the fixed-winner engine, that decision configuration `3N−6` follows that many completed moves and the stop flag first appears in configuration `3N−6+1`. It does not establish coverage by the decision configuration or identify the paper's termination-round convention.

## Checks and limitations

Read `AGENTS.md`, W2 and §4.3 of the replan, `DynamicRing.lean`, `DynamicRingCoverage.lean`, `RingRows.lean`, the current dynamic exploration tracker, and the local source paper's model and proof excerpts. The trace above is a direct definition/source audit, not a Lean theorem. An attempted targeted build of a new trace lemma failed on elaboration and was removed; no new Lean theorem or axiom audit is claimed. No full build was run. No experiment, shared-model edit, or commit was made.

## Repair attempt, 6 November 2026

The defect remains open. `DynamicRingArbitration.lean` supplies a candidate interface for a legal choice at each configuration and physical port, including a construction choosing any specified eligible agent. It is **not wired into** `step`, `run`, `Solves`, `UniformBound`, or `KnownNDecisionCoverage`; consequently the generated model and the already booked lower-bound row still have the fixed-priority interpretation. The migration and rechecking of the lower bound, non-vacuity witness, and conditional bridges remain necessary. In particular, the coverage theorem and W2 rows are not proved or booked by this attempt. The proposed interface does not alter generated statements or imports.

The lower-bound construction deletes the lone agent's requested edge and is therefore plausibly independent of arbitration; the triangle witness has initially distinct ports. These are proof sketches, not re-proofs under the repaired model. A complete repair must also prove port exclusivity and the timing lemmas for arbitrary choice histories, and then supply the paper's all-arbitration geometric invariant. The generated upper row still omits the source's time bound.

Verification of this attempt: `lake env lean MobilityMatters/Assemble/DynamicRingArbitration.lean` exited 0; the printed axioms of the two new theorems are `propext`, `Classical.choice`, and `Quot.sound`. The module is not imported by `MobilityMatters.lean`. The snapshot unittest passed 34 tests and `scripts/test_formalize_bounds.py` passed 13. The axiom audit failed to start on a missing `GridPortGraph.olean` during concurrent builds. The foreground `lake build MobilityMatters` encountered repeated missing-olean errors (including `Formalization/Claims.olean`) across unrelated modules and was interrupted after those failures to avoid continuing a build that could not succeed; no full-build success is claimed. Rerun the full build and audit after the shared build queue is stable.

## Implementation follow-up, 6 November 2026

The execution model has been migrated to round-indexed adversarial arbitration. `Arbitration` is now in `DynamicRing.lean`; `step` consumes a legal arbitration for its configuration, and `run` consumes an `ArbitrationSchedule`. `Solves`, `UniformBound`, `CoveredBy` and `KnownNDecisionCoverage` use those choices, and the goals quantify universally over schedules. A policy depends on round and configuration; this represents any sequence of choices on a single execution, because different rounds have separate policy entries. `scheduleChoosing_select` also proves that any eligible agent can be chosen at a specified round and configuration. The existing fixed-priority rule remains available as one adversarial policy and is used in the one-agent blocking construction, not as the execution semantics.

Port exclusivity, timing, the one-agent lower bound, the two-agent triangle witness, and the conditional bridges have been adapted to the new quantification. The generated claim bodies were not changed. The exact row and build status is given below; no unconditional coverage theorem is claimed.

A second discrepancy emerged in the candidate program. The paper's Figure 1 writes the blocked-streak predicate as `Btime = N - 1`, as did the original Lean program. With a 3-node ring and bound `N = 4`, agents start at nodes 0 and 1 pointing toward each other; the adversary removes their shared edge throughout. They are blocked for the first four rounds. At the beginning of round five, `Ttime = 4 = 2N - 4`, but `Btime = 4 > N - 1`, so equality is false. Both enter `Forward` and keep requesting the missing edge, and node 2 has not been visited at the decision time `3N - 6 = 6`. This is a hand-checked trace of the original engine's equality rule, also found by a separate small-state simulator, not a Lean-checked counterexample theorem. The observation is about the literal predicate and this execution model; the paper may intend a different convention or interpretation, which has not been established here.

The candidate program now uses `blocked ≥ N - 1`, so it handles that overlong streak. `knownNRule_bounces_on_long_streak` proves that local rule, but this is a program change from the literal equality in Figure 1, and is not a proof of overall correctness or of the paper's precise time bound. The independent simulator in `scratch/dynamic-w2/small_state_search.py` explored every start up to rotation, both private orientations, all one-edge deletions and legal contention winners through the decision time, for ring sizes 3–6 and bound slack 0–1; it found no uncovered final state for the modified rule. It is not a Lean proof and does not cover larger rings or bounds.

**Remaining W2 blocker:** `KnownNDecisionCoverage` still needs a formal all-schedules invariant for the modified rule, including separated starts, opposing orientations, catches, blocking streaks and slack. Consequently `obligation_DiLuna2020Dynamic_ring_0` and `obligation_optimal_agents_ring` remain STATED ONLY. The former's generated body still omits the source's `3N − 6` time bound. Do not book the sibling rows from this simulation. The engine's stop flag occurs at configuration `3N − 6 + 1`; the link between that convention and the paper's time measure remains to be reconciled.

Verification of this implementation follow-up: `LEAN_NUM_THREADS=1 lake build MobilityMatters.Survey.DynamicExploration.RingRows MobilityMatters.Assemble.DynamicRingArbitration` exited 0. This targeted build also built `DynamicRing` and `DynamicRingCoverage`. `LEAN_NUM_THREADS=1 lake env lean scratch/dynamic-w2/Axioms.lean` exited 0; the new theorems and the rechecked lower bound, witness, timing and conditional bridges use only `propext`, `Classical.choice` and `Quot.sound` (some use fewer). No full library build was run. The generated model imports `DynamicRing` through `Survey.DynamicExploration.Models`; `RingRows` imports `DynamicRingCoverage`, and the independent arbitration helpers import `DynamicRing`.

`scheduleExtending_apply` additionally proves that any sequence of legal choices at prescribed configurations extends to one total round-indexed arbitration policy. The failed equality-rule trace is reproducible with `python3 scratch/dynamic-w2/legacy_counterexample.py`; its state tuples are simulator output, not Lean certificates. The source (§2.1) says an occupied port cannot be acquired and that access remains denied throughout a round after a move attempt. The engine reserves every port occupied at the start of a round even if its occupant switches away; the source's treatment of that switch is not explicit in the passages checked, so equivalence for all within-round port switches remains an open model-audit point.

After adding the schedule-extension lemma, `LEAN_NUM_THREADS=1 lake build MobilityMatters.Assemble.DynamicRingArbitration` and `LEAN_NUM_THREADS=1 lake env lean scratch/dynamic-w2/ArbitrationAxioms.lean` both exited 0; the latter uses only the three standard axioms. A repeat of the larger `Axioms.lean` audit at that point failed to load the unrelated `Survey/LeaderElectionAgents/Goal.olean` during concurrent work; the earlier full targeted audit of the other listed theorems had exited 0.

The triangle nonvacuity witness uses the assembler's existing `Algorithm.initial : Fin k → State` to give its agents different initial states. It establishes nonvacuity of the generated model as written; it is not a uniform anonymous-agent upper bound. `knownNAlgorithm` itself initializes both agents identically.

After waiting for the concurrent build state to settle, a final `LEAN_NUM_THREADS=1 lake env lean scratch/dynamic-w2/Axioms.lean` retry exited 0, including `scheduleExtending_apply`; no nonstandard axioms or `sorryAx` appeared.


## Coverage follow-up and source audit (6 November 2026)

**Status.** `KnownNDecisionCoverage` is not proved. No legal execution of the modified program missing a node was found in the small checks below, but those checks are not an exhaustive argument for arbitrary sizes, bound slack, schedules or arbitrations. `obligation_DiLuna2020Dynamic_ring_0` and `obligation_optimal_agents_ring` remain **STATED ONLY**. The existing lower bound remains PROVED and the conditional bridges remain conditional. The generated upper claim still drops the source's `3N − 6` time bound, which must remain a qualification on any later booking.

**Formal progress.** New module `MobilityMatters/Assemble/DynamicRingDecisionCoverageProof.lean` imports `DynamicRingCoverage`. It proves:

- `opposing_arc_covers` and `distinct_long_forward_arcs_cover`: respectively, two oppositely directed arcs from one node with total length `n − 1` cover the ring, and two arcs of length `n − 2` from distinct starts in one direction cover it. `coverage_of_opposing_progress` and `coverage_of_separated_forward_progress` connect these geometry statements to actual execution paths under explicitly stated progress and path hypotheses.
- `observedBlocked_run_succ`, `observedBlocked_certifies_suffix`, `observedBlocked_suffix_same_node`, and `init_blocked_suffix_invariant`: the observed blocked counter resets or increments according to the last round, and a positive suffix is a contiguous stay at one node; if the agent is still in `init`, every completed round in that suffix leaves it on local port 0. These statements quantify over every deletion schedule and legal arbitration.
- Motion phases are absorbing (`knownN_run_motion_phase_persists`), so an agent still in `init` was always in `init` (`knownN_run_init_before`). The first request is local port 0 and is granted when uncontested (`knownN_initial_request`, `knownN_initial_uncontested_granted`).
- `snapshot_one_of_two_edges`, `same_direction_edges_distinct` and `separated_same_direction_one_moves` prove the one-round progress argument for distinct reference-positive edges; `knownN_separated_same_init_progress` iterates it. `knownN_separated_same_init_coverage` consequently proves coverage when the separated agents both retain reference-positive orientation, remain in `init`, and stay separated for at least `2(n−2)` rounds.
- `knownN_init_moveCount_arc` is the requested actual-run arc invariant for an agent that remains in `init`: its position is its start plus or minus its actual number of moves, according to private orientation. `knownN_colocated_opposite_init_coverage_of_progress` and `knownN_separated_same_init_coverage_of_progress` instantiate the geometric reductions for two corresponding cases, **conditional on both agents remaining in `init` and on the stated lower bound for their move counts**. They do not prove those hypotheses.

**Remaining case work.** For co-located opposite orientations, one must prove the needed move-count increase while an unvisited node remains and handle the moment either agent leaves `init`. For co-located agreeing orientations, one must formalize the first contention and the subsequent catch/refusal directions, including the blocked winner. For separated agreeing orientations, the no-meeting reference-positive subcase is proved under explicit `init` and separation hypotheses. The proof must establish those hypotheses for the appropriate interval and handle catches, phase changes, and the reference-negative orientation. For separated opposing orientations, one must prove the head-on blocking, crossing, and late reversal cases using the blocked suffix invariant, including bound slack. None of these missing scheduler-dependent arguments follows merely from the geometric lemmas. The paper's compact proof is guidance, not a Lean proof of these remaining facts.

**Port-switch audit.** The local journal source is `DiLuna2020Dynamic.pdf`, §2.1, pp. 4–5, and §3.1, pp. 7–9. Its Look observes whether an agent is in a node or on a port; Compute attempts the selected port if not already there; an occupied port cannot be acquired; and Move keeps access denied for that round after an attempt. Figure 1 changes from `Init` to `Bounce` and then explores in the opposite direction; Figure 4's `FComm` explicitly describes moving from a port back into a node. The source passages do **not** specify a sequencing rule for a port occupied at Look whose occupant switches away during Compute while another agent requests that old port. The engine's `eligible` reserves every port occupied at the start of the round, even if its occupant switches away. If a source implementation instead processes the release before the other request, it can allow a transition the engine forbids; if start-of-round reservation is intended, the engine matches that aspect. The text checked does not determine which interpretation is intended, so equivalence is **unresolved**, not proved. The source also describes an `Explore` state transition when a predicate fires without explicitly resolving the engine's immediate same-round execution of the new direction; that convention needs separate reconciliation when transferring a source time theorem.

**Invariant checks.** `scratch/dynamic-w2/colocated_arc_invariant.py` checked the conjecture that co-located agents have covered by `n−1` rounds with opposite orientations, or by `n` rounds with agreeing orientations. `scratch/dynamic-w2/late_catch_invariant.py` checked the conjecture that a still-uncovered late catch cannot meet an `init` agent with an overlong blocked streak. For each script, the search explored ring sizes 3–6, slack 0–2, starts up to rotation, both orientations, legal contention winners and all missing edges; it found no violation. The simulator is independent of Lean and these checks establish no theorem. The second script also checks decision coverage in those finite cases; no missing-node execution was found.

**Follow-up verification.** `LEAN_NUM_THREADS=1 lake build MobilityMatters.Assemble.DynamicRingDecisionCoverageProof` exited 0 after the final Lean changes. `LEAN_NUM_THREADS=1 lake env lean scratch/dynamic-w2/DecisionCoverageAxioms.lean` exited 0 and audited all 38 new theorems; only `propext`, `Classical.choice`, and `Quot.sound` appear, with no `sorryAx`. Both invariant-check scripts exited 0. The new module imports `DynamicRingCoverage`; it is not imported by `RingRows` because the unconditional coverage theorem has not been proved. No full library build was run.


## Final coverage attempt (10 November 2026)

### Inventory of the interrupted agent's files (taken first)

The three untracked files left by the interrupted agent were rebuilt against the current
library (the regenerated `Claims.lean` included). Each targeted build exited 0 with only linter
warnings; none of the files contains `sorry`, `admit`, `axiom` or `native_decide`.

* `MobilityMatters/Assemble/DynamicRingCounting.lean` (761 lines), engine-free counting:
  `stepsOf` with `plus_track`/`minus_track`; **G3** `apart_cover`; **G1** `same_cover`,
  `same_cover_minus`; **G2 and the Case B timing** `approach_counts`, `forward_counts`,
  `approach_geom`, `approach_cover`. Complete.
* `MobilityMatters/Assemble/DynamicRingCaseSame.lean` (946 lines): round-level engine facts
  (`kn_round`, `obs_two`, `rule_*`, `step_refused`, `step_granted_stay/move/iff_adj`,
  `opp_round`, `same_round`, `motion_tail`, `motion_tail_dir`, `tail_apart_engine`,
  `tail_apart_dir`, `observedBlocked_ge`, `opp_granted_dir`); **Case C** `caseC_round0`,
  `caseC_loser_round1`, `caseC_coverage`; **Case D** `sep_init_round`, `sep_init_upto`,
  `caseD_coverage` (D1 and D3 in the branch "no shared node before `T1`", D2 in the branch
  "first shared node `tc < T1`"). Complete, no extra hypotheses beyond the case split.
* `MobilityMatters/Assemble/DynamicRingCaseOpposite.lean` (355 lines): **Case B**
  `opp_round_no_caught`, `BInv`, `caseB_view`, `caseB_round`, `caseB_inv` (B0),
  `caseB_blocked_iff`, `caseB_decision`, `caseB_coverage`. Complete.

Missing at inventory time: only the assembly (`DynamicRingDecisionCoverageFinal.lean`).

### Result

**`knownN_decisionCoverage : KnownNDecisionCoverage` is proved unconditionally**, in the new
module `MobilityMatters/Assemble/DynamicRingDecisionCoverageFinal.lean`. The statement is the
unchanged definition of `DynamicRingCoverage.lean` (the audit file checks this by `rfl` against
the written-out quantifiers): every world (ring size `R = w.n + 3`, any starts, any private
orientations, any bound slack), every edge-deletion schedule and every legal arbitration
schedule, every node is visited by configuration `3N − 6`. No hypothesis is added and the
adversary is not restricted. The program is `knownNAlgorithm` as committed, that is with the
blocked-streak test `blocked ≥ N − 1` (the repair of 6 November), not the paper's literal
`Btime = N − 1`.

| case | Lean names | file | status |
|---|---|---|---|
| A: co-located, opposite | `knownN_colocated_opposite_coverage` (committed), covers by `R − 1 ≤ 3N − 6` | `DynamicRingOpposingProgress.lean` | proved (earlier) |
| B: separated, opposite | `caseB_inv` (B0), `caseB_round`, `caseB_blocked_iff`, `caseB_decision`, `caseB_coverage`; counting `approach_counts`, `forward_counts`, `approach_cover` | `DynamicRingCaseOpposite.lean`, `DynamicRingCounting.lean` | proved |
| C: co-located, same | `caseC_round0`, `caseC_loser_round1`, `caseC_coverage` | `DynamicRingCaseSame.lean` | proved |
| D1 + D3: separated, same, no shared node before `T1` | first branch of `caseD_coverage`, via `sep_init_upto`, `same_round`, `same_cover`/`same_cover_minus` | `DynamicRingCaseSame.lean` | proved |
| D2: separated, same, first shared node `tc < T1` | second branch of `caseD_coverage`, via `rule_init_catch`, `rule_init_caught`, `motion_tail_dir`, `tail_apart_dir` | `DynamicRingCaseSame.lean` | proved |
| assembly | `knownN_opposite_coverage` (A or B with the reference-oriented agent named `i`), `knownN_decisionCoverage`; corollaries `knownN_uniformBound` (bound `3N − 6 + 1`) and `knownN_solves`, through the committed bridges | `DynamicRingDecisionCoverageFinal.lean` | proved |

### Deviations from the design (all inside the same case structure)

* **Reduction to `a`'s port 0 = `+`.** No reflection lemma was needed. Case A and Case B take
  the agent with `reversed = false` as `i`; Cases C and D are stated for an arbitrary common
  orientation `r` (`same_cover` for `r = false`, `same_cover_minus` for `r = true`; the
  direction-parameterised `motion_tail_dir`, `tail_apart_dir`).
* **Case B.** Instead of the interval `[t0, t1)` of face-to-face rounds (B2–B4),
  `approach_counts` carries a four-way invariant on the two move counts `a`, `b` (with
  `d` the distance from `i` to `j` in direction `+`) and concludes that at `T1 = 2N − 4`
  exactly one of three things holds: the ring is already covered; both agents stayed in each
  of the last `N − 1` rounds and are face to face (`a + b + 1 = d`; then both bounce and
  `apart_cover` needs `R − 2 ≤ N − 2` further rounds); or neither stayed and
  `d ≤ a + b`, `R + d + 1 ≤ a + b + N` (then both go `forward` and `forward_counts` gives
  `a + b ≥ R + d − 1` at `T2`). The mixed outcome (one agent bounces at `T1`, the other does
  not) is shown to arise only when the ring is already covered at `T1`. No separate check of
  `R = 3` was needed; the inequalities hold uniformly.
* **Case C.** As designed. When the winner of the round-0 contention is blocked on the port,
  it is caught in round 1 and becomes `forward`; the two agents then move apart from one node
  and `R − 1` joint moves suffice (coverage by configuration `R`). When the winner moved, it
  stays out of `bounce` through configuration `R − 2` (the catch test fails because the loser
  is never on the winner's local port 0, and `R − 2 < T1`), and `R − 2` joint moves from
  adjacent nodes suffice. The design's discussion of a late bounce of the winner at `T1` is
  not needed, since coverage is reached before `T1` matters.
* **Case D.** D1 and D3 are one branch ("no shared node at any configuration `t < T1`"):
  both agents stay `init`, are never refused, and by `same_round` at least one moves per round,
  so `same_cover` gives coverage by `T1` with `2N − 4 ≥ 2(R − 2)` joint moves. In D2 the Lean
  proof does not use the visited arc of length `e`: at the first shared configuration
  `tc = t0 + 1 < T1`, the mover catches (bounces) and the stayer, blocked on its port, is caught
  (`forward`); from that one node `R − 1` joint moves cover the ring, and
  `tc + R − 1 ≤ 3N − 6` because `tc < 2N − 4`.
* No step of the design was found false in the engine; the simulators were not needed.

### Build and audit (this session)

* `LEAN_NUM_THREADS=2 lake build MobilityMatters.Assemble.DynamicRingCounting` — exit 0.
* `LEAN_NUM_THREADS=2 lake build MobilityMatters.Assemble.DynamicRingCaseSame` — exit 0.
* `LEAN_NUM_THREADS=2 lake build MobilityMatters.Assemble.DynamicRingCaseOpposite` — exit 0.
* `LEAN_NUM_THREADS=2 lake build MobilityMatters.Assemble.DynamicRingDecisionCoverageFinal` —
  exit 0 (only linter warnings in the imported files).
* `LEAN_NUM_THREADS=2 lake env lean (temporary folder)` (session scratch file, outside the repository) — exit 0. It prints the axioms
  of `knownN_decisionCoverage`, `knownN_uniformBound`, `knownN_solves`,
  `knownN_opposite_coverage`, `knownN_colocated_opposite_coverage`, `caseB_coverage`,
  `caseB_inv`, `caseB_decision`, `caseC_coverage`, `caseC_round0`, `caseD_coverage`,
  `sep_init_upto`, `approach_cover`, `approach_counts`, `forward_counts`, `apart_cover`,
  `same_cover`, `same_cover_minus`, `tail_apart_dir`, `motion_tail`, `kn_round`: only
  `propext`, `Classical.choice`, `Quot.sound` (some use fewer). No `sorryAx`.
* No full library build was run. No committed file was edited (`git status` shows only the four
  new untracked modules and this report). The new modules are not imported by
  `MobilityMatters.lean` or `RingRows.lean`; wiring and booking are left to the coordinator.

### Caveats and what remains

* The proved program uses `blocked ≥ N − 1`; with the paper's literal equality the statement
  fails (trace of 6 November, `scratch/dynamic-w2/legacy_counterexample.py`).
* The time is the engine's convention: coverage by configuration `3N − 6`, stop flag at
  configuration `3N − 6 + 1` (`knownN_uniformBound`). Matching this to the paper's round count,
  and the open port-switch audit (a port occupied at the start of a round stays reserved for the
  round), are unchanged from the earlier sections.
* `obligation_DiLuna2020Dynamic_ring_0` and `obligation_optimal_agents_ring` are not touched
  here; the generated upper claim still omits the `3N − 6` time bound, which must stay a
  qualification on any booking that uses `knownN_solves`.
