# Review of the 35 unreachable modules (12 Nov 2026)

**Scope.** `scripts/unreachable_allowlist.txt` lists 35 modules under `MobilityMatters/` that no
root import reaches. This is a read-only review of each one: what it holds, how big it is,
whether it is `sorry`-free, who cites it, whether an imported module already says the same
thing, and whether to import it or remove it. No file was edited, no build was run, and no
`git` state was touched. The only output is this file.

**How the facts below were obtained.**
* Lines are `wc -l`; "theorems" counts every `theorem`/`lemma` declaration (including
  `private`, `protected`, `noncomputable`, `partial` and `@[...]`-annotated ones) — `def`s,
  structures and instances are *not* counted; `sorry` and `native_decide` are `grep -c`
  counts. All 35 files contain **0 `sorry`, 0 `native_decide`, 0 `axiom`**.
* Reachability was recomputed by re-implementing the import walk of
  `scripts/check_reachable.py` in memory (read-only): **1027 of 1062** modules are reachable
  from `MobilityMatters` and `MobilityMatters.Representatives`, so the 35 below are exactly
  the unreachable set. I did not run the script itself.
* "Cited by" is the result of searching `proof/`, `verify/`, `site/`, `docs/`, `scripts/`,
  `data/`, `OPENCODE.md`, `agents.md` and all `.lean` files, for the module path *and* for the
  names of its theorems. Generic names (`nonvacuous`, `reset`, `solves`) were checked by hand
  and their accidental hits dropped.
* "Superseded by" names an **imported** module and, where possible, the theorem that carries
  the same statement.

## The table

| module (`MobilityMatters/…`) | lines | thms | sorry / native_decide | cited by | superseded by | rec. | reason |
|---|---|---|---|---|---|---|---|
| `Common/ExplorationBounds.lean` | 377 | 25 | 0 / 0 | `docs/formalization-next-steps-2026-10-24.md:107`; `verify/batches/formalization-2026-10-24.lean:5` and 25 `#print axioms` (l. 91–118); `scratch/lane-batch-coverage/Audit.lean:1` | none: `Common/FiniteTrace.lean` has 3 different lemmas (`card_le_of_covers_prefix`, …) and no `visited`/`movesBefore` | **IMPORT** | shared trace/coverage arithmetic (`visited`, `movers`, `movesBefore`, relabelling, potential bounds) that is unique, audited and belongs in a shared layer; nothing uses it *yet*, which is exactly why it left the build |
| `Formalization/ContractExamples.lean` | 185 | 8 | 0 / 0 | `verify/batches/claim-migration-matter-2026-10-26.lean:5`, 16–22; `verify/batches/result-contracts-2026-10-26.lean:2`; `verify/batches/periodic-runtime-2026-10-26-build.json` (build target) | none: `Formalization/Contracts.lean` is reachable (via `TeamFromInstance`) and is its dependency, not a duplicate | **IMPORT** | negative tests of the framework (a scoped claim rejects an empty class, a legacy claim fails, pointwise solvability ≠ scoped claim); they are the only guard against a future silent weakening of `Claim`/`NeedsOmega` |
| `Formalization/TimingExamples.lean` | 43 | 4 | 0 / 0 | `verify/batches/claim-migration-matter-2026-10-26.lean:2`, 31–34; `periodic-runtime-2026-10-26-build.json` | none | **IMPORT** | same role for the time measures (`worstTime` top, no uniform delay deadline); tiny, checks a measure the reports rely on |
| `Graphs/MooreTransport.lean` | 143 | 11 | 0 / 0 | `docs/formalization-batch-2-2026-10-24.md:17`; `verify/batches/formalization-2-2026-10-24.lean:5`; imported by `Variants/Rendezvous/CycleSymmetry.lean:1` (also unreachable); `scratch/lane-next100-integration/TransportAudit.lean:1` | none: no other `PortIso` in the library | **IMPORT** | port-preserving renaming transports whole `MooreAgent` runs (`step_transport`, `run_transport`, `explores_transport`); unique, and the one consumer needs it |
| `Matter/CyclicPortEquivalence.lean` | 89 | 5 | 0 / 0 | `docs/cyclic-port-equivalence-progress.md:5, 9–16, 29` | none: `Matter/CyclicPortObservation.lean` (reachable) defines `localPort` but not `boundaryEquiv`/the cardinality results | **IMPORT** | the ten cyclic labels ↔ boundary-slot bijection (`boundaryEquiv`, `expanded_boundary_equiv`, `expanded_boundary_card`); documented as a delivered component, nothing duplicates it |
| `Matter/CyclicPortMovement.lean` | 124 | 6 | 0 / 0 | `docs/matter-cyclic-program-verification-2026-10-26.md:9`; `verify/batches/matter-cyclic-movement-2026-10-26.lean:9–14`; imported by `Matter/CyclicPortProgram.lean:1` | none | **IMPORT** | post-movement local tail (`Command.postTail`, `solo_postTail`, `pair_donor_postTail`, `pair_recipient_postTail`); the amoebot program compiler's movement half |
| `Matter/CyclicPortObservationCoverage.lean` | 125 | 6 | 0 / 0 | `docs/cyclic-port-equivalence-progress.md:18, 23, 30` | none | **IMPORT** | `localPort_coverage`/`localPort_present_injective`: the numeric labels cover the boundary injectively; the statement the observation adapter promises |
| `Matter/CyclicPortProgram.lean` | 321 | 14 | 0 / 0 | `docs/matter-cyclic-program-verification-2026-10-26.md:10`; `verify/batches/matter-cyclic-movement-2026-10-26.lean:1`, 15–… (87 exports per `periodic-runtime-2026-10-26-build.json`) | none: `CyclicProgram` occurs nowhere else in `MobilityMatters/` | **IMPORT** | the cyclic-program compiler and its output contract (`compiled_participant_output`, `Execution.compiled_outputs`, `compiled_neighbour_read`); the only formalisation of an amoebot cyclic program in the repo |
| `Survey/ObliviousExploration/ExecutableRepairedWitness.lean` | 60 | 2 | 0 / 0 | `data/work-registry.json` endpoint owners (`executable_uniform`, `executable_nonvacuous`); `docs/canonical-formalization-plan.md:2255, 2290` | `GeneratedRing.correctedThree_solves` (+ `Variants/ObliviousExploration/CorrectedThree.lean` for the program) | **REMOVE** | only restates the repaired-model witness through the executable decoder; nothing imports it and the model it speaks about is superseded |
| `Survey/ObliviousExploration/RepairedRingThreshold.lean` | 148 | 8 | 0 / 0 | `data/work-registry.json` (2 endpoints: `nonvacuous`, `ten_nonvacuous`) | `GeneratedRing.correctedThree_solves` (`n ≥ 10`, `¬ 3 ∣ n`) | **REMOVE** | the "repaired" threshold is the same threshold the generated model now proves |
| `Survey/ObliviousExploration/RepairedScopedModel.lean` | 406 | 22 | 0 / 0 | `data/work-registry.json` (6 endpoints incl. `three_suffices`, `two_impossible`); `data/source-result-validation.json`; `docs/canonical-formalization-plan.md:2097–2639` | `GeneratedRing.lb_blin_exclusive` (≤ 2 impossible), `lb_blin_exclusive_small`, `correctedThree_solves` (3 suffice) | **REMOVE** | hand-built `Model` for the ring threshold; `Survey/ObliviousExploration/GeneratedRing.lean` proves the same three facts over the *generated* model, which is what the project's rules count |
| `Survey/ObliviousExploration/RepairedThreeWitness.lean` | 113 | 6 | 0 / 0 | `data/work-registry.json` (4 endpoints) | `GeneratedRing.correctedThree_solves`; `GeneratedRing.ring_met`/`exclusive_met` for non-vacuity | **REMOVE** | non-vacuity witnesses for the superseded repaired claim |
| `Survey/ObliviousExploration/RingExclusiveViews.lean` | 125 | 7 | 0 / 0 | `docs/canonical-formalization-plan.md:1877–1941`; imported by `RepairedThreeWitness.lean:3` | `Survey/ObliviousExploration/ExclusiveContracts.lean` (`SourceExclusive`, `fixedScope`); `GeneratedRing.exclusive_fails_of_dvd` | **REMOVE** | coupling of the native and source exclusive traces; its only consumers are the superseded witness files, and the exclusive obligation is now discharged over the generated model |
| `Survey/ObliviousExploration/RingAsyncMultiplicity.lean` | 134 | 7 | 0 / 0 | nowhere outside the allowlist and its two importers | `Survey/ObliviousExploration/MultiplicityBridge.lean` (reachable): `weakView`, `upgrade`, `initial_eq`, `step_eq`, `task_upgrade` | **REMOVE** | the weak→strong multiplicity simulation was re-proved in the generated pipeline; this copy has no remaining consumer |
| `Survey/ObliviousExploration/RingSafetyAdapter.lean` | 218 | 11 | 0 / 0 | `data/work-registry.json` (4 endpoints: `repaired_even_*`, `repaired_periodic_*`); `docs/canonical-formalization-plan.md:1658–2341` | `ExclusiveContracts.lean` (`SourceExclusive`); `PeriodicBridge.native_task_fails_fixed` | **REMOVE** | defines `RingSafety`/`RepairedGoal` for the superseded repaired model; `RingSafety`/`RepairedGoal` occur nowhere else |
| `Survey/ObliviousExploration/SerialAsyncScopedModel.lean` | 211 | 16 | 0 / 0 | `data/work-registry.json` (3 endpoints); `docs/canonical-formalization-plan.md:2612–2768` | `GeneratedRing` (same scoped claims over the generated model) | **REMOVE** | a `Model` for the serial-ASYNC class of the superseded pipeline |
| `Survey/ObliviousExploration/SerialBatchAdapter.lean` | 587 | 29 | 0 / 0 | `data/work-registry.json` (1 endpoint); `docs/canonical-formalization-plan.md` | `Survey/ObliviousExploration/RingAsyncBatches.lean` (`three_batches_eq_round`, `look_snapshot`, `move_saved_command`); `RingBatchWitness.three_batches_eq_round_of_look_phase` | **REMOVE** | the phase-alignment/move-core lemmas are the reachable batch engine's lemmas again; 587 lines with no consumer |
| `Survey/ObliviousExploration/RingRoundAsyncAdapter.lean` | 687 | 27 | 0 / 0 | `data/work-registry.json` (3 endpoints); `docs/canonical-formalization-plan.md:2582` | the generated async model covers the obligation via `PeriodicObliviousTermination.native_terminating_task_fails .async`; but the *source-level* serial-ASYNC impossibility it proves is not stated elsewhere | **ASK** | biggest of the cluster and the only one whose statement (paper-model ASYNC exclusive-perpetual) has no exact counterpart; the obligation is covered, the statement is not — keep only if that statement is wanted |
| `Survey/ObliviousExploration/RingAsyncImpossibilities.lean` | 62 | 3 | 0 / 0 | `data/work-registry.json` (2 endpoints) | same as above; `GeneratedRing.lb_blin_exclusive` covers the obligation | **ASK** | three corollaries of `RingRoundAsyncAdapter` (it imports it), so it shares that file's fate; docstring itself says "not a new independent impossibility result" |
| `Survey/Rendezvous.lean` | 1183 | 41 | 0 / 0 | **nothing**: no import, no report, no site page, no doc mentions it or any of its theorem names | `Survey/Rendezvous/Models.lean`, `Proofs.lean`, `LabelledTrees.lean`, `LabelledArbitrary.lean`, `RingCodeLower`, `TreeDistanceLower` (the generated models); `Papers/Dessmark2006Deterministic.lean` | **REMOVE** | the first, paper-level model of the eight rendezvous variants (`PortGraph`, `FLInstance`/`FAInstance`/`CLInstance`, `SyncMeet`/`AsyncMeet`) and its "negations" of the old `Bound.exact 0` readings; the generated models replaced it and its refutations are model-shape refutations, which the project does not count. It is also **not importable as is**: its `structure PortGraph (V : Type)` sits in `MobilityMatters.Survey.Rendezvous` and would shadow `Graphs.AgentsRound.PortGraph (V) (D)` inside `…Rendezvous.Proofs` (Lean resolves enclosing namespace prefixes first), breaking e.g. `Proofs.lean:473` `twoNodePortGraph : PortGraph (Fin 2) 1`; `Connected`, `View`, `Program`, `AState`, `IsTree` are open to the same clash |
| `Theorems/FiniteDeterministicOrbit.lean` | 132 | 6 | 0 / 0 | `docs/canonical-formalization-plan.md:740–1020` (theorem names); `data/statement-catalogue.json` (`UNREVIEWED`); imported by `Theorems/GraphAgentFiniteCoverage.lean:1` | none: `Theorems/ExplorationKnownN` supplies the `MooreAgent` model but not the orbit argument | **ASK** | correct and unique (a halting run hits its nodes before `|Configurations|`), but cited only in the session log; the decision is whether problem 4's "bounded halt" layer should be checked by the build |
| `Theorems/GraphAgentFiniteCoverage.lean` | 69 | 3 | 0 / 0 | `docs/canonical-formalization-plan.md:948–1021`; `data/statement-catalogue.json` (`UNREVIEWED`) | none | **ASK** | the cover-vs-bounded-halt equivalence built on the previous file; same question |
| `Theorems/IncreasingDFSStack.lean` | 761 | 27 | 0 / 0 | `docs/canonical-formalization-plan.md:1096, 1150, 1184, 1363`; `data/statement-catalogue.json` (`UNREVIEWED`) | none: `Survey/Exploration/TreeDiksStack.lean` is Diks's STACK-OF-PORTS (a different stack, different model, upper bound) | **ASK** | the return-port stack of Fraigniaud et al. 2005, Figure 2 — the paper behind survey problem 4 — and the only formalisation of it here, but no report cites it |
| `Theorems/TreesEveryN.lean` | 435 | 20 | 0 / 0 | `OPENCODE.md:148` (the Lemma P task); `site/library.html` (open copy of that file); `data/work-registry.json` (5 hits); `data/statement-catalogue.json` (`UNREVIEWED`) | none | **ASK** | **the module overstates itself**: its table (lines 95–101) lists `firstHit_add`, `firstHit_chain`, `forward_case`, `corridor_pumping` as "proved", and **none of the four exists** in the file; what is there (free walks `qSeq`/`dSeq`, `orbit_case`, `dSeq_periodic`, `dSeq_strand`, `level_le`/`level_ge`) is the corridor's periodicity and level bounds only. Fix the table (and decide whether to finish Lemma P) before importing; as it stands the build would publish a false status |
| `Variants/Dispersion/ArbitrarySweep.lean` | 381 | 34 | 0 / 0 | `docs/formalization-batch-2-2026-10-24.md:14`; `site/progress.html` (row, badge `not in root imports`); `verify/batches/formalization-2-2026-10-24.lean:2`; `data/work-registry.json` (5); `scratch/lane-next100-dispersion/audit.lean:1` | none: `Papers/Augustine2018Tradeoffs.lean` says its own Algorithm 1 "is not the paper's" and Theorem 3 is not proved | **IMPORT** | arbitrary-start settlement with permanently visible settled flags, exact termination in `n·k`; the only run of that rule outside its own module |
| `Variants/Dispersion/RootedSweep.lean` | 314 | 27 | 0 / 0 | `docs/formalization-next-steps-2026-10-24.md:105`; site row; `verify/batches/formalization-2026-10-24.lean:3`; work-registry (5); `scratch/lane-batch-rooted-dispersion/AuditAll.lean:1` | none (as above) | **IMPORT** | the rooted settlement rule and its exact run `run_exact`; `Variants/Dispersion/Ring.lean:30` prints "Path-Ring-Tree-LogN … STATED ONLY; its full sweep and time proof are absent", and this is the closest thing the repo has |
| `Variants/Exploration/CycleControl.lean` | 331 | 23 | 0 / 0 | `docs/formalization-next-steps-2026-10-24.md:106`; site row; `verify/batches/formalization-2026-10-24.lean:4`; work-registry (5); `scratch/lane-batch-cycle-control/Audit.lean:1` | partial: `Survey/Exploration/StopImpossible.lean` proves the same finite-prefix obstruction over the generated model (`graphAgentRun_eq_uRun`) | **IMPORT** | carries the explicit-size obstruction and the exact clockwise runs (`clockwise_first_halt_time`, `terminating_cycle_needs_n_sub_moves`), which `StopImpossible.lean` does not; overlap is only in the common obstruction |
| `Variants/Exploration/PathSweep.lean` | 363 | 27 | 0 / 0 | `docs/formalization-batch-2-2026-10-24.md:16`; site row; `verify/batches/formalization-2-2026-10-24.lean:4`; work-registry (5); `scratch/lane-next100-path/Audit.lean:1` | none | **IMPORT** | a four-state constant-memory explorer for canonically port-labelled paths, from every start, with stop; a project construction (it says so) but complete and unique |
| `Variants/Exploration/Stop.lean` | 111 | 4 | 0 / 0 | only `scratch/luna-formalization-2026-10-24/Axioms.lean:2`; no report, site or doc | `Survey/Exploration/StopImpossible.lean` (imported, 516 lines, same Dieudonné–Pelc impossibility over `axes_stop`) | **REMOVE** | superseded by the generated-model proof of the same survey obligation, which is the file currently being worked on; `cycle_witness` is the only extra |
| `Variants/Gathering/MidpointLimits.lean` | 472 | 37 | 0 / 0 | `docs/formalization-batch-2-2026-10-24.md:15`; site row; `verify/batches/formalization-2-2026-10-24.lean:3`; work-registry (5); `scratch/lane-next100-midpoint/Audit.lean:1` | none: `Plane/LCM.lean` defines `midpoint` but proves no convergence | **IMPORT** | real convergence of the midpoint run under arbitrary schedules (Cauchy, limit, geometric error, limit inside the initial segment); the imported `Theorems/RendezvousSSync` only proves that *no* algorithm gathers under SSYNC, which is a different statement |
| `Variants/Gathering/MidpointSchedules.lean` | 352 | 25 | 0 / 0 | `docs/formalization-next-steps-2026-10-24.md:104`; site row; `verify/batches/formalization-2026-10-24.lean:2`; work-registry (5); two scratch audits | none | **IMPORT** | the activation-product formula and "finite gathering iff a both-active round occurs"; the algebra the previous file builds on |
| `Variants/Gathering/TwoSsync.lean` | 187 | 10 | 0 / 0 | `verify/variants.md:770` ("module: … (not yet)"); `docs/formalization-next-steps-2026-10-24.md:14`; site row; work-registry (5); `scratch/luna-formalization-2026-10-24/Axioms.lean:3` | none: `Survey/Gathering/Proofs.lean` only proves `two_ssync_goal_met` (non-vacuity), not the midpoint analysis | **IMPORT** | the variant module for `gathering/two-ssync`: midpoint gathers in one FSYNC round, alternating singleton activations never gather; consistent with the imported `no_gathering_ssync` |
| `Variants/ObliviousExploration/CorrectedThreeExecutable.lean` | 130 | 7 | 0 / 0 | `docs/canonical-formalization-plan.md:2183–2217`; its only importer is `ExecutableRepairedWitness.lean:2` | `Variants/ObliviousExploration/CorrectedThree.lean` (reachable): `compute`, `program` | **REMOVE** | an executable copy of the same decoder (`compute_eq`, `program_eq` are definitional equalities) whose only consumer is itself superseded |
| `Variants/ObliviousExploration/CorrectedThreeViewOrder.lean` | 399 | 25 | 0 / 0 | `docs/canonical-formalization-plan.md:2682, 2779` (task-owned, targeted checked); site row; `data/statement-catalogue.json`; `data/source-result-validation.json` | none: `CorrectedThree.lean` has `maximalRule`/`orientedRule` but no reading-order or guard-precedence lemma | **IMPORT** | the lexicographic reading order, the look-flip, and the RC1/RC3/RC4/RC5 guard implications for the corrected-three program that *is* in the library; extends the reachable `CorrectedThree` namespace and is cited as ownership evidence |
| `Variants/Rendezvous/CycleSymmetry.lean` | 191 | 15 | 0 / 0 | `docs/formalization-batch-2-2026-10-24.md:17`; site row; `verify/batches/formalization-2-2026-10-24.lean:6`; work-registry (5); `scratch/lane-next100-integration/TransportAudit.lean:2` | none | **IMPORT** | identical agents on an oriented cycle never meet (rotation invariance of the run) plus a worker/walker witness with exactly one meeting; unique, and it is the module that justifies importing `Graphs.MooreTransport` |

## The three lists

### IMPORT (17)

1. `MobilityMatters/Common/ExplorationBounds.lean`
2. `MobilityMatters/Formalization/ContractExamples.lean`
3. `MobilityMatters/Formalization/TimingExamples.lean`
4. `MobilityMatters/Graphs/MooreTransport.lean`
5. `MobilityMatters/Matter/CyclicPortEquivalence.lean`
6. `MobilityMatters/Matter/CyclicPortMovement.lean`
7. `MobilityMatters/Matter/CyclicPortObservationCoverage.lean`
8. `MobilityMatters/Matter/CyclicPortProgram.lean`
9. `MobilityMatters/Variants/Dispersion/ArbitrarySweep.lean`
10. `MobilityMatters/Variants/Dispersion/RootedSweep.lean`
11. `MobilityMatters/Variants/Exploration/CycleControl.lean`
12. `MobilityMatters/Variants/Exploration/PathSweep.lean`
13. `MobilityMatters/Variants/Gathering/MidpointLimits.lean`
14. `MobilityMatters/Variants/Gathering/MidpointSchedules.lean`
15. `MobilityMatters/Variants/Gathering/TwoSsync.lean`
16. `MobilityMatters/Variants/ObliviousExploration/CorrectedThreeViewOrder.lean`
17. `MobilityMatters/Variants/Rendezvous/CycleSymmetry.lean`

(Import the leaves too, not only the head: `CyclicPortProgram` reaches `CyclicPortMovement`, and
`CycleSymmetry` reaches `Graphs.MooreTransport`, but `CyclicPortEquivalence`,
`CyclicPortObservationCoverage` and nothing else would remain unreachable if only the head were
added.)

### REMOVE (12)

1. `MobilityMatters/Survey/ObliviousExploration/ExecutableRepairedWitness.lean`
2. `MobilityMatters/Survey/ObliviousExploration/RepairedRingThreshold.lean`
3. `MobilityMatters/Survey/ObliviousExploration/RepairedScopedModel.lean`
4. `MobilityMatters/Survey/ObliviousExploration/RepairedThreeWitness.lean`
5. `MobilityMatters/Survey/ObliviousExploration/RingAsyncMultiplicity.lean`
6. `MobilityMatters/Survey/ObliviousExploration/RingExclusiveViews.lean`
7. `MobilityMatters/Survey/ObliviousExploration/RingSafetyAdapter.lean`
8. `MobilityMatters/Survey/ObliviousExploration/SerialAsyncScopedModel.lean`
9. `MobilityMatters/Survey/ObliviousExploration/SerialBatchAdapter.lean`
10. `MobilityMatters/Survey/Rendezvous.lean`
11. `MobilityMatters/Variants/Exploration/Stop.lean`
12. `MobilityMatters/Variants/ObliviousExploration/CorrectedThreeExecutable.lean`

Removing 1–9 is safe as a block (they import only each other and reachable modules), but
`data/work-registry.json` still names **24 theorems in them as `result_ownership`
endpoint owners** (e.g. `RepairedScopedModel.three_suffices` →
`corrected-three-batch-formal-model`, `RingSafetyAdapter.repaired_even_counterexample` →
`ring-even-team-exclusive-perpetual-formal-model`). Those rows must be repointed to
`Survey/ObliviousExploration/GeneratedRing.lean` (`lb_blin_exclusive`,
`lb_blin_exclusive_small`, `correctedThree_solves`, `correctedThree_fair_round`,
`exclusive_met`) and `MultiplicityBridge.lean` before the files go, or the registry will
name declarations that no longer exist. No `scratch/` lane imports any of 1–9, 11 or 12.

### ASK (6)

1. `MobilityMatters/Survey/ObliviousExploration/RingRoundAsyncAdapter.lean`
2. `MobilityMatters/Survey/ObliviousExploration/RingAsyncImpossibilities.lean`
3. `MobilityMatters/Theorems/FiniteDeterministicOrbit.lean`
4. `MobilityMatters/Theorems/GraphAgentFiniteCoverage.lean`
5. `MobilityMatters/Theorems/IncreasingDFSStack.lean`
6. `MobilityMatters/Theorems/TreesEveryN.lean`

Decisions needed: (1)–(2) keep the *source-level* serial-ASYNC exclusive-perpetual
impossibility, or let the generated model's version stand alone? (3)–(5) should the
"bounded halt" and Fraigniaud-2005 layers be checked by the build even though no report cites
them? (6) `TreesEveryN` must first have its status table corrected — three of the four names
it calls proved do not exist.

## What I could not check

I did not build, elaborate or `#check` anything (no `lake build` was allowed and I did not run
`lake env lean`), so every "it compiles" statement is inherited from the allowlist's per-file
benchmark of 12 Nov 2026 and from the October audit batches; and I did not verify that the
17 import recommendations would *compile* in the root — in particular `Survey/Rendezvous.lean`
is the one file where I expect a real obstacle (its `PortGraph`/`Connected`/`View`/`Program`
would shadow `Graphs.AgentsRound`'s names inside the `MobilityMatters.Survey.Rendezvous.*`
namespaces, by Lean's enclosing-prefix resolution rule; I read this off the sources and did not
test it). Supersession was judged from statement names, docstrings and the identity of the
models, not by diffing proof texts: a theorem in `GeneratedRing` may be proved very differently
from the `Repaired*` theorem it replaces, and I checked only that the *statement* matches
(threshold `n ≥ 10`, `¬ 3 ∣ n`; `≤ 2` impossible; weak→strong upgrade). I did not audit the
freshness of the `#print axioms` logs quoted (`verify/batches/*.log` are from 24–26 Oct 2026),
did not read `scripts/build_work_registry.py` or the ownership/evidence machinery, did not
inspect `scratch/` beyond the import edges listed, and did not re-run
`scripts/check_reachable.py` (I reproduced its import walk in memory and got the same 35). One
substantive defect was found by reading rather than by a tool: `Theorems/TreesEveryN.lean`'s
correspondence table overstates what the file proves.
