# Rendezvous

**Update — 27 Nov 2026.** Rows 12–14 have bounded-label sibling proofs. Their canonical
obligations and the two-agent characterization in row 15 are STATED ONLY.

**Update — 6 Nov 2026 (night):** the program `rwProgram` discharges rows 1, 2, 3 and 7
and establishes bounded-label sibling results for rows 12–14
(`MobilityMatters/Survey/Rendezvous/LabelledArbitrary.lean`: the agent labelled `0` waits, the
other runs an enumerating walk with backtracking kept in its register and stops at the first
meeting); all carry qualifiers.  See the last section.

**Status (5 Nov 2026): the goal of the family and its measures are formalised and
the model of every variant but `node-labels-paths` is assembled
(`MobilityMatters/Survey/Rendezvous/Models.lean`).  Five obligations are discharged over the
**generated** models, all by the same two-agent program `wfmProgram` (the agent labelled `0`
waits, the other runs CHOOSE-NEXT), all with the time bound lost by the generator and the
labels fixed to `{0, 1}` by the model:
row 5 ([Dessmark2006Deterministic] Theorem 2.2, labelled trees; `LabelledTrees.lean`),
row 6 ([Dessmark2006Deterministic] Theorem 3.1, labelled rings, simultaneous start;
`LabelledRingsTrees.lean`, **PROVED**, the CHOOSE-NEXT walk passes through every node of a
connected graph of maximum degree two) and rows 16-18 ([Bhagat2024Deterministic], labelled
infinite trees, both starts; `LabelledRingsTrees.lean`, **PROVED (SUB-FAMILY: FINITE TREES)**:
the model has no infinite graph).  The paper's Extend-Labels is still proved on `K₂` in the
paper's model (Theorem 2.1), and the text-only `Ω(log λ)` bound (Theorem 2.3, two-node graph)
is proved in the paper's model.  The other rows are `STATED ONLY` or `PENDING model`; why
each one is, and what would change it, is in "The rows that stay open (5 Nov 2026)" below.
The seven open questions are placeholders.**

The survey's family `rendezvous` has 11 variants (10 with a model), 27 obligations (22 until the label and distance bounds of 10 Nov 2026) and 7
open questions (since the survey's version of 2 Nov 2026).  Its goal is the same in every variant -- *the two agents meet* -- and
what changes is the environment, so the goal has two readings and the measures
are the same everywhere.  All of it is in
`MobilityMatters/Survey/Rendezvous/Goal.lean`:

| what | the Lean component |
|---|---|
| the goal, read at a node (the six synchronous variants) | `Survey.Rendezvous.MeetAtNode`, the spec predicate `Specs.Meet` (`-- problem: rendezvous`) |
| the goal, read inside an edge (the two asynchronous variants) | `Survey.Rendezvous.CrossInEdge` |
| the goal of the family | `Survey.Rendezvous.Meet` |
| the goal with detection | `Survey.Rendezvous.MeetDetected` |
| the time measure | `Survey.Rendezvous.MeetTime`, `Survey.Rendezvous.MeetingTime`, both on `Goals.FirstTime` |
| the memory measure | `Common.bits` (as `Survey.Rendezvous.MemoryBits`), with `Problems.LogMemory` for the shape of a bound |
| the `start` axis | `Survey.Rendezvous.simultaneousSchedule`, `Survey.Rendezvous.delayedSchedule` |
| the run of the Look–Compute–Move engine | `Survey.Rendezvous.positions` on `Common.Execution`; the system of the agents is `Graphs.AgentsRound.agentSystem` |

What is proved there: the two readings are comparable (`MeetAtNode → Meet`, and
they coincide when the model forbids crossings), the two values of the `start`
axis are the schedules `simultaneousSchedule` and `delayedSchedule 0`, the
delayed schedule is a legal (fair) schedule, the three toy executions of the file
are legal runs of two agents on a graph (`Specs.MovesAlongEdges`), and -- the
sanity check -- each goal is satisfiable on a trivial instance and is not
trivially true.

## The obligations

One row per obligation of `MobilityMatters.Formalization.Claims.rendezvous`.

**Statuses.**

* **STATED ONLY** -- the obligation is recorded in `Claims` and posed over the
  model of its variant (`model_<variant>`), but nothing is settled about the
  survey's claim: the goal it speaks about is settled in `Goal.lean`, the
  obligation itself is not discharged.  The survey's own words are in the
  docstring of the obligation.  For an **open question**, the status is the status
  of the *question*, not of the generated placeholder (`True`): the model settles
  the *reading* of the question in the negative, but for a reason that has nothing
  to do with it (see the paragraph below), so the question itself is not answered.
* **PROVED (VACUOUS)** -- the obligation is discharged in the model of its
  variant, but the discharge is **vacuous**: the hypothesis of the bound (that
  the algorithm meets the goal in every instance it admits) is unsatisfiable, so
  the discharge says nothing about the measure.  A vacuous discharge is a
  statement about the *shape* of the model, and the coordinator does not want
  them: no row of this family is marked `PROVED (VACUOUS)`.
* **PENDING model** -- there is **no model** for the variant.  No row of this
  family carries this status: the eight models exist.  What the models still lack
  -- the label length `lambda`, the path weight `W`, the view of a node, the bridge
  from an asynchronous schedule to a run -- is listed in the table "What each model
  still needs" below; those are *parameters* and *bridges*, not models.
* **PROVED** -- the generated obligation is proved, over the model of its variant.
* **PROVED (WEAKENED)** -- the generated obligation is proved, and the generated
  statement is **weaker** than the survey's claim: `Claims.lean` could not read
  the bound off (it says so in the docstring of the obligation), so the
  obligation leaves the measure unconstrained.  The docstring of the theorem
  says what is lost.
* **PROVED (SUB-FAMILY: …)** -- the generated obligation is discharged, **not
  vacuously**, in a model of the variant built on the **paper's** model whose instances
  are only the named sub-family (here: the two-node graph `K₂`).  It is weaker than
  `PROVED`; the word is the one of `verify/survey/oblivious-exploration.md` §1.2.
* **PROVED (PAPER MODEL, text-only bound)** -- the survey's bound is recorded by the
  generator as **text only** (no proposition: it mentions a quantity, here the label
  length `λ`, that the model's interface does not have); the paper's theorem is proved in
  the paper's own model and re-exported in `Proofs.lean`.  It is not a discharge of a
  generated obligation.
* **REFUTED IN THE MODEL** -- the generated obligation is **false** in the model
  of its variant, and the file proves its negation (`refuted_obligation_...`).
  This is a fact about the *model*, not about the survey; see the paragraph
  below the table.

The rows marked `REFUTED IN THE MODEL` are **not** results about the survey: the
`Claim`-shaped obligations are indeed false in the model of their variant, but a
refutation that comes from the *shape* of the model is not a result about the
survey, and the file says so in the docstring of every theorem.  The status records
that the generated obligation is settled (its negation is proved), not that the
survey's claim is.  Such rows are **not counted as proved or refuted**: the tracker
of `site/build_progress.py` does not count them at all.

| # | obligation (Lean name) | variant | the survey's claim | what the Lean proposition states | status |
|---|---|---|---|---|---|
| 1 | `obligation_Dessmark2006Deterministic_labelled_0` | `labelled` | [Dessmark2006Deterministic], Thm 4.3: time `O(n⁵√(τ log λ) log n + n¹⁰ log²n log λ)` | `ClaimT`, time `O(n¹⁰ log² n log λ)` for every start delay (restated 27 Dec 2026; the source's second term alone, so stronger than the source) | PROVED (`StartupRows.obligation_Dessmark2006Deterministic_labelled_0`) — 27 Dec 2026, from the theorem of hub task 7305 (accepted 26 Dec 2026) for [Pattanayak2026Rendezvous] Theorem 1.3, whose bound `O(n⁴ log n + n² log λ)` is smaller. Bound to `LabelledStartup.model_labelled_startup` (an agent appears only at its start round, [Dessmark2006Deterministic] §1.1). Caveat: by a variant of the algorithm of [Pattanayak2026Rendezvous]; the algorithm of [Dessmark2006Deterministic] itself is not formalised, and the tables exist by `Classical.choose`. Earlier (row without a time): the time bound was lost (restricted: a dormant agent can be met (the delayed-start sources create agents at startup)) — 13 Nov 2026: the delay qualifier is lifted — `DelayRows.obligation_Dessmark2006Deterministic_labelled_0_finite_time` (renamed 27 Dec 2026) (`Survey/Rendezvous/DelayRowsLabelled.lean`) proves the row as generated in the model with an adversarial start delay (phases of equal-length segments, one per label symbol, a full enumerating walk inside the other agent's waiting segment; the register is bounded over every delayed run); the remaining qualifier is the lost time bound. Earlier note: since 12 Nov 2026 (defect queue item 31) the generated model is `Assemble.GraphAgentsDelay.assemble` (`sync` timing with `start = delay`: each agent has an adversarial wake-up round, `IsDelayedFSync`, a dormant agent stays at its start and can be met, time counted from the later start); the label-bit program `lbProgram` needs its blocks aligned, which a start delay breaks, so the proof is now `LabelledArbitrary.LabelBits.obligation_Dessmark2006Deterministic_labelled_0_sync_only`, the same statement over the synchronous model with simultaneous starts (`arbModel`, `Assemble.GraphAgentsArbitraryLabels.assemble axes_labelled familyGoal`), which is weaker than the generated one. Missing for the row as generated: a delay-robust algorithm on every graph (the source's Theorem 4.3 procedure). Before (6 Nov–12 Nov 2026): PROVED (GENERATOR LOST THE TIME BOUND), over the model without delays. Earlier history: (6 Nov 2026) `LabelledArbitrary.LabelBits.obligation_Dessmark2006Deterministic_labelled_0` (renamed `…_sync_only` on 12 Nov 2026) over the generated model, then without delays, `model_labelled`, whose labels are **arbitrary distinct positive naturals** (`Assemble.GraphAgentsArbitraryLabels`), by `lbProgram`: blocks `m` of length `2|portList (unpair m).1| + 1` (graph-independent, so aligned under FSYNC); in block `m` an agent walks the list (forward, then back along the stack) if bit `(unpair m).2` of its label is set, else waits; it stops for good on seeing the other agent. Distinct labels differ at a bit `j`; in block `pair (encode ℓ) j`, with `ℓ` leading from the walker's start to the waiter's, they meet (`solo_meet`, `run_eq`); register bounded (`lb_solves`), time uniformly bounded (`lb_timeBounded`). The label qualifier is gone. Earlier (bounded-label submodel, `rwProgram`/`wfmProgram`, kept as facts about `model_labelled_bounded_labels`): — 6 Nov 2026: `LabelledArbitrary.obligation_Dessmark2006Deterministic_labelled_0_generated` over the generated bounded-label model `model_labelled_bounded_labels` (every connected finite graph, the adversary's starts and labels, FSYNC, budget 0). Algorithm `rwProgram` (two agents, one state, one data value, a **register**): the agent labelled `0` waits; the other stops for good once it sees another agent at its node (the view's count) and otherwise runs the **enumerating walk** `wStep` -- in phase `k` it follows the `k`-th list of naturals (`Denumerable (List ℕ)`), reading `p` as the port `p mod deg`, stacks the arrival ports and walks back to its start; every port list is some phase's, so the walk passes through every node of a connected graph (`wStep_reaches`). Register bounded on every admitted instance (`RegBoundedOn`): before the meeting the walker's state is an iterate `wStep^[j]`, `j ≤ K` (an iterate on the waiter's node, `walker_bounded`), after it nothing changes. Not vacuous: `rw_admits_twoPath_labelled` (two-node path, agents apart: admitted, solved, time uniformly bounded; `rw_timeBounded` gives the bound `K` under FSYNC when both agents are good). Qualifiers: the generator dropped the time bound; `λ = 2` is a constant of the model; the walk is exponential in `n`, not the paper's polynomial algorithm; rows 1-3 are the same proposition |
| 2 | `obligation_Kowalski2008Meet_labelled_1` | `labelled` | [Kowalski2008Meet] Cor. 4.1: time `O(log³λ + n¹⁵ log¹²n)`, `λ` the smaller label | `Claim M finite finite finite (Bound.bigO ((⌊log₂ λ⌋ + 1)³ + n¹⁵ · ⌊log₂ n⌋¹²))` — since 10 Nov 2026 (`log λ` is read as the length of `λ`) | PROVED (`LabelledKowalski.obligation_Kowalski2008Meet_labelled_1`) — hub task 2136, accepted 2 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 10 Nov 2026 (was PROVED (GENERATOR LOST THE TIME BOUND), 6 Nov 2026): the statement now carries the source's time bound, which the label-bit program `lbProgram` does not meet (informally `Ω(log² λ)` rounds already on `K₂`; see "Label and distance bounds — 10 November 2026"). The former proofs are kept as the weaker claims without a time bound: `LabelBits.obligation_Kowalski2008Meet_labelled_1_finite_time` (over `model_labelled`) and `LabelledArbitrary.obligation_Kowalski2008Meet_labelled_1_generated_finite_time` (bounded-label submodel). Missing: Kowalski–Malinowski's protocol (recursive cover walks with backtracking, found by exhaustive local search) and its time analysis in the engine. — proof submitted 02 Dec 2026 (hub task 907: `Survey.Rendezvous.Rows.LabelledKowalski.obligation_Kowalski2008Meet_labelled_1` (subtask #2136), `MobilityMatters/Survey/Rendezvous/Rows/LabelledKowalski.lean`, qualifier restricted: a dormant agent can be met (#310 M1); independent automated review ok; coordinator acceptance pending) |
| 3 | `obligation_TaShma2014Deterministic_labelled_2` | `labelled` | [TaShma2014Deterministic] Thm 2.3: time `Õ(n⁵ ℓ)`, `ℓ` the length of the shorter label (`log λ`) | `∃ p, Claim M finite finite finite (Bound.bigO (n⁵ · (⌊log₂ λ⌋ + 1) · (⌊log₂ n⌋ + 1)^p))` — since 10 Nov 2026 (the soft-O is an existential exponent) | PROVED (`LabelledTaShma.obligation_TaShma2014Deterministic_labelled_2`) — hub task 2137, accepted 2 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 10 Nov 2026 (was PROVED (GENERATOR LOST THE TIME BOUND), 6 Nov 2026): as row 2; kept as `LabelBits.obligation_TaShma2014Deterministic_labelled_2_finite_time` and `LabelledArbitrary.obligation_TaShma2014Deterministic_labelled_2_generated_finite_time`. Missing: universal traversal sequences of length `Õ(n⁵)` and Ta-Shma–Zwick's block schedule with its analysis. |
| 4 | `obligation_lb_Dessmark2006Deterministic_labelled_2` | `labelled` | [Dessmark2006Deterministic], Thm 4.4: time `Ω(n²)` (bottleneck: exploration) | `NeedsOmega M (fun alg w => M.time alg w) (fun w => (M.size w)^2)` | PROVED (`RowsLabelled.obligation_lb_Dessmark2006Deterministic_labelled_2`) — exact bound statement; caveat: sizes n = 4q for the quartic bound; edge traversals and diameter not formalised — hub task 6150, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — 6 Nov 2026: **non-vacuity witness over the arbitrary-label model** (`LabelledArbitrary.LabelBits.lb_Dessmark2006Deterministic_labelled_0_solver`, fix queue item 10; also the bounded-label one (`LabelledArbitrary.lb_Dessmark2006Deterministic_labelled_0_solver`: `rwAlgoOf axes_labelled` admits an instance and solves every admitted one), a proof of the bound would count; the `Ω(n²)` bound itself (Theorem 4.4, two cliques with swapped edges) is not proved. **Fixed 6 Nov 2026**: the generated rendezvous axes now use `faults = none`, so `GoodCountOk` requires both agents to be good; the former one-good-agent shape argument no longer applies. **12 Nov 2026 (defect 31):** the generated model now has start delays; the label-bit witness `LabelBits.lb_Dessmark2006Deterministic_labelled_0_solver` is over the synchronous model with simultaneous starts, so the row has no non-vacuity witness in the generated model any more; status unchanged. |
| 5 | `obligation_Dessmark2006Deterministic_labelled_trees_0` | `labelled-trees` | [Dessmark2006Deterministic] Thm 2.2: time `O(n + log λ)` | `ClaimT M finite finite finite (Bound.bigO (n + ⌊log₂ λ⌋ + 1))` (read on the admitted instances since 12 Nov 2026, defect queue item 30) | PROVED (`StartupRows.obligation_Dessmark2006Deterministic_labelled_trees_0`) — hub task 7305, accepted 26 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; accepting commit 2d4373e19): bound to `LabelledTreesStartup.model_labelled_trees_startup` (an agent appears only at its start round: before it, it is not seen and not met), so the restriction 'a dormant agent can be met' is gone. Earlier: proved (restricted: a dormant agent can be met (the delayed-start sources create agents at startup)) — 12 Nov 2026: since 12 Nov 2026 (defect queue item 31) the generated model is `Assemble.GraphAgentsDelay.assemble` (`sync` timing with `start = delay`: each agent has an adversarial wake-up round, `IsDelayedFSync`, a dormant agent stays at its start and can be met, time counted from the later start). `TreeUpper.obligation_Dessmark2006Deterministic_labelled_trees_0` (`Survey/Rendezvous/TreeUpper.lean`), exactly as generated, **with the start delay**: one program (`tProgram`: two agents, one state, a register holding the state `TS`) on every admitted tree and every delay, time from the later start at most `4 (n + ⌊log₂ λ⌋ + 1)` (`t_time_le`, `t_timeBound`), register bounded over every delayed run (each agent takes at most `kmax` own rounds whatever the delay, `kmaxW`). The algorithm is the source's Rendezvous-in-Trees: depth-first tour by the basic walk with a stack (`stk_spec`, `tourLen_eq`, `detect`), the centre from the recorded addresses (`dist_addr`, `plan_spec`, `centre_adj`, `centre_two`), the walk to it, and on a central edge the source's **Extend-Labels** (`ext`: `1 0` then the label's bits doubled, repeated; for every offset the sequences of two distinct labels differ within `2 size(min λ) + 4` steps, `ext_differ`). Meeting (`t_meets`): if the delay is at least the tour length, the earlier agent's tour passes the dormant agent's start; otherwise the crossing parity (`parQ`, `parQ_step`, `parQ_flip`, `solo_meet_delay`) up to the first differing symbol. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Before: PROVED (WEAKENED) — 12 Nov 2026 (simultaneous start only, label phase in lockstep; the model then had no delay); before that PROVED (SUB-FAMILY: K₂), `Proofs.labelled_trees_dessmark_k2` (paper model). |
| 6 | `obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0` | `labelled-rings-simultaneous` | [Dessmark2006Deterministic] Thm 3.1: time `O(d log λ)`, `d` the initial distance | `ClaimT M Bound.finite finite finite (Bound.bigO (d · (⌊log₂ λ⌋ + 1)))`, `d = M.startDistance` — since 12 Nov 2026 read on the admitted instances (`scripts/formalize.py`, `CLAIM_ADMITTED_FAMILIES`; before: `Claim`, whose time bound is read on every two-agent port graph of the engine, e.g. a degree-0 graph whose ports walk round a long cycle, where `startDistance = 0`) | **PROVED — 12 Nov 2026**: `RingUpper.obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0` (`Survey/Rendezvous/RingUpper.lean`): one program (`rProgram`: two agents, one state, a register holding `pair t plusPort`) on every admitted ring, time at most `192 · d · (⌊log₂ λ⌋ + 1)` (`r_time_le`), register bounded on every instance. The algorithm is the source's §3.1 with its two schedules in fixed-length halves of each stage (half A: *Different-Length-Labels*, one excursion of radius `2^{s−κ}`; half B: *Similar-Length-Labels*, `2^κ` blocks of radius `2^{s+1−κ}` read off the label's bits; class `κ ℓ = size (size ℓ)`) instead of the source's time slices; the meeting window (`window`), the line view of a degree-2 port graph (`Φ`, `walk_Φ`), the solo runs (`solo_iter`, `r_run_eq`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Before: STATED ONLY — 10 Nov 2026 (was PROVED (GENERATOR LOST THE TIME BOUND), 6 Nov 2026). |
| 7 | `obligation_Pattanayak2024Treasure_infinite_degrees_0` | `infinite-degrees` | [Pattanayak2024Treasure], Thm 3.1: time `O((W log L)³)` | `Claim M Bound.finite Bound.finite Bound.finite Bound.finite` | **PROVED (SUB-FAMILY: FINITE GRAPHS; GENERATOR LOST THE TIME BOUND)** (restricted: a dormant agent can be met (the delayed-start sources create agents at startup)) — 13 Nov 2026: **13 Nov 2026: the delay qualifier is lifted** — `DelayRows.obligation_Pattanayak2024Treasure_infinite_degrees_0` (`Survey/Rendezvous/DelayRowsInfiniteDegrees.lean`) proves the row as generated in the model with an adversarial start delay (phases of equal-length segments, one per label symbol, a full enumerating walk inside the other agent's waiting segment; the register is bounded over every delayed run); the remaining qualifiers are the finite graphs and the lost time bound. Earlier note: since 12 Nov 2026 (defect queue item 31) the generated model is `Assemble.GraphAgentsDelay.assemble` (`sync` timing with `start = delay`: each agent has an adversarial wake-up round, `IsDelayedFSync`, a dormant agent stays at its start and can be met, time counted from the later start); the proof is now `LabelledArbitrary.LabelBits.obligation_Pattanayak2024Treasure_infinite_degrees_0_sync_only` over the synchronous model with simultaneous starts (as row 1). Before (6 Nov–12 Nov 2026): PROVED (SUB-FAMILY: FINITE GRAPHS; GENERATOR LOST THE TIME BOUND). Earlier history: (6 Nov 2026) `LabelledArbitrary.LabelBits.obligation_Pattanayak2024Treasure_infinite_degrees_0` (renamed `…_sync_only` on 12 Nov 2026) over the generated model, then without delays, `model_infinite_degrees`, whose labels are **arbitrary distinct positive naturals** (`Assemble.GraphAgentsArbitraryLabels`), by `lbProgram`: blocks `m` of length `2|portList (unpair m).1| + 1` (graph-independent, so aligned under FSYNC); in block `m` an agent walks the list (forward, then back along the stack) if bit `(unpair m).2` of its label is set, else waits; it stops for good on seeing the other agent. Distinct labels differ at a bit `j`; in block `pair (encode ℓ) j`, with `ℓ` leading from the walker's start to the waiter's, they meet (`solo_meet`, `run_eq`); register bounded (`lb_solves`), time uniformly bounded (`lb_timeBounded`). The label qualifier is gone. Earlier (bounded-label submodel, `rwProgram`/`wfmProgram`, kept as facts about `model_infinite_degrees_bounded_labels`): — 6 Nov 2026: `LabelledArbitrary.obligation_Pattanayak2024Treasure_infinite_degrees_0_generated`, over the generated bounded-label model `model_infinite_degrees_bounded_labels`, by the program of row 1 (`rw_solves_infinite_degrees`). The generated instances are finite (`GraphAgentInstance.n`), so the admitted instances are the finite connected graphs; on a graph with a node of infinite degree the enumerating walk (ports read mod the degree) is not defined. Not vacuous: `rw_admits_twoPath_infinite_degrees` **10 Nov 2026:** the bound stays unstated by review (`RENDEZVOUS_LABEL_NOT_STATED`): it is in the weight `W` of a path, which the model does not have; status unchanged. |
| 8 | `obligation_Czyzowicz2012Forget_anonymous_0` | `anonymous` | [Czyzowicz2012Forget]: memory `O(log n)` | `Claim M Bound.finite Bound.finite (Bound.bigO (fun w => Nat.log2 (M.size w))) Bound.finite` | PROVED (`AnonymousLogSpace.obligation_Czyzowicz2012Forget_anonymous_0`) (REVIEWED MODEL: `model_anonymous_nonsym`) — hub task 6709, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). The universal exploration sequences are a fixed table of the program; their log-space computability is NOT FORMALISED. A dormant agent can be met. Earlier: STATED ONLY — 23 Dec 2026 (ruling of 8 Dec 2026 on hub task 105, Q1): the credited statement `…_at_model` is read on `model_anonymous_nonsym` (nonsymmetric starts, [Czyzowicz2012Forget] p.3; every delay). At `model_anonymous`, which admits symmetric starts, the row is false (hub task 908, `AnonymousRemaining.obligation_Czyzowicz2012Forget_anonymous_0_refuted`). |
| 9 | `obligation_lb_Czyzowicz2012Forget_anonymous_0` | `anonymous` | [Czyzowicz2012Forget]: memory `Ω(log n)` (bottleneck: symmetry breaking) | `NeedsOmega M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.size w))` | PROVED (`AnonymousMemoryLower.obligation_lb_Czyzowicz2012Forget_anonymous_0_at_model`) (REVIEWED MODEL: `model_anonymous_nonsym`) — hub task 6710, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Not vacuous: `AnonymousLogSpace.obligation_Czyzowicz2012Forget_anonymous_0` (hub task 6709) gives an algorithm that solves every admitted instance. Witnesses: hypercubes with a pendant node. Earlier: STATED ONLY — 23 Dec 2026 (ruling of 8 Dec 2026 on hub task 105, Q1): the credited statement `…_at_model` is read on `model_anonymous_nonsym`. The source's 'even with simultaneous start' and its class of rings are NOT FORMALISED. At `model_anonymous` the row holds only vacuously (hub task 6098, `RowsAnonymous.obligation_lb_Czyzowicz2012Forget_anonymous_0_vacuous`). |
| 10 | `obligation_optimal_memory_anonymous` | `anonymous` | [Czyzowicz2012Forget]: memory tight, `Θ(log n)` | the conjunction of 8 and 9 | PROVED (`AnonymousMemoryTight.obligation_optimal_memory_anonymous_at_model`) (REVIEWED MODEL: `model_anonymous_nonsym`) — hub task 6711, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Deviations as in rows 8 and 9; not vacuous (`lower_half_nonvacuous`); the lower bound on rings and for simultaneous start only is NOT FORMALISED. Earlier: STATED ONLY — 23 Dec 2026 (ruling of 8 Dec 2026 on hub task 105, Q1): the credited statement `…_at_model` is read on `model_anonymous_nonsym`, as rows 8 and 9; false at `model_anonymous` (hub task 908). |
| 11 | `obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0` | `anonymous-trees-simultaneous` | [Fraigniaud2013Delays]: memory `O(log ν + log log n)` | `Claim M Bound.finite Bound.finite Bound.finite Bound.finite` -- the bound is in the docstring only | PROVED (`AnonymousTreesFeasible.obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0`) (REVIEWED MODEL: `model_anonymous_trees_simultaneous_feasible`) — hub task 6713, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 23 Dec 2026 (ruling of 8 Dec 2026 on hub task 105, Q1): the credited statement `…_at_model` is read on `model_anonymous_trees_simultaneous_feasible` (starts that are not perfectly symmetrizable, [Fraigniaud2013Delays] Def. 1.2). The memory bound is NOT STATED. At `model_anonymous_trees_simultaneous` the row is false (hub task 909). |
| 12 | `obligation_DeMarco2006Asynchronous_async_0` | `async` | [DeMarco2006Asynchronous], Thm 4.1: finite time with a common size bound | `Claim M Bound.finite Bound.finite Bound.finite Bound.finite` | PROVED (`RowsAsync.obligation_DeMarco2006Asynchronous_async_0_at_model`) (REVIEWED MODEL: `model_async_known_bound`) — hub task 6247, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (canonical). The canonical known-bound alias uses `model_async_known_bound`. Ring traversal cost is NOT STATED. D1 counts a node meeting or a swap in one fair atomic round. SIBLING MODEL evidence over `model_async_bounded_labels` (labels {0,1} for the two agents, time in rounds): `LabelledArbitrary.obligation_DeMarco2006Asynchronous_async_0_generated`. The proof uses a node meeting via `rw_solves_async`, with admission witnessed by `rw_admits_twoPath_async`. |
| 13 | `obligation_Czyzowicz2012Everywhere_async_1` | `async` | [Czyzowicz2012Everywhere]: finite time | `Claim M Bound.finite Bound.finite Bound.finite Bound.finite` | PROVED (`Part2.obligation_Czyzowicz2012Everywhere_async_1_at_model`) — hub task 6687, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 23 Dec 2026: `model_async` no longer bounds the register over all rounds (`RendezvousAsyncMemory.composeArbitrary`), a condition the source does not make. Under that bound the statement was refuted (hub task 6247; `RowsAsync.no_solver`, kept over `RowsAsync.model_async_bounded_registers`). The source's theorem is NOT FORMALISED. Earlier: STATED ONLY (canonical). The canonical model covers finite graphs. The source also treats countably infinite graphs. D1 counts a node meeting or a swap in one fair atomic round. SIBLING MODEL evidence over `model_async_bounded_labels` (labels {0,1} for the two agents, time in rounds): `LabelledArbitrary.obligation_Czyzowicz2012Everywhere_async_1_generated`. The proof uses a node meeting via `rw_solves_async`, with admission witnessed by `rw_admits_twoPath_async`. proof submitted 23 Dec 2026 (hub task 6687: `RowsAsync.Part2.obligation_Czyzowicz2012Everywhere_async_1_at_model`, `MobilityMatters/Survey/Rendezvous/Rows/Async/Part2.lean`; independent automated review ok; coordinator acceptance pending) |
| 14 | `obligation_Dieudonne2015Polynomial_async_2` | `async` | [Dieudonne2015Polynomial], Thm 3.1: polynomial traversal cost | `Claim M Bound.finite Bound.finite Bound.finite Bound.finite` | PROVED (`Part2.obligation_Dieudonne2015Polynomial_async_2_at_model`) — hub task 6687, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 23 Dec 2026: `model_async` no longer bounds the register over all rounds (`RendezvousAsyncMemory.composeArbitrary`), a condition the source does not make. Under that bound the statement was refuted (hub task 6247; `RowsAsync.no_solver`, kept over `RowsAsync.model_async_bounded_registers`). The source's theorem is NOT FORMALISED. Its polynomial cost is not in the bound statement. Earlier: STATED ONLY (canonical). The canonical finite-time obligation uses activation epochs. Polynomial traversal cost is NOT STATED. D1 counts a node meeting or a swap in one fair atomic round. SIBLING MODEL evidence over `model_async_bounded_labels` (labels {0,1} for the two agents, time in rounds): `LabelledArbitrary.obligation_Dieudonne2015Polynomial_async_2_generated`. The proof uses a node meeting via `rw_solves_async`, with admission witnessed by `rw_admits_twoPath_async`. proof submitted 23 Dec 2026 (hub task 6687: `RowsAsync.Part2.obligation_Dieudonne2015Polynomial_async_2_at_model`, `MobilityMatters/Survey/Rendezvous/Rows/Async/Part2.lean`; independent automated review ok; coordinator acceptance pending) |
| 15 | `obligation_Guilbault2011Asynchronous_async_anonymous_0` | `async-anonymous` | [Guilbault2011Asynchronous], Thm 1: deterministic characterization for two agents | At the pinned world type, `ClaimOn` for exactly two agents with `StartsFeasible`, and impossibility for exactly two agents with infeasible starts | PROVED (`AsyncAnonymousRemaining.obligation_Guilbault2011Asynchronous_async_anonymous_0`) — hub task 910, accepted 21 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (R7). D1 counts meetings at nodes or swaps in a fair atomic round. Randomized Thm 2 is NOT STATED. |
| 16 | `obligation_Bhagat2024Deterministic_labelled_infinite_trees_0` | `labelled-infinite-trees` | [Bhagat2024Deterministic], Thm 2.1: time `O(ball(d) log L)` | `ClaimTOn` on finite internally regular trees with `q = regBall`, the ball `z(d)` of the infinite `Δ`-regular tree, and time `O(q · (log₂ labelSpace + 1))`, on the reviewed quantity view of the generated delay model. | PROVED (`LabelledInfiniteTreesUpper.obligation_Bhagat2024Deterministic_labelled_infinite_trees_0`) (REVIEWED MODEL: `model_labelled_infinite_trees_regBall`) — hub task 6714, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Restricted: finite internally regular trees, and a dormant agent can be met (used for long delays). Earlier: STATED ONLY (finite internally regular trees). Since 23 Dec 2026 `q` is the source's `z(d)`, a function of `d` and the degree (hub task 6106, ruling of 22 Dec 2026); before, `q = startBall`, the ball of the finite tree, asked for more than the theorem. The infinite-tree bound is NOT STATED in the finite engine. `TreeUpper.labelled_infinite_trees_finite_claim` preserves the earlier finite-tree solvability result. |
| 17 | `obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0` | `labelled-infinite-trees-simultaneous` | [Bhagat2024Deterministic], Thms 3.1, 3.2: time `O(d log L)` | `KnownBoundTimeOn M (fun B w => M.labelSpace w ≤ B) (fun B w => d * (log₂ B + 1)) ∧ KnownBoundTimeOn M (fun B w => d ≤ B) (fun B w => B * (log₂ L + 1))` over `model_labelled_infinite_trees_simultaneous_oriented` (`composeArbitraryRooted`, finite §4 p.25 specialisation) | PROVED (`RowsLabelledInfiniteTreesSimultaneous.obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0`) (restricted: finite oriented trees) — hub task 6099, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY (hub task #2381: restated over the oriented root-marked finite-tree sibling `model_labelled_infinite_trees_simultaneous_oriented`; infinite trees remain NOT STATED in the finite engine; `LabelBits.itrees_sim_finite_solvability` keeps the unoriented finite-tree solvability check). Earlier (hub task 311, 2 Dec 2026): NOT STATED before the oriented sibling existed; earlier still (6 Nov 2026): `Claim M finite×4` on unoriented finite trees. |
| 18 | `obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_1` | `labelled-infinite-trees-simultaneous` | [Bhagat2024Deterministic], Thm 3.3: time `O(d² + log² L)` | `ClaimT M (Bound.exact 2) Bound.finite Bound.finite (Bound.bigO (fun w => d^2 + (log₂ L + 1)^2))` over `model_labelled_infinite_trees_simultaneous_oriented` | PROVED (`RowsLabelledInfiniteTreesSimultaneous.obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_1`) (restricted: finite oriented trees) — hub task 6099, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY (hub task #2381: restated over the oriented root-marked finite-tree sibling `model_labelled_infinite_trees_simultaneous_oriented`; infinite trees remain NOT STATED in the finite engine). Earlier (hub task 311, 2 Dec 2026): NOT STATED before the oriented sibling existed. |
| 19 | `obligation_Pelc2019Time_anonymous_1` | `anonymous` | [Pelc2019Time]: time `(n+τ)^{O(n+τ)}` for every feasible start | `Claim M Bound.finite Bound.finite Bound.finite Bound.finite` | PROVED (`AnonymousFeasible.obligation_Pelc2019Time_anonymous_1_at_model`) (REVIEWED MODEL: `model_anonymous_feasible`) — hub task 6712, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). The time bound is NOT STATED; the register bound uses meetings with a dormant agent. Earlier: STATED ONLY — 23 Dec 2026 (ruling of 8 Dec 2026 on hub task 105, Q1): the credited statement `…_at_model` is read on `model_anonymous_feasible` (runs with a feasible delay, [Pelc2019Time] Cor. 3.1). The time bound is NOT STATED. At `model_anonymous` the row is false (hub task 908). |
| 20 | `obligation_Miller2025Fast_node_labels_paths_0` | `node-labels-paths` | [Miller2025Fast], Thm 5.31: time `O(d²(log* σ_max)³)` | `Claim M …` | PROVED (`ArvNoD.obligation_Miller2025Fast_node_labels_paths_0`) — restated with the source's bound 27 Dec 2026 on rings, `ArvNoD.millerUpper_holds`, with our own ring excursions and the colour rule of hub task 6855 for EarlyStopCV; finite paths NOT FORMALISED; hub task 6890, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (bound 24 Dec 2026 to the hand-written `model_node_labels_paths`, hub task 6842); do not book it from the [Bourreau2026Optimal] algorithm; the source bound is `millerUpper`; proof submitted 24 Dec 2026 (hub task 6890: `NodeLabels.ArvNoD.obligation_Miller2025Fast_node_labels_paths_0`, MobilityMatters/Survey/Rendezvous/NodeLabels/ArvNoD.lean, over the hand-written `model_node_labels_paths`; independent automated review ok; coordinator acceptance pending) |
| 21 | `obligation_Bourreau2026Optimal_node_labels_paths_1` | `node-labels-paths` | [Bourreau2026Optimal], Thm 1.1: time `O(d log* σ_min)` | `Claim M …` | PROVED at the bound model `model_node_labels_paths` (24 Dec 2026): `NodeLabels.Assembly.obligation_Bourreau2026Optimal_node_labels_paths_1`, restated with the source's bound 27 Dec 2026, `bourreauUpper_holds` (Cor. 1.2 on rings, `O(min(n, d log* σ_min))`); hub task 6859, Lean 3c844380c. Rings only: finite paths NOT FORMALISED. Lemma 3.5 is proved by a changed rule (disclosed in the file) |
| 22 | `obligation_Miller2025Fast_node_labels_paths_2` | `node-labels-paths` | [Miller2025Fast], Thm 4.2: time `O(d log* σ_max)` | `Claim M …` | PROVED (`KnownDistance.obligation_Miller2025Fast_node_labels_paths_2`) — at `model_node_labels_paths_known_distance`, whose agents know `d` (bound 24 Dec 2026, hub task 7003); restated with the source's bound 27 Dec 2026 on rings, `KnownDistance.millerKnownUpper_holds`, proved with the algorithm of [Bourreau2026Optimal], not Arv-D; the infinite line and finite paths NOT FORMALISED |
| 23 | `obligation_lb_Dessmark2006Deterministic_labelled_3` | `labelled` | [Dessmark2006Deterministic] Thm 2.3: time `Ω(log λ)` (bottleneck: symmetry breaking) | `NeedsOmegaTimeT M (fun w => ⌊log₂ λ⌋ + 1)` (new 10 Nov 2026: the growth clause, instances on which `log λ` grows) | PROVED (`LabelledRemaining.obligation_lb_Dessmark2006Deterministic_labelled_3`) — hub task 907, accepted 2 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: PROVED (`LabelledRemaining.obligation_lb_Dessmark2006Deterministic_labelled_3`) — hub task 907, accepted 2 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: PROVED (`LabelledRemaining.obligation_lb_Dessmark2006Deterministic_labelled_3`) — hub task 907, accepted 2 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY at `model_labelled`. SIBLING MODEL evidence: 10 Nov 2026: `Proofs.lb_log_label_labelled_k2`, in the paper's model on the two-node graph (`paperK2Model assumptions_labelled`): for every program meeting on every admissible `K₂` instance and every `N`, the paper's instance (`theorem2_3_log_cost` with `m = N + 1`: simultaneous start, `⌊log₂ λ⌋ = N + 1`, no meeting within `N` steps) has cost at least `N + 1`, so `⌊log₂ λ⌋ + 1 ≤ 2 · cost + 2` (`c = 2`). Not vacuous: `Proofs.lb_log_label_labelled_k2_solver` (Extend-Labels meets on every instance). Over the generated model `model_labelled` it is not proved (it needs a solo-run lemma of the engine); non-vacuity witness there: `LabelBits.lb_Dessmark2006Deterministic_labelled_0_solver`. **12 Nov 2026 (defect 31):** the paper model is unaffected; the generated `model_labelled` now has start delays, and the label-bit witness named above is over the synchronous model only. — proof submitted 02 Dec 2026 (hub task 907: `Survey.Rendezvous.Rows.LabelledRemaining.obligation_lb_Dessmark2006Deterministic_labelled_3`, `MobilityMatters/Survey/Rendezvous/Rows/LabelledRemaining.lean`; independent automated review ok; coordinator acceptance pending) |
| 24 | `obligation_lb_Dessmark2006Deterministic_labelled_trees_0` | `labelled-trees` | [Dessmark2006Deterministic] Thm 2.3: time `Ω(n + log λ)` | `NeedsOmegaTimeT M (fun w => n) ∧ NeedsOmegaTimeT M (fun w => ⌊log₂ λ⌋ + 1) (fun w => n ≤ 2)` (12 Nov 2026, defect queue item 17: the generator's `SUM_LOWER_TERMS`; before, one growth clause for the sum, met by the distance alone) | **PROVED** — 12 Nov 2026: exactly as generated, both terms, non-vacuous. Before: PROVED (WEAKENED) — 11 Nov 2026 (only the distance term) | 12 Nov 2026: both terms are proved over the synchronous model with simultaneous starts (`TreeDistanceLower.syncTrees`) and carried to the generated model with delays by `Assemble.GraphAgentsDelay.needsOmegaTimeT_D` (every simultaneous run is a delayed run with zero delays, so a solver with delays solves the synchronous task within the same time, `taskD_task`, `instanceTime_le_D`): `TreeLabelLower.lb_Dessmark2006Deterministic_labelled_trees_0` = `⟨needsOmegaTimeT_D … lb_trees_size, needsOmegaTimeT_D … lb_trees_label⟩`: the size term on the path of `m + 2` nodes with the agents at its ends (`sync_close`: time `≥ (m+1)/2`); the label term on the two-node tree with one port per node (`k2PG`, both ends look the same), the source's argument: a lone agent's run depends on its label only (`solo`, `sync_solo`), the parities of its moves at rounds `1 … K` are a code in `2^K` values, two of the `2^{K+1}` labels of `[2^{K+1}, 2^{K+2})` share it (`exists_same_code`) and stay on different nodes up to round `K` (`apart`), so the time is at least `K + 1` while `⌊log₂ λ⌋ + 1 = K + 2`. Non-vacuity in the model with delays: `TreeUpper.lb_Dessmark2006Deterministic_labelled_trees_0_solver` (the tree algorithm of row 5 solves every admitted instance, any delay; the former witness by `LabelBits` is now over the synchronous model, `TreeLabelLower.lb_Dessmark2006Deterministic_labelled_trees_0_solver_sync`). Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| 25 | `obligation_optimal_time_labelled_trees` | `labelled-trees` | [Dessmark2006Deterministic]: time `Θ(n + log λ)` | `ClaimT M … (Bound.bigO (n + ⌊log₂ λ⌋ + 1)) ∧ (the two-term lower bound of row 24)` (12 Nov 2026, `SUM_LOWER_TERMS`) | PROVED (`StartupRows.obligation_optimal_time_labelled_trees`) — hub task 7305, accepted 26 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; accepting commit 2d4373e19): bound to `LabelledTreesStartup.model_labelled_trees_startup` (an agent appears only at its start round: before it, it is not seen and not met), so the restriction 'a dormant agent can be met' is gone. Earlier: proved (upper bound restricted: a dormant agent can be met (the delayed-start sources create agents at startup)) — 12 Nov 2026, with the start delay (since 12 Nov 2026 (defect queue item 31) the generated model is `Assemble.GraphAgentsDelay.assemble` (`sync` timing with `start = delay`: each agent has an adversarial wake-up round, `IsDelayedFSync`, a dormant agent stays at its start and can be met, time counted from the later start)): `TreeUpper.obligation_optimal_time_labelled_trees`: the upper half is row 5 (`TreeUpper.upper`), the lower half row 24 (`TreeLabelLower.lb_Dessmark2006Deterministic_labelled_trees_0`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Before: PROVED (WEAKENED) — 12 Nov 2026 (simultaneous start only); before that STATED ONLY. |
| 26 | `obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0` | `labelled-rings-simultaneous` | [Dessmark2006Deterministic] Thm 3.1: time `Ω(d log λ)` | `NeedsOmegaTimeT M (fun w => d · (⌊log₂ λ⌋ + 1))` (new 10 Nov 2026) | PROVED — 12 Nov 2026: `Survey.Rendezvous.RingCodeLower.lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0` proves the generated `NeedsOmegaTimeT` exactly, with **both factors growing together** (the source's product bound, not one term; cf. defect 17): for every `N` the ring of `8N + 3` nodes with consistent ports, two agents at distance `d = 4N` whose labels lie in `[4^N, 2·4^N)` (so `⌊log₂ λ⌋ = 2N`) and share a **block code** (the displacement of a lone agent, read every `N` rounds, changes by at most one block: `3^N` codes for `4^N` labels, pigeonhole); a lone agent's run depends on its label only (`sync_solo`), two same-code agents stay less than `3N` apart in displacement (`close_of_code`), so they do not meet before round `N²` (`apart`), while `d (⌊log₂ λ⌋ + 1) ≤ 4N (2N + 1) ≤ 12 N²`. Non-vacuity: `RingCodeLower.lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0_solver` (the label-bit walker of `LabelBits`, same model). Axioms `propext`, `Classical.choice`, `Quot.sound`. |
| 27 | `obligation_optimal_time_labelled_rings_simultaneous` | `labelled-rings-simultaneous` | [Dessmark2006Deterministic] Thm 3.1: time `Θ(d log λ)` | `ThetaBoundTimeT M finite finite finite (Bound.bigO (d · (⌊log₂ λ⌋ + 1))) (fun w => d · (⌊log₂ λ⌋ + 1))` (new 10 Nov 2026) | **PROVED — 12 Nov 2026**: `RingUpper.obligation_optimal_time_labelled_rings_simultaneous`: the upper half is row 6 (`RingUpper.upper`), the lower half row 26 (`RingCodeLower.lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Before: STATED ONLY — 10 Nov 2026. |
| 28 | `obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0` | `labelled-infinite-trees` | [Bhagat2024Deterministic], Thm 2.2 and Cor. 2.3: time `Ω(ball(d) + d log L)` | Three `NeedsOmegaTimeT` conjuncts on finite internally regular trees, with the `Ω(log L)` conjunct restricted to `d ≤ 1`. | PROVED (`InfiniteTreesDegreeLower.obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0`) — hub task 7361, accepted 27 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'); every degree `Δ ≥ 3` and distance `d ≥ 1` has its own witnesses (`degree_row_*`, `corollary_*`). Caveat: finite internally regular trees. Earlier, with paths as witnesses: hub task 6106, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY. Infinite trees are NOT STATED in the finite engine. |
| 29 | `obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0` | `labelled-infinite-trees-simultaneous` | [Bhagat2024Deterministic], Thm 2.2 and Cor. 2.3: time `Ω(ball(d) + d log L)`, even with simultaneous start and known `d`, `L` | Three `NeedsOmegaTimeT` conjuncts on finite internally regular trees (`InternalRegular`), with the `Ω(log L)` conjunct restricted to `d ≤ 1`; read on `model_labelled_infinite_trees_simultaneous_startBall` (`_at_model`, `_at_model_inhabited`). | PROVED (`InfiniteTreesDegreeLower.obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0`) — hub task 7361, accepted 27 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'); every degree `Δ ≥ 3` and distance `d ≥ 1` has its own witnesses (`degree_row_*`, `corollary_*`). Caveat: finite internally regular trees. Earlier, with paths as witnesses: hub task 6099, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY (on finite internally regular trees; Bhagat Thm 2.2, Cor 2.3; hub task 311 P3). Infinite trees are NOT STATED in the finite engine. |

### The papers, in the paper's model (22 Oct 2026)

`Proofs.lean`, section `PaperK2`, reads the paper file
`MobilityMatters/Papers/Dessmark2006Deterministic.lean`, proved in the faithful model
`MobilityMatters/Papers/RendezvousModel.lean` (the paper's §1.1: anonymous port-labelled
graph, two agents with distinct labels `> 1` that each know only their own, synchronous
steps, perception = degree and entry port, meeting at a node only, adversarial starts and
startup times, agents not existing before their startup, cost counted from the later
startup).

* **`paperK2Model asm`** -- instances: the admissible instances on `K₂` (the start nodes,
  labels and startup times are the adversary's, i.e. they are the instance); algorithms:
  the paper's programs with memory `ℕ × ℕ` (one type is needed by `Model`; for a `Claim`
  the restriction only makes the discharge harder); goal: `RendezvousModel.Meets`; time:
  `k2Cost`, the steps from the later startup to rendezvous.  Used for row 5.
* **Text-only bounds, in the paper's model**:
  `lb_log_label_k2` (Theorem 2.3, `Ω(log λ)`: every program has an admissible
  simultaneous-start instance on `K₂` with `⌊log₂ l⌋ = m` and cost `≥ m`) -- the bound the
  generator records as text only for the variants `labelled` and `labelled-trees`:
  **PROVED (PAPER MODEL, text-only bound)**, not vacuous (Extend-Labels costs `≤ 2m + 6`
  there, `k2_optimal_cost`); and `lb_linear_ring_delay` (Proposition 3.1, `Ω(n)` on the
  oriented ring with arbitrary startup), which no variant records (the survey's ring variant
  is simultaneous).
* **Not addressed by the paper file** (NOT STATED there): Theorem 2.2 for trees with more
  than two nodes, the `Ω(n)` part of Theorem 2.3, Theorem 3.1 (rings, `Θ(D log λ)`),
  Theorems 4.1-4.4.  So rows 1, 4, 6 stay STATED ONLY.

**The generated model `model_labelled_trees`** (5 Nov 2026): row 5 is now discharged there
(`LabelledTrees.lean`), by an algorithm that is not the paper's.  What still separates the
generated model from Theorem 2.2 itself (the items below are as written on 22 Oct; item 4 is
now moot for the generated claim, which holds on every finite tree):

1. **Start policy (not a blocker; S5, 22 Oct 2026).**  The assembled model of the agents
   starts the agents where the *instance* says (`GraphAgentInstance.start`,
   `initialConf_is_the_instance_start`): the adversary chooses the start nodes, as in the
   paper.  (An earlier version of this file said the program chose it; that was wrong.)
2. **Startup.**  The engine of `Common/Round.lean` places every agent in round `0` and
   models a delay by the scheduler (`execDelay`); the paper's agents "are created at their
   startup time and not waiting in the node before it", so a visit to a dormant agent's
   node is not a meeting.  Needed: a lemma turning a `RendezvousModel.Instance` into an
   engine execution with this semantics.
3. **Perception.**  The engine's view carries the number of agents at the node and the
   lights (labels) of co-located agents; the paper's agent perceives only the degree and
   the entry port until rendezvous (`RendezvousModel.solo`).  Needed: the simulation of a
   solo run by the engine (before the meeting the extra information is constant).
4. **Topology.**  The axis `tree` admits every finite tree; the paper file formalises only
   `K₂` (Theorem 2.2's depth-first exploration and central node/edge are NOT STATED).

### The diagnosis of the obligations

The model of a variant is the assembled model of the mobile agents on graphs
(`MobilityMatters.Assemble.GraphAgents.assemble`) with the goal of the family.
The model admits an algorithm on the instances of **its own team**
(`assemble_admits_the_instances_of_its_own_team`), and two facts decide the
obligations of the family:

* the goal of the family demands a **team of two agents** (`task_two`), so an
  algorithm of another team meets the goal in *no* instance at all;
* an algorithm of the team of two fails on the **symmetric instance** of the
  variant -- the two-node path (`twoNodePath`), or the four-ring (`ring4`) for
  the variant whose topology is the ring -- because the two agents of a
  rendezvous instance cannot be told apart and the symmetric instance cannot be
  told apart either: the two agents stay at mirror-image nodes for ever
  (`run_agents_apart`).

The **label** is what tells the two agents apart, and it is part of the instance:
the agent reads its own label off its own light, and the labels of the agents it
meets off theirs.  The symmetry argument therefore applies to the agents that
**share** a label -- the **anonymous** ones (their label is `none`) and the
homonymous ones that share one -- and to no others.  So:

* the `Claim`-shaped obligations of the **synchronous anonymous** variants are *not* settled:
  the former shape refutations (`model_anonymous_no_claim`,
  `model_anonymous_trees_simultaneous_no_claim`)
  were withdrawn with S11 (22 Oct 2026) -- they rested on an admitted instance the
  goal can never meet, and the model now admits only well-formed instances
  (`InstanceOk` is in `admits`).  The symmetric two-node path still defeats every
  algorithm of the team of two (`no_algorithm_meets_anonymous`, ...), which is the
  content; the rows are `STATED ONLY`, and no row of this family is a refutation;
* the claims of the **labelled** variants are *not* settled by the model -- the
  agents may read their own label, so the obstruction does not apply -- and their
  rows are `STATED ONLY`;
* the two `Ω`-bounds are **not discharged**: the `..._vacuous` discharges rested
  on the shape of the model, and they have been withdrawn, so the rows are
  `STATED ONLY`;
* the three open questions are placeholders (`True`) in `Claims.lean`: the model
  does not state them. The optimal-cost question is NOT STATED.

The file that does this is `MobilityMatters/Survey/Rendezvous/Proofs.lean`.

### What each model still needs

The model of a variant is a `Formalization.Model` whose `assumptions` are the
variant's own (`Claims.rendezvous.assumptions_<variant>`), whose `goal` and
`Solves` are the goal of `Goal.lean`, and whose `time` and `bits` are the
measures of `Goal.lean` (`MeetTime` and `Common.bits`).  The system of the two
agents is `Graphs.AgentsRound.agentSystem`; what is missing, per variant, is:

| variant | the missing component | it will come from |
|---|---|---|
| `labelled`, `labelled-trees`, `labelled-rings-simultaneous` | the model of the variant itself, and a parameter for the **label length `λ`**, without which the `Ω(log λ)` lower bound of [Dessmark2006Deterministic] (symmetry breaking) cannot be posed at all | `MobilityMatters/Survey/Rendezvous/<Variant>.lean` (PENDING) |
| `infinite-degrees` | the same, plus parameters for the **path weight `W`** and the **path-type weight `L`**, without which the `Ω(max(W, log L))` lower bound of [Pattanayak2024Treasure] (port addressing) cannot be posed; and the `O((W log L)³)` bound needs them too | `MobilityMatters/Survey/Rendezvous/InfiniteDegrees.lean` (PENDING) |
| `anonymous` | the same, plus the **view of a node** -- the quotient graph of [Czyzowicz2012Forget] -- which is what decides whether the two starting nodes can be told apart, and the relation between the number of states of an agent and `Common.bits` | `MobilityMatters/Survey/Rendezvous/Anonymous.lean` (PENDING) |
| `anonymous-trees-simultaneous` | the same as `anonymous`, plus the parameter for the **number of leaves `ν`** of the tree, which the `O(log ν + log log n)` bound and the `Ω(log ν + log log n)` lower bound of [Fraigniaud2013Delays] both mention | `MobilityMatters/Survey/Rendezvous/AnonymousTreesSimultaneous.lean` (PENDING) |
| `async`, `async-anonymous` | the same as above, plus the bridge from an asynchronous schedule (`Schedule.AsyncSchedule`) to a run: the reading of a meeting inside an edge needs continuous time, and the round-based engine of `Common/Round.lean` only sees the discrete crossing of `CrossInEdge` | the bridge: `MobilityMatters/Graphs/AgentsRound.lean` (PENDING); the models: `MobilityMatters/Survey/Rendezvous/<Variant>.lean` (PENDING) |

## The rows that stay open (5 Nov 2026)

Ranked by value per effort; for each, why it is open and whether the generated model states it
faithfully.

| rows | why open | can the generated model state it? | what would change it |
|---|---|---|---|
| 1, 2, 3 (labelled, arbitrary graphs), 7 (`infinite-degrees`) -- **superseded 6 Nov 2026 (night): discharged with the register, see the last section** | an algorithm must make the two agents meet in **every** connected graph, and the model's programs have a fixed finite number of states (`GraphAgentProgram.states`, `dataStates`; the agent does not know `n`). An algorithm of the model is therefore a pair of finite automata (one per degree bound `D`), and the survey's algorithms use memory that grows with `n` (and `λ`). The waiting strategy of rows 5, 6 would need one finite automaton to explore every graph, which none does ([Fraigniaud2005Automaton]); more generally no finite team of finite automata explores every graph (Rollik, Acta Inform. 1980). This points to the generated `Claim` being false in the model; it is **not proved** here | **no**: the model fixes a finite memory, which the survey's rows do not; a refutation along these lines would come from the model's shape, so it is not attempted | **assembler**: programs with unbounded memory (a countable state type, e.g. `ℕ`, with `bits` read as the memory actually used), and labels from an unbounded range for `λ`; both are changes to `Assemble/GraphAgents.lean` shared by every family on graphs, so they are described here and not done |
| 4 (`Ω(n²)` time, labelled) | `NeedsOmegaTime` quantifies over the algorithms that meet the goal in every admitted instance; if none exists (rows 1-3), the row is vacuous | **only vacuously** today (pitfall: no solver, so the bound would say nothing) | as rows 1-3, then the two-cliques construction of Theorem 4.4 |
| 8, 9, 10, 11, 19 (synchronous anonymous) -- **superseded 23 Dec 2026: the credited statements read the feasible starts** | the model admits the **symmetric** starts (the two-node path, `no_algorithm_meets_anonymous`), which the survey excludes (it asks for rendezvous from every *feasible* start); and the memory bounds `O(log n)`, `O(log ν + log log n)` need memory that grows with `n` | **no**: the `Claim` rows are false in the model for a shape reason (not recorded); row 9 (`NeedsOmega`, `Ω(log n)` bits) holds only vacuously, since no algorithm meets the goal in every admitted instance (pitfall (b): a vacuous `NeedsOmega`) | **assembler**: an `admits` restricted to feasible starts (non-symmetric views for simultaneous start, [Czyzowicz2012Forget]; plus the delay condition of [Pelc2019Time]), together with unbounded memory |
| 20, 21, 22 (`node-labels-paths`) | no model: the assembler does not write the axis `node-ids` | -- | assembler: node labels in the view |

**Pitfalls checked.** (a) Every witness of rows 5, 6, 16-18 admits instances: the two-node path
or the labelled four-ring, solved, with a uniform time bound (`wfm_admits_ring4`,
`wfm_admits_twoPath_infinite_trees*`). The team of a rendezvous algorithm is forced to `2`
(`graphTask`), so a one-agent witness is impossible here (contrast the gathering family,
`verify/survey/gathering-graphs.md`). (b) No `NeedsOmega` row is discharged. (c) No row is
recorded as refuted. **Model artefact** (as row 5): the axes carry `faults = strongByzantine`
with budget `0`, so `GoodCountOk` admits `goodCount = 1`, on which the time measure is never met
while the goal is; the time statements (`wfm_timeBounded_of_reach`) assume `goodCount = 2`.

## The open questions

These are not obligations: the survey asks for an *optimal* algorithm, and the
generator could not make the question into a claim over a model (the question
names no measure the model can state), so the Lean record is `True` with the
survey's words in the docstring.

| open question (Lean name) | the survey's question | status |
|---|---|---|
| `open_labelled_rendezvous_0` | [Pelc2019Survey]: find an optimal-time synchronous rendezvous algorithm for labelled agents in arbitrary graphs | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the model does not state the question) |
| `open_infinite_degrees_rendezvous_0` | [Pattanayak2024Treasure]: find an optimal rendezvous algorithm, "even for finite graphs" | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the model does not state the question) |
| `open_async_rendezvous_0` | [Pelc2019Survey]: find an optimal-cost asynchronous rendezvous algorithm in arbitrary graphs | NOT STATED (the generated `True` is a placeholder for the traversal-cost question) |
| `open_labelled_infinite_trees_rendezvous_0` | [Bhagat2024Deterministic]: close the gap between `O(ball(d) log L)` and `Ω(ball(d) + d log L)` in unoriented regular trees | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (`Proofs.open_labelled_infinite_trees_rendezvous_0`, 5 Nov 2026; placeholder `True`) |
| `open_labelled_infinite_trees_rendezvous_1` | [Bhagat2024Deterministic]: efficient rendezvous in arbitrary infinite graphs without extra knowledge | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (`Proofs.open_labelled_infinite_trees_rendezvous_1`; placeholder `True`) |
| `open_labelled_infinite_trees_simultaneous_rendezvous_0` | [Bhagat2024Deterministic]: in oriented trees with simultaneous start, time `O(d log L)` knowing nothing about `d`, `L`? | STATED ONLY (OPEN; hub task #2381: restated as `ClaimT M (Bound.exact 2) .finite .finite (.bigO (d * (log₂ L + 1)))` over `model_labelled_infinite_trees_simultaneous_oriented`, finite §4 p.25 specialisation). |
| `open_anonymous_rendezvous_0` | [Pelc2019Time]: a universal algorithm meeting for every feasible start in time polynomial in `n` and `τ`? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (`Proofs.open_anonymous_rendezvous_0`; placeholder `True`) |

## References

* [Czyzowicz2012Forget] How to meet when you forget: log-space rendezvous in arbitrary
  graphs. PODC 2010; ACM Trans. Algorithms 9(2), 2012.
* [DeMarco2006Asynchronous] Asynchronous deterministic rendezvous in graphs. MFCS 2005;
  Theoret. Comput. Sci. 355(3), 2006.
* [Dessmark2006Deterministic] Deterministic rendezvous in graphs. ESA 2003;
  Algorithmica 46(1), 2006.
* [Dieudonne2015Polynomial] How to meet asynchronously at polynomial cost. PODC 2013;
  SIAM J. Comput. 44(3), 2015.
* [Fraigniaud2013Delays] Delays induce an exponential memory gap for rendezvous in trees.
  DISC 2008; ACM Trans. Algorithms 9(2), 2013.
* [Guilbault2011Asynchronous] Asynchronous rendezvous of anonymous agents in arbitrary
  graphs. OPODIS 2011.
* [Kowalski2008Meet] How to meet in anonymous network. SIROCCO 2006; Theoret. Comput.
  Sci. 399(1-2), 2008.
* [Pelc2019Survey] Deterministic rendezvous algorithms. In *Distributed Computing by
  Mobile Entities*, LNCS 11340, 2019.
* [Pattanayak2024Treasure] Deterministic treasure hunt and rendezvous in arbitrary
  connected graphs. Inf. Process. Lett. 185, 2024.
* [TaShma2014Deterministic] Deterministic rendezvous, treasure hunts, and strongly
  universal exploration sequences. SODA 2007; ACM Trans. Algorithms 10(3), 2014.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Bourreau2026Optimal_node_labels_paths_1` | `node-labels-paths` | The survey records rendezvous [Bourreau2026Optimal] with $O(d\log^*\sigma_{\min})$ time. | PROVED at the bound model `model_node_labels_paths` (24 Dec 2026): `NodeLabels.Assembly.obligation_Bourreau2026Optimal_node_labels_paths_1`, restated with the source's bound 27 Dec 2026, `bourreauUpper_holds` (Cor. 1.2 on rings, `O(min(n, d log* σ_min))`); hub task 6859, Lean 3c844380c. Rings only: finite paths NOT FORMALISED. Lemma 3.5 is proved by a changed rule (disclosed in the file) |
| `obligation_Miller2025Fast_node_labels_paths_0` | `node-labels-paths` | The survey records rendezvous [Miller2025Fast] with $O(d^2(\log^*\sigma_{\max})^3)$ time. | PROVED (`ArvNoD.obligation_Miller2025Fast_node_labels_paths_0`) — restated with the source's bound 27 Dec 2026 on rings, `ArvNoD.millerUpper_holds`, with our own ring excursions and the colour rule of hub task 6855 for EarlyStopCV; finite paths NOT FORMALISED; hub task 6890, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (bound 24 Dec 2026 to the hand-written `model_node_labels_paths`, hub task 6842); do not book it from the [Bourreau2026Optimal] algorithm; the source bound is `millerUpper`; proof submitted 24 Dec 2026 (hub task 6890: `NodeLabels.ArvNoD.obligation_Miller2025Fast_node_labels_paths_0`, MobilityMatters/Survey/Rendezvous/NodeLabels/ArvNoD.lean, over the hand-written `model_node_labels_paths`; independent automated review ok; coordinator acceptance pending) |
| `obligation_Miller2025Fast_node_labels_paths_2` | `node-labels-paths` | The survey records rendezvous [Miller2025Fast] with $O(d\log^*\sigma_{\max})$ time. | PROVED (`KnownDistance.obligation_Miller2025Fast_node_labels_paths_2`) — at `model_node_labels_paths_known_distance`, whose agents know `d` (bound 24 Dec 2026, hub task 7003); restated with the source's bound 27 Dec 2026 on rings, `KnownDistance.millerKnownUpper_holds`, proved with the algorithm of [Bourreau2026Optimal], not Arv-D; the infinite line and finite paths NOT FORMALISED |
| `open_anonymous_rendezvous_0` | `anonymous` | Is there a universal algorithm that meets for every feasible start in time polynomial in $n$ and $\tau$? Posed in [Pelc2019Time]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_async_rendezvous_0` | `async` | Find an optimal-cost asynchronous rendezvous algorithm in arbitrary graphs (open problem of [Pelc2019Survey]). | NOT STATED (the generated `True` is a placeholder for the traversal-cost question). |
| `open_infinite_degrees_rendezvous_0` | `infinite-degrees` | Find an optimal rendezvous algorithm, "even for finite graphs" [Pattanayak2024Treasure]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_labelled_infinite_trees_rendezvous_0` | `labelled-infinite-trees` | Close the gap between $O(\mathrm{ball}(d)\log L)$ and $\Omega(\mathrm{ball}(d)+d\log L)$ in unoriented regular trees. Posed in [Bhagat2024Deterministic]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_labelled_infinite_trees_rendezvous_1` | `labelled-infinite-trees` | Find efficient rendezvous algorithms for arbitrary infinite graphs without extra knowledge such as the agents' positions. Posed in [Bhagat2024Deterministic]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_labelled_infinite_trees_simultaneous_rendezvous_0` | `labelled-infinite-trees-simultaneous` | In oriented trees with simultaneous start, can agents meet in time $O(d\log L)$ without knowing anything about $d$ or $L$? Posed in [Bhagat2024Deterministic]. | STATED ONLY (OPEN; hub task #2381: restated over `model_labelled_infinite_trees_simultaneous_oriented`). |
| `open_labelled_rendezvous_0` | `labelled` | Find an optimal-time synchronous rendezvous algorithm for labelled agents in arbitrary graphs (open problem of [Pelc2019Survey]). | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |

## Rows examined, 6 Nov 2026 (evening)

Lane "gathering-graphs and rendezvous with the uniform toolkit" (rotor-router dispersion, group
DFS, crash rotor, CHOOSE-NEXT, the engine's memory ceiling
`UniformMemoryType.uniform_bits_le_type`: constant states and data plus one port register, the
label read-only).  The family is not switched to team-from-instance (its team is fixed to two by
`graphTask`), so its obligations are still `Claim`, `NeedsOmega`, `NeedsOmegaTime` over
`assemble`.  **No row changes status.**  Examined and rejected:

* `obligation_Dessmark2006Deterministic_labelled_0`, `obligation_Kowalski2008Meet_labelled_1`,
  `obligation_TaShma2014Deterministic_labelled_2` (labelled, topology `arbitrary`),
  `obligation_Pattanayak2024Treasure_infinite_degrees_0` (topology `arbitrary`),
  `obligation_DeMarco2006Asynchronous_async_0`, `obligation_Czyzowicz2012Everywhere_async_1`,
  `obligation_Dieudonne2015Polynomial_async_2` (async, topology `arbitrary`): a solver must
  make two silent agents with constant memory plus one port register meet on every connected
  graph.  The waiting strategy of rows 5, 6 needs one agent to explore every graph, which no
  finite automaton does ([Fraigniaud2005Automaton], degree 3, where the port register is a
  constant too).  None of the toolkit's programs applies: the rotor-router explores only through
  the rotors of settled agents (dispersion with `k ≤ n`; a team of two settles one rotor),
  group DFS needs a rooted start (the rendezvous starts are the adversary's, and co-located
  agents have met already), CHOOSE-NEXT explores trees and graphs of maximum degree 2 only
  (rows 5, 6, 16-18, already booked).  The rows are very likely false in the model for this
  shape reason (finite memory, which the survey's algorithms do not have); no refutation is
  attempted.
* `obligation_lb_Dessmark2006Deterministic_labelled_2` (`NeedsOmegaTime`, `Ω(n²)`): with no
  solver on the labelled arbitrary graphs (previous item) it would hold only vacuously.
* `obligation_Czyzowicz2012Forget_anonymous_0`, `obligation_lb_Czyzowicz2012Forget_anonymous_0`,
  `obligation_optimal_memory_anonymous`, `obligation_Pelc2019Time_anonymous_1`,
  `obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0` (superseded 23 Dec 2026: the
  credited statements read the feasible-start models, see rows 8 to 11 and 19): the model admits the symmetric starts
  the survey excludes (the two-node path, `no_algorithm_meets_anonymous`), so the `Claim` rows
  are false for a shape reason and the `NeedsOmega` row is vacuous; the memory bounds
  `O(log n)`, `O(log ν + log log n)` need memory that grows with `n`.
* `obligation_Miller2025Fast_node_labels_paths_0`, `obligation_Bourreau2026Optimal_node_labels_paths_1`,
  `obligation_Miller2025Fast_node_labels_paths_2`: bound since 24 Dec 2026 to the hand-written
  `model_node_labels_paths` (hub task 6842), row 2 to its sibling with known `d` (hub task 7003);
  for the status of each row see the table above.
* Rows 5, 6, 16-18 stay as booked (their qualifiers record what the generator lost: the time
  bound, and labels fixed to `{0, 1}`).

The gathering family's Hirose impossibility (`verify/survey/gathering-graphs.md`, same date) has
no counterpart here: rendezvous asks only for a meeting, not for termination.

Counts (site builder `family_counts`): 0 proved, 5 restricted, 7 vacuous, 17 stated, before
and after.

## Rows proved, 6 Nov 2026 (night): the register makes the labelled rows reachable

Lane "rendezvous and gathering-graphs with the register" (engine commit 2d14d64, `usesReg`).
New file `MobilityMatters/Survey/Rendezvous/LabelledArbitrary.lean`.  One program, `rwProgram`,
discharges four rows (the table above): 1, 2, 3 (`labelled`), 7 (`infinite-degrees`, finite
graphs only), and proves the bounded-label sibling results for rows 12–14 (`async`, fair round schedule).  The generic discharge `rw_solves`
needs only: unique labels, fault budget `0`, a fair timing (`fsync_fair`, `async_fair`) and
connected instances.  The waiter keeps its register; the walker stops for good at the first
meeting, which is what keeps the register bounded over the whole run (`RegBoundedOn`
quantifies over every round of every admitted run).  This supersedes the 6 Nov (evening) item
"examined and rejected" for these seven rows, which predates the register.

**Examined and not done** (each keeps its status):

* `obligation_lb_Dessmark2006Deterministic_labelled_2` (row 4, `NeedsOmegaTime`, `Ω(n²)`): the
  solver exists now (`lb_Dessmark2006Deterministic_labelled_0_solver`), so a proof of the bound
  would no longer be vacuous; the two-cliques adversary of Theorem 4.4 (port numberings that
  hide the waiter from every walk of fewer than `Ω(n²)` steps) is a substantial proof and is not
  attempted.  The bound is also **true for a shape reason** (instances with `goodCount = 1`, see
  row 4); that route is a model artefact and is not booked.  Fix for the coordinator: the
  rendezvous axes carry the family default `faults = strongByzantine`; with `faults = none` (the
  budget is 0 already) `GoodCountOk` would force `goodCount = 2`.
* Synchronous anonymous rows (8–11, 19): unchanged -- the model admits symmetric starts.
* `node-labels-paths` rows (20-22): no model.

Counts (site builder `family_counts`): before 0 proved, 5 restricted, 7 vacuous, 17 stated;
after 0 proved, 12 restricted, 7 vacuous, 10 stated (every new row carries a qualifier).


**6 Nov 2026, fault-axis repair.** The rendezvous family now defaults to `faults = none` (the sources do not introduce faults). `GoodCountOk` therefore requires all agents to be good. The labelled tree, ring, and arbitrary-graph proofs were rebound to `NoFaults`; the full library and the separately built `LabelledArbitrary.lean` pass. Earlier descriptions above of a `strongByzantine` default and one-good-agent instances are historical. The time lower bounds remain unproved.

**6 Nov 2026, earlier checkpoint (superseded for synchronous rows below).** The instance and generated
bounds still use the bounded label space. In `LabelledArbitrary`, `rwProgram`
makes label zero wait, and `labels_split` derives a zero label from the current
`labels i < team` condition. Distinct labels alone do not provide such an agent:
for example, labels 7 and 8 are both nonzero. Generalising the label space thus
also requires a different rendezvous program and proof; the existing seven
qualified proofs have not been claimed for arbitrary labels.

## Arbitrary positive labels — 6 November 2026 (fix queue item 10)

The generated labelled rendezvous models (`model_<v>`) admit **arbitrary distinct positive
labels** (`Assemble/GraphAgentsArbitraryLabels.lean`): `Model.labelSpace` is the largest label
`L`, `Model.minLabel` the smallest `λ` (`Formalization/Framework.lean`; the generator reads `L`
and `λ` only through `rendezvous_label_expr`, so the rows still omit the label-dependent time
expressions).  The bounded-label models are kept with the suffix `_bounded_labels`, and the
earlier `rwProgram`/`wfmProgram` results are facts about them.

**Remaining generator work — 6 Nov 2026.** `rendezvous_label_expr` can parse `L` and `λ`
in isolation, but the normal result and lower-bound emitters do not call it. The generated
rows therefore still leave label-dependent bounds unconstrained or omit them; the synchronous
proofs below establish those weaker generated propositions, not the source time bounds. To
state the latter, scope label parameters to the appropriate rendezvous variants in the
emitters, extend the expression parser for the remaining source notation, and regenerate
the claims. Then prove the actual bounds with suitable source algorithms (or retain the
existing label-bit theorems as explicitly weaker results). This must not be reported as a
proof of the strengthened rows merely because the current `Bound.finite` versions compile.
**Done 10 Nov 2026** for the synchronous variants `labelled`, `labelled-trees` and
`labelled-rings-simultaneous`; see "Label and distance bounds — 10 November 2026".

**Synchronous rows (1–3, 5–7, 16–18): PROVED over the generated models**, by the label-bit
program `lbProgram` (`LabelledArbitrary.lean`, namespace `LabelBits`): the run is cut into
blocks `m` whose length `2|portList (unpair m).1| + 1` depends on `m` only, so under FSYNC the
blocks of both agents are aligned and each agent is back at its start at every block
boundary; in block `m` an agent walks the list (forward, then back along its stack) when bit
`(unpair m).2` of its label is set and waits as long otherwise; it stops for good when it sees
the other agent.  Distinct labels differ at a bit `j`; with `ℓ` a list of ports leading from
the start of the agent whose bit `j` is set to the other start (the graph is connected), the
two solo walks stand on one node in block `pair (encode ℓ) j` (`solo_meet`); the run follows
the solo walks until their first common node and stays there (`run_eq`), so the register is
bounded by the instance and the meeting round is a uniform time bound.  Non-vacuity: the
two-node path (and the four-ring, the trees) relabelled `1, 2` (`relabel_ok`).  Row 4's
non-vacuity witness is over the arbitrary-label model.  Status changes: the qualifier
"BOUNDED-LABEL SUBMODEL {0,1}" is dropped from rows 1–3, 5–7, 16–18; their other qualifiers
(time bound lost by the generator; finite graphs/trees) stay.

**Asynchronous rows 12–14.** The bounded-label proofs are SIBLING MODEL evidence.
The canonical obligations are STATED ONLY. The primary models measure time in activation
epochs. Traversal cost remains NOT STATED.

**Historical node-only reasoning.** The old oriented-ring sketch assumed that a round was safe
if it avoided node co-location. Under D1, when adjacent agents face each other, activating one
can produce a node meeting and activating both can produce a swap. The sketch does not establish
impossibility under D1. The bridge to arbitrary continuous traversal schedules is pending.

## Label and distance bounds — 10 November 2026 (fix queue)

The partial patch of 7 Nov 2026 (`proof/patches/fix-queue-iiti-partial-2026-11-07.patch`) was
finished, with three corrections; the full account is `proof/fix-queue-2026-11-10.md`.

**Generator** (`scripts/formalize.py`).  The rendezvous variants with `ids = unique` are in one of
two reviewed tables.  `RENDEZVOUS_LABEL_VARIANTS` (`labelled`, `labelled-trees`,
`labelled-rings-simultaneous`) turns on `λ` (`Model.minLabel`, the smaller label), `L`
(`Model.labelSpace`) and `d` (`Model.startDistance`, new `Framework.Model` field, set by
`Assemble/GraphAgentsArbitraryLabels.lean` to the largest graph distance between two start
nodes); a synchronous variant is required, and the model's assembler is checked.
`RENDEZVOUS_LABEL_NOT_STATED` (`async`, `labelled-infinite-trees-simultaneous`,
`labelled-infinite-trees`, `infinite-degrees`) keeps their bounds out of the statements, with the
reason in the note of each row.  A new variant with unique labels stops the generator until
it is reviewed.  In the stated variants `\log^k` is read for every integer `k` (not `\log^{5/2}`).
A lower bound or a `Θ` in these parameters takes the growth clause (`NeedsOmegaTimeT`,
`ThetaBoundTimeT`).

**Corrections to the patch.**
1. *`log λ` is the length of `λ`, `⌊log₂ λ⌋ + 1`.*  The patch wrote `Nat.log2 λ`; the model's labels
   are positive, `Nat.log2 1 = 0`, so `O(n⁵ log λ)` and `O(d log λ)` collapsed to a constant on the
   instances with `λ = 1`, which would make rows 3 and 6 false for a reason that comes from the
   shape of the model.  The sources' labels are larger than 1 ([Dessmark2006Deterministic] §1.1,
   "can be easily omitted by adding 1 to all labels") or their `log λ` is the length of the label
   ([TaShma2014Deterministic] §1, [Dieudonne2015Polynomial] §1).
2. *Row 14 is not restated.*  [Dieudonne2015Polynomial] bounds the **cost**, "the total number of
   edge traversals by both agents until their meeting", with meetings inside edges; the model's
   primary time measure is activation epochs. Traversal cost is NOT STATED.
3. *Rows 17–18 are not restated.*  [Bhagat2024Deterministic] §3: "An oriented tree is a tree such
   that one node called the root has label R ... at each node different from R the port 0 is on
   the simple path toward R"; Theorems 3.1–3.2 also assume a known bound on `L` or `d`.  The model
   has neither, and Theorem 2.2 (unoriented regular trees: `Ω(z(D))`, "even if agents start
   simultaneously and know the exact values of D and L") makes `O(d log L)` false on large finite
   balls of the regular tree.

**Statement changes** (exact before/after in the report): rows 2, 3, 5, 6 now carry their time
bounds; five new obligations, rows 23–27.  Notes only: rows 7, 14, 16, 17, 18.

**Status changes.**  Rows 2, 3, 6: PROVED (GENERATOR LOST THE TIME BOUND) → **STATED ONLY**.
Row 5: PROVED (GENERATOR LOST THE TIME BOUND) → **PROVED (SUB-FAMILY: K₂)**, the row with its
time bound in the paper's `K₂` model (`Proofs.labelled_trees_dessmark_k2`).  New row 23:
**PROVED (SUB-FAMILY: K₂)** (`Proofs.lb_log_label_labelled_k2`, not vacuous).  New rows 24–27:
STATED ONLY.  Rows 7, 14, 16, 17, 18 keep their status.  The former proofs of rows 2, 3, 5, 6
over the generated models are kept under the names `…_finite_time`, as the weaker claims without
a time bound; they are not the rows.

**Builds.**  Targeted `LEAN_NUM_THREADS=2 lake build` of `Assemble.GraphAgentsArbitraryLabels`,
`Formalization.Claims`, `Survey.Exploration.TreeDiks`, `Survey.Rendezvous.{LabelledArbitrary,
LabelledRingsTrees, LabelledTrees, Proofs}`: exit 0.  Full `LEAN_NUM_THREADS=3 lake build`: exit 0 (9772
jobs).  `lake env lean scripts/audit_axioms.lean`: 43576 theorems, 0 non-standard axioms.

### Read on the admitted instances (defect queue item 30) — 12 Nov 2026

The generator now emits these rows as `ClaimT` with the same four bounds (`scripts/formalize.py`, `CLAIM_ADMITTED_FAMILIES`): a `Claim` read its memory and time bounds, and any agent or colour bound that reads the instance, on **every** world of the model, the non-admitted ones included.  The proofs of the rows booked PROVED carry over unchanged by `Claim.claimT_of_admitted` (`Formalization/TeamFromInstance.lean`; on the admitted instances the team of the run is the algorithm's and the colours do not depend on the instance); no booking changed.  Rows: `obligation_Kowalski2008Meet_labelled_1`, `obligation_TaShma2014Deterministic_labelled_2`, `obligation_Dessmark2006Deterministic_labelled_trees_0`, `obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0`, `obligation_Czyzowicz2012Forget_anonymous_0`.

### The old optimality and class shapes, read on the admitted instances (item 30, second batch) — 12 Nov 2026

The generator now emits `ThetaBound` as `ThetaBoundT`, `ThetaBoundTime` as `ThetaBoundTimeT` and `ClaimOn` as `ClaimTOn` (`scripts/formalize.py`, `OLD_SHAPES`): the claim is read on the admitted instances, and the lower half grows the bound itself, not the size of the instance (`NeedsOmega.toT`, `NeedsOmegaTime.toT` carry an old proof when the bound tends to infinity with the size).  No booking changed. Rows: `obligation_optimal_memory_anonymous`.

## Hub task 311 — 2 Dec 2026 (source-contract audit of `labelled-trees`, `labelled-rings-simultaneous`, `labelled-infinite-trees-simultaneous`)

Coordinator ruling of 2 Dec 2026 (Step-1 contract approved, 14 verdicts):

* `labelled-rings-simultaneous` (rows 6, 26, 27) and `labelled-trees` (rows 5, 24, 25) are faithful
  to [Dessmark2006Deterministic] §2-§3; the `labelled-trees` upper row keeps the #310 M1 qualifier.
  The model docstrings record the assumptions (generator `MODEL_NOTES`, P4).
* `labelled-infinite-trees-simultaneous`: result rows 17 and 18 and the open question are NOT
  STATED (P1, P2): the source's Thms 3.1-3.3 and its open question are about oriented, root-marked
  trees, which the engine does not have. The planned engine task P1b (oriented root-marked trees,
  known-bound algorithm families) is held for the user's CPU budget.
* The lower row of Thm 2.2 / Cor 2.3 is promoted from the preview over `InternalRegular` (row 29,
  P3), as #310 did for `labelled-infinite-trees`.
* Sanity facts (some algorithm solves an admitted instance, the idle algorithm does not), all three
  models: `Survey/Rendezvous/LabelledSimultaneousSanity.lean`.

## Pattanayak2026Rendezvous audit (hub task 2493, 8 Dec 2026)

| Variant | Row | Source and reading | Status |
|---|---|---|---|
| `labelled` | `obligation_Pattanayak2026Rendezvous_labelled_3` | Theorem 1.3 (p. 4). With entry ports, unknown graph size and arbitrary start delays, time from the later start is `O(n^4 log n + n^2 b)`, where `b = Nat.log2 (M.minLabel w) + 1`. The binding uses `model_labelled_startup`, whose minimum-label reading supplies `b`. | PROVED (`StartupRows.obligation_Pattanayak2026Rendezvous_labelled_3`) — hub task 7305, accepted 26 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; accepting commit 2d4373e19): bound to `LabelledStartup.model_labelled_startup` (an agent appears only at its start round: before it, it is not seen and not met), so the restriction 'a dormant agent can be met' is gone. Caveat: the algorithm is a variant of the source's Algorithm Windows, and its tables exist by `Classical.choose`, with no procedure that computes them. Earlier: proved (`RowsLabelled.obligation_Pattanayak2026Rendezvous_labelled_3`) (restricted: a dormant agent can be met; the source's stronger Theorem 1.3 is not formalised) — hub task 6150, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY |
| `labelled` | `obligation_lb_Pattanayak2026Rendezvous_labelled_0` | Theorem 1.1 (p. 3). Simultaneous starts suffice for the `NeedsOmegaTime` lower bound `Ω(n^4)`, even when both labels and `n` are known and entry ports are available. | PROVED (`RowsLabelled.obligation_lb_Pattanayak2026Rendezvous_labelled_0`) — exact bound statement; caveat: sizes n = 4q for the quartic bound; edge traversals and diameter not formalised — hub task 6150, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY |
| `labelled` | `obligation_lb_Pattanayak2026Rendezvous_labelled_1` | Corollary 3.10 (p. 17). The simultaneous-start `Ω(n^2 b / log n)` lower bound uses `NeedsOmegaTimeT` because label length can grow at fixed graph size. The source uses even `n ≥ 6` and labels of length `b ≥ 3`. | PROVED (`RowsLabelled.obligation_lb_Pattanayak2026Rendezvous_labelled_1`) — exact bound statement; caveat: sizes n = 4q for the quartic bound; edge traversals and diameter not formalised — hub task 6150, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY |
| `labelled` | Time optimality `near` | Remark 3.11 (p. 17). The logarithmic gap compares the upper bound and both lower bounds on even sizes and multiples of three. For other sizes the comparison against the size bound gives the logarithmic gap for `b = O(n^2 log n)`. | TEXT ONLY |
| `labelled` | `open_labelled_rendezvous_0` through `open_labelled_rendezvous_3` | Section 7, problems 1–4 (p. 34). | TEXT ONLY (`True` placeholders) |
| `async` | `obligation_lb_Pattanayak2026Rendezvous_async_0` | Theorem 1.1(a) (p. 3) under the alternating adversary of Remark 3.7 (p. 15). The generated `NeedsOmegaTime` lower bound measures epochs. | PROVED (`RowsAsync.obligation_lb_Pattanayak2026Rendezvous_async_0_at_model`) — hub task 6247, Lean d0417fbfd; booked 23 Dec 2026, when the register bound that no algorithm could meet was dropped from `model_async`. The proof uses of the solver only that it has two agents: `RowsAsync.async_lower_quartic` is the bound for every two-agent algorithm. That a solver exists at `model_async` is not proved in Lean (rows 13 and 14); `RowsAsync.known_bound_lower` is the same row at `model_async_known_bound`, where a solver exists |
| `async` | Traversal cost | Remark 3.7 (p. 15) gives an `Ω(n^4)` edge-traversal lower bound. The asynchronous model counts epochs (#309). | NOT STATED |
