# Deciding graph properties by mobile agents: the status of the family's obligations

**18 November 2026 (hub task 191, step 2b, coordinator).** base / single: lower bound, optimal
time, optimal memory restated over concrete problems (path; path, tree and #nodes for time) on
simple graphs, `QuestionOnT` over the concrete model (contract and APPROVAL #191), STATED ONLY,
classes met (`Problems.met_*`); open questions NOT STATED (text records). known-team: result
unchanged, STATED ONLY; graphs simple after the engine change D1; problems read no identifiers
(survey definition, narrower than Δ).

* **Where.** `scripts/formalize.py` emits the six rows from its table `CONCRETE_QUESTION_ON`
  (closed propositions over `model_base` / `model_single`, generic signature kept, `M` unread)
  and the three open questions as comment blocks (`OPEN_NOT_STATED`). The problems are
  `Survey/DecidingAgents/Problems.lean` (`pathProb`, `treeProb`, `nodesProb`, `met_*`); the
  claims files of `base` and `single` import it. The statement previews
  `Formalization/Previews/DecidingAgents/{Base,Single}.lean` keep only their tables and the
  non-vacuity theorems. `MODEL_NOTES` of the three models carry the paper's assumptions and
  their Lean reading.
* **Status change.** Rows 1–3 and 10–12 were PROVED as the plain `Question` ("no algorithm
  decides every problem", witness `leafProblem`, pitfall 1). That statement is weaker than the
  paper (G3 of the contract), and the restated rows are not proved: they are **STATED ONLY**.
  The plain `Question` is kept as `Proofs.question_base` / `Proofs.question_single`.
* **The memory rows equal the lower-bound rows**: `obligation_optimal_memory_{base,single}` is
  the same proposition as `obligation_lb_Fraigniaud2017Decidability_{base,single}_0` (`path`
  only; "impossible whatever the memory": the bound `finite` is the weakest).
* **`nodesProb` encodes the input `n` as `natBits`** ([Fraigniaud2017Decidability] p.3:
  "`#nodes = {(G, S, Id, n) : |V(G)| = n}`, where agents are provided with the integer `n`"):
  every agent's input is `natBits m` and the graph has `m` nodes, so a configuration with
  mismatched or non-uniform inputs is a no-instance (language semantics).
* **`pathProb` admits `pathGraph m` for every `m`**; `m = 0` is excluded only through
  `Connected` (`0 < n`) in `InstanceOk`.
* **Single-variant `#nodes`** (coordinator reasoning, confirmed by the audit and ruling of
  hub task 192, 18 Nov 2026; see row 12): p.4 states "neither `#nodes` nor `tree` belongs to MAD", a statement about MAD,
  not MAD1. For a lone agent the row is supported by a covering argument in the spirit of
  footnote 2: on consistently labelled cycles `C_m` and `C_2m` (ports `0` forward, `1`
  backward) a lone agent with input `m` sees the same views forever, so it decides the same on
  both, and `C_m` is a yes-instance of `#nodes` while `C_2m` is not.

**6 November 2026 (single-map diagnostic).** Theorem 4.3 of the local arXiv paper
asserts that an unrooted port-labelled map lets a lone agent identify its start up to a
port-preserving automorphism and thereby decide every centrally decidable invariant problem.
The Lean checks in `Proofs.mapCheck_*` expose a counterexample to that localisation assertion
under the paper's own simple connected anonymous graph model, not merely to a feature of the
assembler. Take an oriented 8-cycle, ports 0 forward and 1 backward, with port 2 on the matching
`02, 14, 36, 57`. All nodes have degree 3 and each port has the same return port everywhere;
starting at 0 or 1 produces identical observations forever, even with the identical map as
initial knowledge. Yet port 2 from 0 reaches the node two port-0 steps ahead, whereas it does
not from 1. This is a centrally decidable isomorphism-invariant property of the initial
configuration (`RootPortChord`); consequently the two rooted configurations are not
isomorphic. `mapCheck_valid`, `mapCheck_connected`, and `mapCheck_simple` check the example;
`mapCheck_simulation` proves indistinguishability for every program and every round, and
`mapCheck_admitted` and `mapCheck_no_uniform_decision` check the generated model. The
problem is decidable by finite search and does not depend on an identifier. The row remains
**STATED ONLY**, not PROVED; this discrepancy warrants independent review of the source
and its later versions before changing the survey. No claim of novelty is made.
18 Nov 2026 (hub task 192): confirmed by the audit and the coordinator (the prism with
self-paired ports is a second witness); the row is restated on simple graphs and flagged
REFUTED (SOURCE ERROR, arXiv v1 Thm 4.3), STATED ONLY until the refutation is proved; the
strict inclusions of Thm 4.3 stand.
20 Nov 2026 (hub task 346, accepted): the refutation is proved
(`RestatedProofsSingle.refuted_obligation_Fraigniaud2017Decidability_single_map_0`); row 19 reads
NEGATION PROVED. The JPDC 2017 version is still to be checked before the survey is corrected.

**5 November 2026, later (routing applied).** `scripts/generate_models.py` now routes the
family to its assembler (`DECIDE_AXES`, assembler `decide`); the generated
`Survey/DecidingAgents/Models.lean` has a model for 5 of the 7 variants (`verification` and
`single-whiteboards` get none: `certificate = given` and `node-memory = whiteboard` are not
assembled), and every `model_<v>_assumptions` closes by `decide`.  The proved rows are stated
over `Models.model_<v>` with `model_<v>_assumptions`.  Rows 1–3 and 10–12 are now plain PROVED.

**5 November 2026 (first tracker; assembler; six rows proved).** Before today the family had no
model, no tracker row and no Lean work: nothing under `Survey/`, `Variants/`, `Papers/` or
`Theorems/` mentions [Fraigniaud2017Decidability], [Bampas2018Mobile] or [Izumi2022Deciding].
The graph-agents engine (`Assemble/GraphAgents.lean`) has no decision output and no notion of
a decision problem. Nothing transfers.

What was added:

* **Assembler** `MobilityMatters/Assemble/DecidingAgents.lean` (new, self-contained, this
  family only). Port graph `PGraph` (degree, neighbour and entry port of every port; `Valid`:
  the ports of an edge match; `Connected`). Configuration `Config`: the graph, `k`, the start
  nodes and the inputs; the **identifiers** are the instance's, outside the configuration, so
  the decision must be right for every assignment. Problem: a property of configurations
  invariant under port-preserving isomorphisms (`Config.Iso`). Program: an initial state from
  what the agent is told (`Know`: `n` for `knowledge = size`, the port graph for `map`, `k`
  for `team = known`), its identifier and its input, and a step from the state and the view
  (degree, entry port, the multiset of the states of the other agents at the node) to a new
  state, a port (or stay) and an output. States are natural numbers (unlimited memory). The
  algorithm is a program for every problem (`Problem → Program`). The decision of an agent is
  its first output, kept forever. `Solves` = the instance is well formed for the variant
  (`team`: `unknown` any `k ≥ 1`, `single` `k = 1`, `known` `k ≥ 2`) and the agents decide:
  every agent decides, all say yes on a yes-instance, some agent says no on a no-instance.
  `time` = first round by which all have decided (`timeBounded` says there is one); `bits` =
  `⌈log₂⌉` of the number of distinct states taken (`0` when infinite). Not assembled:
  `certificate = given` and `node-memory = whiteboard` (their variants get no model).
* **The problem class** is every isomorphism-invariant property, not only the Turing-decidable
  ones the survey names. The agents of the model are arbitrary functions, so this is the
  matching idealisation; every impossibility proved here uses a witness problem that a
  centralised algorithm decides, so it is the survey's impossibility.
* **Proofs** `MobilityMatters/Survey/DecidingAgents/Proofs.lean` (new). The arguments are
  stated over `assemble ax decidingGoal` for every axes value with the variant's `knowledge`
  and `team` (`…_assembled`); the last section applies them to the generated
  `Models.model_<variant>` with `model_<variant>_assumptions`. Non-vacuity on the generated
  models: `base_met`, `single_met`, `single_size_met`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
* **Generator routing**: applied (`DECIDE_AXES`, `ASSEMBLERS["decide"]`, `LEVEL0["decide"]`,
  a `computed_assumptions` branch, a `FAMILIES` entry); `Survey/DecidingAgents/Models.lean` is
  generated.

Generated shapes and pitfalls (reported, not exploited):

1. **The three rows of `base` (and of `single`) are one proposition**: `Question M finite
   finite finite finite`, "no algorithm decides every problem". They are booked once each
   as rows, with one proof.
2. **`open_*` rows that are `True`** (rows 4, 7, 8, 13, 14, 18): booked `VACUOUS`; since 18 Nov
   2026 rows 4, 8, 13 and 14 are NOT STATED and row 7 is stated (hub tasks 191 and 193).
3. **Non-vacuity of the `Question` rows**: the model's goal is met. One agent decides the
   trivial problem in one round (`trivial_decided`), so the impossibility is not a property of
   an unreachable goal.
4. **Rows 9 and 19 (`Claim M finite …`)** ask for one algorithm that decides *every*
   isomorphism-invariant problem on every admitted configuration, the survey's "the agents
   decide every decidable problem". Row 9 needs the gathering-and-map algorithm of
   [Fraigniaud2017Decidability] §3. For row 19, the localisation assertion in §4 fails on
   the simple graph checked above.

| status | meaning |
|---|---|
| **PROVED** | proved over the generated `Models.model_<v>` |
| **STATED ONLY** | not proved; (**NO MODEL**) when the axis value is not assembled |
| **VACUOUS** | the generated `Prop` is `True` |
| **NOT STATED** | no declaration; the survey's text is a comment block (reviewed reason) |

Counts (23 rows, 19 obligations; 18 Nov 2026, hub tasks 191 and 193): **3 PROVED** (rows
15–17), **1 VACUOUS** (row 18), **15 STATED ONLY** (rows 1–3 and 10–12 restated; rows 5–7 and 23
over the hand-written verification model `axes_verification` + `MAV`; 2 more with a generated
model; 3 with no model: whiteboards), **4 NOT STATED** (rows 4, 8, 13, 14).

Hub task 193 (18 Nov 2026): the variant `verification` has no generated model (the assembler
has no value `given` for the axis `certificate`), but a hand-written one since hub task 67:
`axes_verification` (`Survey/DecidingAgents/VerificationCert.lean`) with the goal `MAV`
(`Assemble/DecidingAgentsVerify.lean`); its rows are stated over it, so they are no longer
"NO MODEL".  `verifyAssumptions_verification` (in the claims file) checks its assumptions
against the survey's; the preview `Formalization/Previews/DecidingAgents/Verification.lean` is
retired.

| # | variant | obligation | kind | paper | statement in words | status | note |
|---|---|---|---|---|---|---|---|
| 1 | `base` | `obligation_lb_Fraigniaud2017Decidability_base_0` | `QuestionOnT` (concrete) | [Fraigniaud2017Decidability] | no algorithm decides `path` on the simple graphs of the variant | PROVED (`RestatedProofs.obligation_lb_Fraigniaud2017Decidability_base_0`) — hub task 342, accepted 19 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Restated 18 Nov 2026 (hub task 191, `CONCRETE_QUESTION_ON`): `QuestionOnT model_base (fun w => w.prob = pathProb ∧ w.c.g.Simple) .finite×4`; class met (`Problems.met_path_base`). Was PROVED as the plain `Question` with witness `leafProblem` (kept as `Proofs.question_base`). Proof route: `lone_agent_fails` (a lone agent cannot tell the 3-cycle from the centre of the path of `2T + 3` nodes), plus `pathG` simple and `≃g pathGraph`. |
| 2 | `base` | `obligation_optimal_memory_base` | `QuestionOnT` (concrete) | [—] | the same proposition as row 1 | PROVED (`RestatedProofs.obligation_optimal_memory_base`) — hub task 342, accepted 19 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | As row 1 (hub task 191). |
| 3 | `base` | `obligation_optimal_time_base` | `QuestionOnT` (concrete) | [Fraigniaud2017Decidability] | no algorithm decides `path`, none decides `tree`, none decides `#nodes`, on simple graphs | PROVED (`RowsBase.obligation_optimal_time_base`) — hub task 412, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Conjunction of three `QuestionOnT` over `model_base` (p.4); classes met (`Problems.met_{path,tree,nodes}_base`). |
| 4 | `base` | `open_base_deciding_agents_0` | open (text) | [Fraigniaud2017Decidability] | least information about `k` to reconstruct the configuration | NOT STATED | `OPEN_NOT_STATED` (hub task 191): "minimal information" has no measure in the model; was `True`. |
| 23 | `verification` | `obligation_lb_Bampas2018Mobile_verification_0` | closed Prop (concrete) | [Bampas2018Mobile] | Prop. 7 p.23: `teamsize ∉ MAV ∧ teamsize ∉ co-MAV` over `axes_verification` | PROVED (`RowsVerification.obligation_lb_Bampas2018Mobile_verification_0`) — hub task 6905, accepted 24 Dec 2026, Lean e1ae0ea86; booked by the coordinator 24 Dec 2026. Caveat: no generated model; the row is a closed proposition over the hand-written axes `axes_verification` with the goal `MAV`, does not read `M`, and is proved for every `M` with the assumptions of the variant; that `teamsize` is decidable is NOT STATED. Earlier: STATED ONLY; proof submitted 24 Dec 2026 (hub task 6905: `RowsVerification.obligation_lb_Bampas2018Mobile_verification_0`, MobilityMatters/Survey/DecidingAgents/Rows/Verification.lean; independent automated review ok; accepted 24 Dec 2026, Lean e1ae0ea86; model not bound yet, so not booked) | Hub task 193 (ruling of 18 Nov 2026, R1; finishes #67 step 2b): stated over the hand-written model `axes_verification` with the goal `MAV` (`CONCRETE_QUESTION_ON`); generic signature, the proposition does not read `M`. `teamsize ∈ Δ01` REPORT-ONLY. |
| 5 | `verification` | `obligation_optimal_memory_verification` | closed Prop (concrete) | [Bampas2018Mobile] | the same statement as the lb row (row 23), not a separate result | PROVED (`RowsVerification.obligation_optimal_memory_verification`) — hub task 6905, accepted 24 Dec 2026, Lean e1ae0ea86; booked by the coordinator 24 Dec 2026. Caveat: no generated model; the row is a closed proposition over the hand-written axes `axes_verification` with the goal `MAV`, does not read `M`, and is proved for every `M` with the assumptions of the variant; that `teamsize` is decidable is NOT STATED. Earlier: STATED ONLY; proof submitted 24 Dec 2026 (hub task 6905: `RowsVerification.obligation_optimal_memory_verification`, MobilityMatters/Survey/DecidingAgents/Rows/Verification.lean; independent automated review ok; accepted 24 Dec 2026, Lean e1ae0ea86; model not bound yet, so not booked) | Hub task 193 (R2, Q4): "impossible whatever the memory" is "no program at all" (programs have states `ℕ`). |
| 6 | `verification` | `obligation_optimal_time_verification` | closed Prop (concrete) | [Bampas2018Mobile] | `teamsize ∉ MAV` (Prop. 7 p.23): some decidable problem cannot be verified | PROVED (`RowsVerification.obligation_optimal_time_verification`) — hub task 6905, accepted 24 Dec 2026, Lean e1ae0ea86; booked by the coordinator 24 Dec 2026. Caveat: no generated model; the row is a closed proposition over the hand-written axes `axes_verification` with the goal `MAV`, does not read `M`, and is proved for every `M` with the assumptions of the variant; that `teamsize` is decidable is NOT STATED. Earlier: STATED ONLY; proof submitted 24 Dec 2026 (hub task 6905: `RowsVerification.obligation_optimal_time_verification`, MobilityMatters/Survey/DecidingAgents/Rows/Verification.lean; independent automated review ok; accepted 24 Dec 2026, Lean e1ae0ea86; model not bound yet, so not booked) | Hub task 193 (R3, Q2): `teamsize` instantiates "some decidable problem"; `teamsize ∈ Δ01` is REPORT-ONLY (computability is outside the model, F2). |
| 7 | `verification` | `open_verification_deciding_agents_0` | open (concrete) | [Bampas2018Mobile] | §8 p.33: some problem in `MAVid` (identifier-dependent certificates) but not in `MAV` | STATED ONLY (OPEN question, stated with `MAVid`, `Survey/DecidingAgents/VerificationIds.lean`) | Hub task 193 (R4, Q3 option A); `MAV ⊆ MAVid` is `mav_imp_mavid` (PROVED); partial result for a single agent: `mavid_imp_mav_single` (PROVED, `VerificationIdsOpen.lean`, hub task 348; it does not settle the question). Follow-up: decide whether the strict inclusion is trivial over the engine's iso-closed problems. |
| 8 | `verification` | `open_verification_deciding_agents_1` | open (text) | [Bampas2018Mobile] | §8 p.33: verification under the promise `k ≤ 2` | NOT STATED | `OPEN_NOT_STATED` (hub task 193, R5): a characterization of a promise class; the strict-inclusion form is trivial (witness: the problem "k ≤ 2"). |
| 9 | `known-team` | `obligation_Fraigniaud2017Decidability_known_team_0` | `Claim` (time finite) | [Fraigniaud2017Decidability] | two or more agents that know `k` decide every problem | PROVED (`RowsKnownTeam.obligation_Fraigniaud2017Decidability_known_team_0`) — hub task 413, accepted 21 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | Needs rendezvous with growing guesses, then map drawing with the other agents as a movable token (Claims 3.3–3.4). Large. |
| 10 | `single` | `obligation_lb_Fraigniaud2017Decidability_single_0` | `QuestionOnT` (concrete) | [Fraigniaud2017Decidability] | no lone agent decides `path` on the simple graphs of the variant | PROVED (`RestatedProofs.obligation_lb_Fraigniaud2017Decidability_single_0`) — hub task 342, accepted 19 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | As row 1 over `model_single` (`Problems.met_path_single`); the plain `Question` is `Proofs.question_single`. |
| 11 | `single` | `obligation_optimal_memory_single` | `QuestionOnT` (concrete) | [—] | the same proposition as row 10 | PROVED (`RestatedProofs.obligation_optimal_memory_single`) — hub task 342, accepted 19 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | As row 10. |
| 12 | `single` | `obligation_optimal_time_single` | `QuestionOnT` (concrete) | [Fraigniaud2017Decidability] | no lone agent decides `path`, `tree` or `#nodes` on simple graphs | PROVED (`RowsSingle.obligation_optimal_time_single`) — hub task 414, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | As row 3 over `model_single`. `#nodes` for a lone agent confirmed (hub task 192 ruling, 18 Nov 2026): p.14 "#nodes ∉ MAD1^quotient … (e.g., cycles)" with MAD1 ⊆ MAD1^quotient (Thm 4.2 p.13) gives #nodes ∉ MAD1 (`C_m` vs `C_2m`, m ≥ 3). |
| 13 | `single` | `open_single_deciding_agents_0` | open (text) | [Fraigniaud2017Decidability] | combinatorial characterisation of what a lone agent decides | NOT STATED | `OPEN_NOT_STATED` (hub task 191): a characterisation is not a proposition of the model; was `True`. |
| 14 | `single` | `open_single_deciding_agents_1` | open (text) | [Fraigniaud2017Decidability] | is lone-agent decidability decidable | NOT STATED | `OPEN_NOT_STATED` (hub task 191): a `Problem` carries no Turing machine (D3); was `True`. |
| 15 | `single-size` | `obligation_lb_Fraigniaud2017Decidability_single_size_0` | `∃ H` `QuestionOnT` (concrete) | [Fraigniaud2017Decidability] | for some valid, connected, simple `H`, no lone agent that knows `n` decides `isoProb H` on simple graphs | PROVED (`RestatedProofsSingle.obligation_lb_Fraigniaud2017Decidability_single_size_0`) — hub task 346, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY; proof submitted 20 Nov 2026 (hub task 346: `obligation_lb_Fraigniaud2017Decidability_single_size_0`, `MobilityMatters/Survey/DecidingAgents/RestatedProofsSingle.lean`; independent automated review ok; coordinator acceptance pending) | Restated (hub task 192, ruling Q2 of 18 Nov 2026; was PROVED in the plain `Question` shape, kept as `Proofs.question_single_size`, no claims row). One proposition for rows 15-17 (`CONCRETE_QUESTION_ON`). Witness for the re-proof: `trianglesG` vs `hexG` (Fig 1(c),(d); `Proofs.equal_size_simulation`; simple: `Previews.deciding_agents.triangles_simple`, `hex_simple`). Class met: `Problems.met_iso_single_size`, `Previews.deciding_agents.restated_single_size_met`. |
| 16 | `single-size` | `obligation_optimal_memory_single_size` | `∃ H` `QuestionOnT` (concrete) | [—] | the same proposition as row 15 | PROVED (`RestatedProofsSingle.obligation_optimal_memory_single_size`) — hub task 346, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY; proof submitted 20 Nov 2026 (hub task 346: `obligation_optimal_memory_single_size`, `MobilityMatters/Survey/DecidingAgents/RestatedProofsSingle.lean`; independent automated review ok; coordinator acceptance pending) | As row 15 (hub task 192). |
| 17 | `single-size` | `obligation_optimal_time_single_size` | `∃ H` `QuestionOnT` (concrete) | [Fraigniaud2017Decidability] | the same proposition as row 15 | PROVED (`RestatedProofsSingle.obligation_optimal_time_single_size`) — hub task 346, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY; proof submitted 20 Nov 2026 (hub task 346: `obligation_optimal_time_single_size`, `MobilityMatters/Survey/DecidingAgents/RestatedProofsSingle.lean`; independent automated review ok; coordinator acceptance pending) | As row 15 (hub task 192). |
| 18 | `single-size` | `open_single_size_deciding_agents_0` | open (text) | [Fraigniaud2017Decidability] | is it decidable whether a lone agent that knows `n` decides `Π` | NOT STATED | `OPEN_NOT_STATED` (hub task 192): a `Problem` carries no Turing machine (D3); was `True`. |
| 19 | `single-map` | `obligation_Fraigniaud2017Decidability_single_map_0` | `ClaimTOn` (concrete, simple graphs) | [Fraigniaud2017Decidability] | a lone agent with a map decides every problem on simple graphs | NEGATION PROVED (`RestatedProofsSingle.refuted_obligation_Fraigniaud2017Decidability_single_map_0`) — REFUTED: SOURCE ERROR, arXiv v1 Thm 4.3; the negation of the generated row, against arbitrary programs, on `mapCheckG` with `rootChordProblem`; the agent's knowledge is the map only, no start node (`RestatedProofsSingle.knowOf_single_map`, `knowOf_single_map_of_graph`). Hub task 346, accepted 20 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; accepting commit 94c498a9). Earlier: STATED ONLY, flagged REFUTED: SOURCE ERROR (hub task 192) | Restated on simple graphs (hub task 192, ruling Q1 of 18 Nov 2026; `CONCRETE_QUESTION_ON`). Thm 4.3 "MAD1^map = Δ1" fails in the paper's own model: view-equivalent starts need not be automorphic. Witnesses: `mapCheckG` + `rootChordProblem` (`Proofs.mapCheck_no_uniform_decision`; simple: `Previews.deciding_agents.mapCheck_simpleG`) and the 6-node prism with self-paired ports (each port a perfect matching; port-preserving automorphisms {id, (01)(24)(35)}, so 2 ∉ orbit(0); contract #192, coordinator brute-force check). Class met: `Problems.met_simple_single_map`. The JPDC 2017 version is to be checked before the survey is corrected. |
| 20 | `single-whiteboards` | `obligation_Izumi2022Deciding_single_whiteboards_0` | none (text) | [Izumi2022Deciding] | one bit of memory and `O(1)`-bit whiteboards decide what an `O(n)`-bit agent decides in polynomial time | NOT STATED | `RESULT_NOT_STATED` (hub task 192, ruling Q3 W-a): no model; a whiteboard engine is a follow-up task (shapes: at most 1 bit; ∃ p per problem). Survey memory should read "at most 1 bit". |
| 21 | `single-whiteboards` | `obligation_lb_Izumi2022Deciding_single_whiteboards_0` | none (text) | [Izumi2022Deciding] | zero bits do not suffice | NOT STATED | `RESULT_NOT_STATED` (hub task 192): no model. The earlier `Needs bits 1` shape was wrong (every 0-bit algorithm on every instance); the source is Parity ∉ PAGT(0, Θ(1)) (Thm 2 / Lemma 4 p.16), a `QuestionOnT` on parity for the future engine. Source gap: Lemma 4 cites [Cohen2008Label] §4 (pre-assigned read-only colours) for writable zero-initialised whiteboards without arguing the transfer. |
| 22 | `single-whiteboards` | `obligation_optimal_memory_single_whiteboards` | none (text) | [Izumi2022Deciding] | exactly one bit | NOT STATED | `RESULT_NOT_STATED` (hub task 192): rows 20 and 21. |

## The open rows, by value per effort

1. ~~**Routing**~~: done (rows 1–3 and 10–12 are PROVED over the generated models).
2. **Rows 15–17**: restated over `isoProb H` (hub task 192); re-prove from Theorem 4.3’s equal-size pair (`Proofs.equal_size_simulation`, the old `question_single_size`).
3. **Row 19**: prove the refutation `¬` of the restated row from `mapCheck_no_uniform_decision` (simple witness `mapCheck_simpleG`); check the JPDC 2017 version.
4. **Rows 5–6** (medium, after an engine change): certificates, then Proposition 7.
5. **Row 9** (large): rendezvous with unknown `n`, then map drawing.
6. **Rows 20–22** (large, NOT STATED since hub task 192): a whiteboard engine with a bit-level memory measure, then restate.

## Generator switch — 6 Nov 2026: the team comes from the instance

The assembler (`Assemble/DecidingAgents.lean`) already put the team in the instance
(`team w := w.c.k`, `agents _ := 0`); it now also sets `teamAt _ w := w.c.k`, the field the
team-from-instance shapes read, and the generated `model_<variant>_teamAt` checks it
(`scripts/generate_models.py`, `NATIVE_TEAM_FAMILIES`). The generated obligations are now
`ClaimT` and `QuestionT` (`scripts/formalize.py`, `native_team_shape`). The team class of every
row is every admitted team (`Bound.finite`): the axis `team` of the variant already fixes the
admitted teams (`unknown`: `k ≥ 1`; `single`: `k = 1`; `known`: `k ≥ 2`, told to the agents),
and the sources ([Fraigniaud2017Decidability], [Izumi2022Deciding]) restrict them no further.
The memory lower bound `Needs M (fun alg w => M.bits alg w) 1` (row of
[Izumi2022Deciding]) does not read the team and is kept as it was.

Every booked row keeps its status: the nine impossibilities of the variants `base`, `single`
and `single-size` keep their names in `Survey/DecidingAgents/Proofs.lean` and are rebound
through `QuestionT_finite_iff_Question`; their non-vacuity witnesses (`base_met`,
`single_met`, `single_size_met`) are unchanged.
