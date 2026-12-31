# FIFO links and serialised arrivals for Shibata's static ring: the smallest engine change

10 November 2026, fix-queue lane.  This is a design only: no Lean was written, and item 13 was not
started.  Sources: the tracker `verify/survey/uniform-deployment-graphs.md` (rows 3–4, "static
log-memory checkpoint" and "Static-ring asynchronous engine"), commit `3888463c`
(`Survey/UniformDeploymentGraphs/StaticLogMemory.lean`), the scaffold
`Assemble/UniformDeploymentAsync.lean` (103 lines, imported by nothing), and piece C of
`proof/patches/fix-queue-iiti-partial-2026-11-07.patch` (`UDEPLOY_EVENT_MODELS`, dropped on
10 Nov 2026 with the rest of item 13).

## 1. What the atomic engine lacks

`Assemble/UniformDeployment.lean` runs `Conf.next`: in one step every activated agent reads the
same old configuration, then all of them move at once, and a move is instantaneous.  For rows 3–4
(`obligation_Shibata2018Uniform_static_ring_1`, `…_1_moves`: `O(log n)` bits, `O(n log k)` time,
`O(kn)` moves) [Shibata2018Uniform] §2 and §3.2 need four things this engine does not have:

1. **Agents in transit, in FIFO links.**  There is no transit state, so there is no order of
   arrival to preserve.
2. **Serialised atomic actions.**  The source's followers claim vacant targets because arrivals
   come one at a time.  `Conf.next` lets several agents act on one configuration
   (`StaticLogMemory.colocated_step_eq`).
3. **Local messages.**  The leader sends `tBase` to the agents at its node.  `View` has only
   `token`, `agents` and `blocked`, and there is no inbox.
4. **Ideal time per agent.**  `RoundsBy` counts rounds of activations.  With FIFO queues, a round
   must end only when every queued agent has arrived.

## 2. The change: a second model for the same variant (recommended)

Extend the scaffold `Assemble/UniformDeploymentAsync.lean`.  Do not modify `UniformDeployment.lean`.
About 300–400 lines of definitions and basic lemmas:

* **Configuration**: as in the scaffold (`location : Fin k → Option (ZMod n)`, one FIFO queue
  per directed edge, `state`, `inbox : Fin k → List Msg`, `token`).  The variant is
  unidirectional (`axes_static_ring.direction = .directed`), so only the clockwise queue
  `p → p + 1` is ever used.
* **Program** `AAlgorithm`: `states n k`, a message alphabet `msgs n k`, `init`, `halted`, and
  `step n k : Fin states → AView → Fin states × Option (Fin msgs) × Bool` (new state, broadcast,
  move).  `AView` holds the token bit of the node, the number of **resident** agents at the node,
  and the agent's inbox.  Knowledge masking reuses `UAlgorithm.knowing`'s idea.
* **Events**, one agent each, so actions are serialised:
  * `act i`: a resident, non-halted agent looks, computes, clears its inbox, appends its message
    to the inboxes of the other residents of its node, and, on a move, joins the tail of the
    queue (`depart`);
  * `arrive p`: the **head** of the queue of `p` reaches `p + 1` and takes its action there in the
    same event (atomic arrival and action, `arrive` followed by `act`).

  On a disabled event nothing changes.
* **Initial configuration**: every agent resident on its home, with an empty inbox, and the tokens
  on the homes from time 0, as in the atomic engine.  This encodes the source's condition that no
  home is visited before its owner has released its token; it must be checked against §2 when the
  engine is written.
* **Fairness and time.**  `served u i` holds when event `u` is `act i` with `i` resident, or an
  arrival that delivers `i`.  An execution is fair when every agent is served infinitely often.
  `ERoundsBy` is `RoundsBy` with "every agent served since the round began" in place of "every
  agent activated", so a queue of `q` agents drains within one round (ideal time).  Moves count
  the arrival events.
* **Model** `UniformDeploymentAsync.assemble ax g`.  It has the same `World := UInstance`,
  `InstanceOk`, `size`, `team`, `teamAt` and `assumptions` as `UniformDeployment.assemble`.
  `Solves` says that every fair execution reaches `Done` (all agents resident, `Deployed`, all
  halted).  `time` and `moves` are the least bounds, with `timeBounded` and `movesBounded`.
  `bits := ⌈log₂ states⌉ + ⌈log₂ msgs⌉`, so that one received message is stored in memory.  Whether
  the inbox itself counts towards memory is a decision for the coordinator: the source's
  `O(log n)` bounds the agent's memory.
* **Generator**: re-apply piece C of the 7 Nov patch unchanged.  `generate_models.py` then emits
  `model_static_ring_fifo := UniformDeploymentAsync.assemble axes_static_ring familyGoal`
  together with `_assumptions` (by `decide`) and `_teamAt`, beside `model_static_ring`.  This is
  the precedent of `UDEPLOY_KNOWLEDGE_MODELS`.  `formalize.py` needs no change, because the
  obligations are generic in `M`.  Only `Survey/UniformDeploymentGraphs/Models.lean` is
  regenerated.  The source has `k ≥ 2`, so exclude `k = 1` with `.excluding (teamAtLeast 2)`, as
  `model_dynamic_ring_almost_knows_n` does, and say so in the table.
* **Booking**: rows 3–4 are restated over `model_static_ring_fifo` in the tracker.  The other rows
  stay on `model_static_ring`.

## 3. Existing proofs touched

**With the recommended change: none.**  No existing definition changes.  The new model is
additive, and rows 1, 2, 5–8 keep their model and their proofs.  The regenerated
`Models.lean` gains declarations only, so its importers recompile but do not break.  Those
importers are `Proofs.lean`, `MovesRows.lean`, `Solver.lean`, `DynamicSolver*.lean`,
`Impossibility.lean`, `MoveCertificate.lean`, `Places.lean`, `DynamicSelection.lean` and
`StaticLogMemory.lean`.  The coordinator adds the import of the engine to `MobilityMatters.lean`.

**If instead the variant's own model were switched to the event engine**, every static-ring
proof would have to be re-proved, or carried over by a simulation theorem that does not exist:

* `Proofs.obligation_Shibata2018Uniform_static_ring_0` (through `static_claim_assembled`, from
  `Solver.solver`);
* `Proofs.obligation_Shibata2018Uniform_static_ring_0_moves` (through
  `MovesRows.static_moves_claimT`);
* `Proofs.obligation_lb_Shibata2018Uniform_static_ring_1` (through
  `needsOmegaTime_size_assembled` and `Solver.time_lower`);
* `Proofs.obligation_optimal_time_static_ring`;
* `Proofs.not_question_static`;
* `StaticLogMemory.colocated_view_eq` and `colocated_step_eq`, which are statements about
  `Conf.next`.

The simulation is not routine: transit states and serialised arrivals are not runs of
`Conf.next`.  The dynamic variants are synchronous and stay on the atomic engine in either case.

## 4. Caveats for the coordinator

* Rows 1–2 are booked PROVED over the atomic engine.  The source of row 1 uses the same FIFO
  model as rows 3–4.  Neither adversary contains the other: the atomic engine has simultaneous
  activations and no transit, while the event engine has transit and serialised actions.  So
  rows 1–2 are not proved in the source's semantics either.  This design does not change their
  booking; it only makes the source's semantics available.
* After the engine come the source's Algorithms 2–3 (selection by halving, then deployment with
  `tBase` messages), with an `O(log n)` memory bound that includes message storage and with the
  `O(n log k)` and `O(kn)` bounds.  That is a paper-scale proof (N2 of
  `proof/replan-2026-11-06.md` §4.2), not part of the engine change.

## 5. Implementation (10 November 2026, fix-queue lane): engine, routing, and the proof plan of rows 3–4

### 5.1 Engine and routing (done)

`Assemble/UniformDeploymentAsync.lean` is the engine of §2 above, rewritten from the scaffold
after the source's §2.1 was recovered (`scratch/udeploy-fifo/Shibata2018Uniform-excerpts.txt`:
the 6 Nov lane's cached fetch of `RECN_2018-53.pdf`; the Kyutech repository is down for
maintenance since 28 Oct 2026).  Differences from §2 of this design, all from the source:

* the view is (token on the node, **some other agent staying** at the node, the inbox) — the
  source's tests are "a node with a token but with no agent" and "no agent staying at the
  current node"; strong multiplicity is not given (weaker agents: safe for an upper bound);
* the schedule is a sequence of agents, fair when every agent appears infinitely often (the
  source's definition); an agent behind the head of its queue does nothing when scheduled;
  `fair_served` proves that every agent is then served infinitely often;
* the initial configuration puts every agent **in the queue of its home link** (the source's
  "incoming buffer of its home node"), so its first action happens at home before any visit;
* time = rounds of services (`ERoundsBy`); moves = departures; memory = `⌈log₂ states⌉ +
  ⌈log₂ msgs⌉`; `ADone` = all staying, deployed, all halted.

Generator: `UDEPLOY_EVENT_MODELS` emits `model_static_ring_fifo` beside `model_static_ring`;
`k = 1` is **not** excluded (the agents know `k`; a lone agent halts at once).

### 5.2 The algorithm `LogDeploy` (`Survey/UniformDeploymentGraphs/LogDeploy/Defs.lean`)

Algorithms 2–3 of the source with three changes (barrier circuit, targets in the message,
circuits counted in edges), described in the file's header.  `astep` is the program on
abstract states `AS = (phase, circuit j, LapRec)`; `logDeploy` numbers the bounded states
`LS n` (12 fields, `84 (n+1)^8` states) and the messages `0..n`.  A randomized check of exactly
this program in the event semantics (`scratch/udeploy-fifo/sim.py`): 6210 fair executions,
`n ≤ 12`, every `k`, all uniform, at most `2.71 kn` moves.

### 5.3 The ideal run and its pure lemmas (`LogDeploy/Ideal.lean`)

`act H j` (active homes of circuit `j`, `act H 0 = H`), `finalLap`, `leaders`, `elimLap`,
`lapFold` (the record computed with the ideal views), `leaderOf`, `rankOf`, `target`,
`finalPos`.  Needed: gap facts; `act` antitone, nonempty, `⊆ H`; halving
(`2 |act (j+1)| ≤ |act j|` before the last circuit, so `2^finalLap ≤ k` and
`Σ_{j ≤ finalLap} |act j| ≤ 2k`); the fold characterisation (`lapFold … n` decides
leader/next/follower exactly as `Identical`/`Survives`, and its `own` is the ID); the leaders are
periodic (`|L| · d₀ = n`, `|L| · (f₀ + 1) = k`); the inform walk meets the `f₀` followers of the
segment in rank order, then the next base; `stepsMsg` reaches the target; `finalPos` is injective
on `H` with a uniform image.

### 5.4 The invariant (`LogDeploy/Invariant.lean`)

Notation: `h_i = start i`, `U_i = val h_i + arrivals_i` (the unrolled index of the node the agent
is heading to; `toward h_i` initially).  S-phases = `start, lap, barrier` (the agents that move
in the selection and the barrier).  The invariant of a reachable configuration:

* **(Q)** `QueuesOk` (engine).
* **(S)** each agent's abstract state and place are the ideal ones for its phase:
  `start`: `toward h`, initial state, empty inbox;
  `lap` circuit `j`, `s` edges walked: `h ∈ act H j`, `j ≤ finalLap`, record `lapFold n H (act H j) h s`,
  `toward (h + s + 1)`, `s < n`;
  `follower`: `h ∉ leaders`, `j = elimLap h`, `stays h`;
  `barrier` `s`: `h ∈ leaders`, `toward (h + s + 1)`, `own = ID`;
  `inform` `δ, t`: `h ∈ leaders`, `t = tokCount H h δ`, `δ < gap`, `toward (h + δ + 1)`, `own = ID`;
  `deploy` `r ≥ 1`: `toward (target - r + 1)`;
  `halt`: `stays (finalPos h)` (and `k = 1` or the deployment has begun).
* **(O1, O2)** for S-phase agents `i, j` with `val h_i < val h_j`:
  `U_i ≤ U_j`, and `U_i = U_j →` `j` is ahead of `i` in their common queue;
  `U_j ≤ U_i + n`, and `U_j = U_i + n →` `i` is ahead of `j`.
  Preserved by an arrival (`U` grows by one, the agent was the head, it joins the tail).
* **(O3)** for an S-phase agent `i` and a follower `o` (stopped at the end of circuit
  `j_o = elimLap o`, `F_o = val h_o + (j_o + 1) n`):
  `val h_i < val h_o → U_i > F_o - n` and `val h_o < val h_i → U_i > F_o`.  Established from
  O1/O2 when `o` stops (it is the head of its queue), preserved because `U_i` only grows.
* **(B) Barrier**: if some agent is in `start` or `lap`, no agent is in `inform`, `deploy`, or
  `halt` (for `k ≥ 2`), and every follower's inbox is empty.  When a leader ends its barrier
  circuit (`U = val h + (finalLap + 2) n`), O1/O2 contradict any agent still in `start`/`lap`
  (`U ≤ val h' + (finalLap + 1) n`).
* **(M) Messages**: a non-follower, non-halted agent has an empty inbox; a follower `o`'s inbox
  is `[]` until its leader's inform walk has passed `h_o`, then `[stepsMsg … (rankOf o) (back o)]`.

**The read lemma** (the heart; source: "it is obvious"): when an agent in circuit `j` arrives at
`v = h_o` (`v ≠` its home), some other agent stays at `v` iff `o ∉ act H j`.  Proof: staying agents
are followers at their homes (B excludes halted ones); if `o ∉ act H j` and `o` were still in an
S-phase, O1/O2 with the arriving agent at the head of the queue give a contradiction; if
`o ∈ act H j` and `o` were a follower, O3 gives `j ≤ j_o`, i.e. `o ∉ act H j`, contradiction.

### 5.5 Bounds (`LogDeploy/Bounds.lean`, `LogDeploy/Rows.lean`)

* Progress: an agent in `start/lap/barrier/inform` has made exactly as many arrivals as it has
  been served; so every leader has halted after `(finalLap + 2) n + 1` services, and a follower
  halts within `n` services after its message.  With `served_count_of_rounds` and the split of
  rounds: `ADone` after `(finalLap + 3) n + 3 ≤ 5 n log₂ k + 3` rounds (`k ≥ 2`), `1` round for
  `k = 1`.
* Moves: `Σ_j |act j| · n` (circuits) `+ |L| (2n)` (barrier, inform) `+ k n` (deploy) `≤ 5kn`.
* Memory: `⌈log₂ (84 (n+1)^8)⌉ + ⌈log₂ (n+1)⌉ ≤ 9 log₂ n + 25`.
