# W5: Dobrev's two-agent map protocol with O(n log n) moves

## 0. Status (6 Nov 2026)

**Done.**  Both target rows are proved over the generated model `model_async_map`:

* `black-hole-search.obligation_Dobrev2006Searching_async_map_0` — `GeneratedMapLogMoves.result_async_map`;
* `black-hole-search.obligation_optimal_time_async_map` — `GeneratedMapLogMoves.optimal_time_async_map`,
  **qualified**: the generator states it as the same upper-bound `Claim`, so only the
  `O(n log n)` half is proved; the `Ω(n log n)` half is not stated.

`#print axioms` of both: `propext`, `Classical.choice`, `Quot.sound`.  No `sorry`, no
`native_decide`.  This is a formal verification of a known result (Dobrev, Flocchini,
Prencipe, Santoro 2006, Theorem 5.3, upper bound), not a new result.

## 1. Model

`model_async_map` (`Assemble/BlackHole.lean`) uses `GraphInst`: a finite, simple
(`NoLoops`), 2-connected (`TwoConnected`) port-labelled graph with a safe home base `h`. The
agents have the map, and the nodes have whiteboards with atomic read-and-write. The black hole
`b ≠ h` is arbitrary, and executions follow any fair asynchronous schedule. An algorithm
(`MapAlgo`) is a protocol for every instance. Its cost (`CostBoundWith .async`) is the number of
moves (`movesBefore`: traversals of links) before a solved configuration. The bound must hold
for every `b` and every fair schedule. Scheduler waiting time is not counted. The rows ask for
two agents and `Bound.bigO (n · Nat.log2 n)`.

## 2. Literature

| Source | Model | Result | Relevance |
|---|---|---|---|
| Dobrev, Flocchini, Prencipe, Santoro, *Searching for a black hole in arbitrary networks*, Distrib. Comput. 2006, §5 (local PDF) | asynchronous, whiteboards, two agents at a safe home base, complete topological knowledge, 2-connected graph | Algorithm 3 *CompleteKnowledge* with Algorithm 4 *PartitionC*; Lemma 5.2 (connected partition); Theorem 5.3: `O(n log n)` moves, optimal by the ring lower bound of Dobrev et al. 2007 | the source of the protocol and of the upper bound proved here |
| Repository: `Papers/ConnectedPartition.lean` | any graph with the avoidance form of 2-connectivity | Lemma 5.2 (`exists_partition`, `dobrev_lemma_5_2`), by one-node extensions | used by every phase split |
| Repository: `Papers/BlackHoleMapTwoAgents.lean` | same model | a qualitative two-agent solver (st-numbering, home round trips) with no `O(n log n)` bound | superseded for the cost row; still used by `optimal_agents_async_map` |

Verdict: the result is the source's. Confidence that the Lean statement matches the row: high.
The model is the repository's generated model, and the cost is moves. The literature check was
not repeated beyond the source and the repository's earlier W5 checkpoint. No novelty is claimed.

## 3. Method: the protocol (a port of Algorithm 3)

The protocol follows the source. Working sets ("parts") are computed by *PartitionC*. When this
is not the first split, the other agent's part contains the node `v` it may be in transit to.
Each agent explores its part by cautious walk along a tour. The agent that finishes first follows
the other agent's trace from the node where the parts were computed, up to that agent's last safe
node. There it computes the next parts, leaves a note, and explores its own new part. The other
agent reads the note when it comes back to that node. When one unexplored node is left, it is the
black hole.

The Lean form (`Papers/BlackHoleMapLogMoves.lean`):

* **Phases** (`PD`) are a function `pd` of a **history** of events `(i, j)`. In an event, agent
  `i` found the first unconfirmed new step `j` of the other agent's route. `pd [] = pd0`, and
  `pd (H ++ [e]) = nextPD (pd H) e`. A phase holds:
  * the explored set `E` (connected, contains `h`);
  * the two parts (their union is `V \ E`; each part is good for `E`);
  * the start node `s` and the in-flight node `y`;
  * one route per agent: a closed walk from `s` inside `E ∪ part`, through its part, with at
    most `2n + 1` nodes (`exists_tour`, built by inserting detours).
* **`nextPD`** adds the finisher's part and the confirmed nodes of the other route to `E`. It
  then splits the rest with Lemma 5.2 at the edge `(R[j], R[j+1])` (`split_exists`). The other
  agent gets `R[j+1]` and `⌊m/2⌋` nodes, and its route starts `R[j], R[j+1]`.
* **Whiteboards** hold the last history written there and a list of confirmations
  `(phase, agent, position)`.
* **Walk**: a step that is not new is one move. A new step is cautious: go, come back, confirm,
  go again. At stages 0 and 2 the agent first **adopts** an event addressed to its position.
* **Chase**: the chaser follows the other route from `s`. It passes non-new steps and confirmed
  new steps. At the first unconfirmed new step it writes `H ++ [(i, j)]` and starts the next
  phase. It stops instead when one unexplored node is left, reporting the port `s → y`.

Local computation is classical (`Classical.choose` on the map): the model charges moves, not
computation. No claim of polynomial local computation is made.

## 4. Result

### The balanced-phase invariant (`InvH HG c`), as proved

1. `PhInv`: for every prefix `HG[..k]`:
   * `b ∈ U(P_k)`, and `2^k (|U(P_k)| − 1) ≤ n − 2`;
   * `PDOK P_k` when `|U(P_k)| ≥ 2`;
   * each event `HG[k]` is valid (`EvOK`: a new step whose positions up to it avoid `b`, and
     `b` is in the other part);
   * for `k ≥ 1`, `y(P_k) ∈ U(P_k)` and `s(P_k)` is adjacent to `y(P_k)`.

   It is preserved by `phInv_snoc`: the confirmed nodes were visited alive, and
   `|U'| ≤ |part_o| ≤ ⌈|U|/2⌉`.
2. `BdOK`:
   * board histories are prefixes of `HG`;
   * a confirmation `(k, a, t)` has `k ≤ |H_a|`, and `route_a(P_k)[t+1] ≠ b`;
   * if `k = |H_a|` and `a` walks, then `t < pos_a`.
3. `AgCur` (history `= HG`):
   * a done agent has `|U| ≤ 1`, stands at `s`, has reported `outp`, and has state
     `(walk, 0, 0)`;
   * otherwise `|U| ≥ 2`;
   * a walking agent has a `WOK`, a chasing agent a `COK`.
4. `AgLag` (history shorter, at most one agent):
   * `HG[k] = (oth i, j)`, and `HG[k'] = (oth i, 0)` for `k < k' < |HG|`;
   * the agent walks, with `pos ≤ j` and `pos < j → stage 0`;
   * the new steps before `j` are behind it;
   * the board at `R[j]` holds exactly `HG`;
   * for every later phase `k'`: `s = R[j]` and `y = R[j+1]`, and, when `|U| ≥ 2`,
     `R[j+1] ∈ part_i` and the route of `i` starts `R[j], R[j+1]`. So the in-flight target of a
     delayed agent stays in its part through any number of phases.

The record `WOK` holds:

* the node is determined by position, stage and status;
* positions up to `p` avoid `b`, and so does `R[p+1]` once it is visited;
* the new steps before `p` are confirmed on their boards;
* the agent dies only at stage 1 going to `R[p+1] = b`.

The record `COK` holds:

* `b` is in the other part;
* positions up to `p` avoid `b`;
* the new steps before `p` are confirmed.

### Theorems (`Papers/BlackHoleMapLogMoves.lean`)

* `avoidReach_of` is the bridge from `NoLoops`/`TwoConnected` to `AvoidReach (sg G) S Sᶜ`
  for every `S ∋ h`. Related lemmas: `sg_adj`, `conn_union`, `exists_tour`.
* `split_exists`, `pd0_spec` and `next_spec` show that every phase is well formed.
* `phInv_nil`, `phInv_snoc` and `length_le_log` give halving and `|HG| ≤ log₂ n + 1`.
* The action cases are `good_walk_here`, `good_adopt`, `good_walk_end`, `good_walk_conf`,
  `good_chase_here`, `good_chase_move`, `good_event` and `good_transit`. They give
  `good_step`, `inv_step`, `inv_init` and `inv_run`.
* `solved_of`: in a final configuration not both agents are dead. A dead agent's target lies in
  its own part of the current phase, and the parts are disjoint. Every survivor has stopped in
  the last phase, where `U = {y} = {b}`.
* `phi_step`, `mu_le`, `moves_le_phi`, `terminates` and `solves_log_moves`:
  * every action of an unfinished agent raises `μ = |H|·(16n+16) + (position measure)`, or kills
    the agent;
  * every move raises it;
  * `μ ≤ (log₂ n + 2)(16n + 16)`.
* **`two_agents_solve_log_moves`** (coded protocol `logProtocolCoded G h`): every fair execution
  reaches `Solved` with at most `2 (log₂ n + 2)(16 n + 16)` moves. Its qualitative corollary is
  `two_agents_solve_log`.

### Rows (`Survey/BlackHoleSearch/GeneratedMapLogMoves.lean`)

* `logAlgo` is `MapAlgo` with protocol `logProtocolCoded w.G w.h` and team 2.
  `logAlgo_solves` and `logAlgo_cost` (`CostBound … (moveBound n)`) hold on every instance.
  `moveBound_le` gives `moveBound n ≤ 192 · n · log₂ n` for `n ≥ 2`.
* `result_async_map`: the `Claim` with 2 agents, `C = 192`, and the triangle as admitted
  instance.
* `optimal_time_async_map := result_async_map`, which proves the upper half only.

## 5. Checks

All three builds below exited with code 0, with no errors and no `sorry`. The warnings left are
deprecation warnings for `if_pos`/`if_neg`/`dif_pos`.

* `lake build MobilityMatters.Papers.ConnectedPartition`
* `lake build MobilityMatters.Papers.BlackHoleMapLogMoves`
* `lake build MobilityMatters.Survey.BlackHoleSearch.GeneratedMapLogMoves`

`#print axioms` of `result_async_map` and `optimal_time_async_map` is
`[propext, Classical.choice, Quot.sound]`. No full library build was run. No experiments were
needed.

## 6. Caveats

* The **review of the invariant is the Lean proof**: every clause of §4 is a field, and every
  action is checked against it by the kernel. No separate human or agent review was done.
* **Differences from the source**:
  * The source traverses a spanning tree `T_a` of the working set. Here a closed walk of
    `E ∪ part` from `s` is used, with at most `2n + 1` nodes; it is `O(n)` either way.
  * The source's "trace of b" and "last safe node" are made concrete by confirmations written
    on the whiteboards during cautious steps.
  * Several consecutive phases can end while the other agent is delayed. The source's sentence
    "`G_b` is the subgraph containing `v`" then needs the chain clause of `AgLag`.
* The bound counts moves only. Partitions and tours are computed classically from the map.
* The cost bound `2 (log₂ n + 2)(16n + 16)` is not optimised.

## 7. What remains open

* The `Ω(n log n)` half of `optimal_time_async_map` is not stated by the generator. The source
  derives it from the ring lower bound of Dobrev et al. 2007. The row stays qualified until that
  statement is repaired and proved.
* The tokens-map sibling (`Flocchini2012PingPong_tokens_map_0`) is not addressed. It needs its
  own marking simulation.
* Imports to add to `MobilityMatters.lean`: `MobilityMatters.Papers.BlackHoleMapLogMoves` and
  `MobilityMatters.Survey.BlackHoleSearch.GeneratedMapLogMoves`.
