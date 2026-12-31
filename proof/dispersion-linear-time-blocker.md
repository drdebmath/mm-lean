# O(k)-round rooted dispersion in the engine: a blocker (6 November 2026)

Target: item 1 of `proof/next-targets-2026-11-06c.md`. The rows are:
* `dispersion.obligation_Kshemkalyani2025Almost_rooted_2`;
* `dispersion.obligation_optimal_time_rooted`;
* `collaborative-exploration.obligation_Kshemkalyani2025Almost_anonymous_n_agents_1`;
* `collaborative-exploration.obligation_optimal_time_anonymous_n_agents`.

**Status: not proved. All four rows stay STATED ONLY.** No algorithm known to meet the
generated statements can be written in the engine. Neither the suggested parallel-probing
group DFS nor the source's algorithm works (Section 4). The only Lean output is a small
lemma, `UniformMemoryType.uniform_bits_le_type`.

**After widening (6 November 2026, later the same day).** The engine now gives a program an
optional **register** of unbounded size (user decision; route 2 of Section 7, in a more
general form). The memory type that blocked the rows is gone:

* a program (`GraphAgentProgram`, `GraphUniformProgram`) may set `usesReg := true`; its light
  then carries a register `reg : ℕ` (`RegType`, `Graphs/AgentsRound.lean` `AgentLight.reg`),
  which the co-located agents read like the rest of the light, and which holds any finite
  data -- several ports, sibling pointers, counters up to `k` -- under a coding the program
  chooses;
* the measure counts it: `instanceBits` is the old control part (`⌈log₂⌉` of the number of
  (state, data, arrival port) values used) **plus** `registerBits`, the largest register an
  agent holds while it follows the program, in bits (`Nat.size`, the length of its binary
  word); the label is still read-only and not counted;
* an algorithm **solves** an instance only if its register is bounded there
  (`RegBoundedOn`, now the second clause of `graphTask` and `bhTask`): a memory that is
  unbounded on one instance is not a number of bits;
* the old programs are the case `usesReg = false` (the default); their measure is unchanged
  (`registerBits_of_not_usesReg`), and `uniform_bits_le_type` is now stated for that
  constant-memory subclass.

So the four rows are **within the model's reach**: the source's `O(k)` algorithm, with its
`O(log (k + Δ))` bits, can be written as a program with a register, and its memory is
measured faithfully. What remains is the algorithm and its proof (Section 7, route 2, the
porting work); the rows stay STATED ONLY until that is done. The analysis below describes
the constant-memory engine and remains correct for the constant-memory subclass.

## 1. Model

These are the generated statements, read exactly:
* `rooted_2` is `ClaimT model_rooted Bound.finite Bound.finite (bigO log₂(k + D)) (bigO k)`;
* `optimal_time_rooted` is the matching `ThetaBoundTimeT`.

The model is `assembleT axes_rooted familyGoal`, which equals `assembleUniform` because the
knowledge axis is not `bound-n`. It has these features:
* synchronous rounds;
* `k ≤ n`;
* unique labels, read by co-located agents;
* local communication;
* a rooted start;
* no faults.

An algorithm is a `GraphUniformProgram`, and its memory is the light
`AgentLight (Fin dataStates) (Fin D) (Option ℕ)`:
* a fixed number of states and a fixed number of values of data, constant across all
  instances;
* **one** port register `mem.entry`;
* a read-only label.

The view's `entry` is that same register (`AgentsRound.lean`, line 406). So the arrival port
is not free: an agent that must return through the port it came by has to keep that port in
its only register. `instanceBits` counts states × data × register and does not count the
label. Hence every program uses at most `⌈log₂(states · data · (D+1))⌉` bits
(`uniform_bits_le_type`, below).

In short, an engine agent has **one writable port and O(1) writable bits**, plus a free,
read-only, unbounded identifier.

## 2. Literature

| paper | model | result | answers our question? |
|---|---|---|---|
| Augustine–Moses Jr. 2018 | sync, rooted, local | group DFS, O(m) time, O(log n) bits | no: Θ(m) time, which is the `rooted_0` row (proved) |
| Kshemkalyani–Sharma, OPODIS'21 | sync/async, local | O(min(m, kΔ)), O(log(k+Δ)) bits | no: not O(k) |
| Sudo, Shibata, Nakamura, Kim, Masuzawa, DISC'24 / Distrib. Comput. 2025 ([arXiv 2310.04376](https://arxiv.org/abs/2310.04376)) | sync, rooted | O(k log k) with O(log(k+Δ)) bits; O(k) with O(Δ + log k) bits | no: the O(k) version stores a Δ-bit map per settler |
| Kshemkalyani, Kumar, Molla, Sharma 2025 ([arXiv 2503.16216](https://arxiv.org/abs/2503.16216)), the row's source | sync, rooted and general | O(k) with O(log(k+Δ)) bits | no: it keeps ⌈k/3⌉ seekers by leaving DFS-tree nodes empty, covered by **oscillating settlers** that store their home port, up to three target ports and a **sibling pointer**, plus counters up to k. That is several ports per agent, which does not fit one register |
| ICPP'26 brief announcement ([doi 10.1145/3816782.3819188](https://doi.org/10.1145/3816782.3819188)) | async | O(k), O(log(k+Δ)) | same memory class; abstract only |
| Das, Bose, Sau ([arXiv 2008.00701](https://arxiv.org/abs/2008.00701)) | randomized, anonymous | O(log Δ) bits | no: not O(k) |

**Verdict** (moderate–high confidence): no published algorithm achieves O(k) rounds with one
writable port register and O(1) writable bits. This is close to, but not the same as, the
survey's open question `open_rooted_dispersion_0` ("O(k) time with O(log k) bits?"). Our class
has log Δ writable bits and a free identifier.

What I could not access: the full text of the ICPP'26 announcement.

## 3. Method

I analysed the cost of candidate programs against adaptive port labellings. The adversary
simulates the deterministic program and assigns ports as it goes. I then checked the source
algorithm's memory against the engine's type.

## 4. Result

### 4.1 The parallel-probing group DFS is Θ(k log k), not O(k)

The candidate program works as follows:
* The g unsettled agents at the DFS head v probe g distinct ports in one 2-round batch. The
  agent of rank i (by label) probes the i-th unscanned port.
* The batch's return ports stay in the registers, so the scan position can be recovered on
  return.
* The group moves to the first empty neighbour found, or backtracks.

This fits the memory type. Its time is not O(k):
* Take the complete graph K_n with n ≥ k.
* From a rooted start the DFS is a path v_0, v_1, …: every node has an empty neighbour until
  k nodes are settled.
* The adversary numbers the ports of v_d so that ports 0..d−1 lead to v_0..v_{d−1}. Port
  numbers are independent per node, so this labelling exists.
* At v_d there are d settled nodes and g = k − d probers. The first ⌊d/g⌋ batches each meet
  only settled nodes.
* So the time is at least 2·Σ_{d<k} ⌊d/(k−d)⌋, which is Θ(k log k).

This is the Θ(k log k) of Sudo et al.'s first algorithm. It is a lower bound for this
program, not for the problem.

### 4.2 Why the known repairs do not fit one register

* **Recruiting settled neighbours as extra probers (doubling, Sudo et al.).** A recruit must
  remember its way home (one port). A prober must hold its return port during a probe, also
  one port, because the view's `entry` is the register. So a recruit cannot probe without
  losing its way home. Recruiting a settler that is on the DFS stack also needs its parent
  port kept somewhere.

  Even with unlimited memory the doubling costs Θ(1 + log(1 + x/g)) per visit. A backtracking
  chain with g = 1 already makes that Θ(k log k):
  * a path v_1..v_L whose every node is adjacent to a finished block B, with |B| = L = k/3;
  * the ports to B come after the path edge.
* **Keeping ⌈k/3⌉ seekers (Kshemkalyani et al. 2025).** This needs empty DFS-tree nodes that
  oscillating settlers cover. An oscillator covering two siblings through their parent
  already needs two ports: the other sibling's port and its own way back. The re-traversal
  phase needs sibling pointers in addition to parent pointers.

  A plain bouncer on one tree edge does fit: its register alternates between the two
  endpoints' ports. But it costs one agent per stack node, because each stack node's parent
  port must be stored by a dedicated agent. A maximum matching of the finished forest can be
  tiny (stars), so bouncers alone do not free Θ(k) agents.

### 4.3 What is proved (Lean)

`MobilityMatters/Survey/Dispersion/UniformMemoryType.lean`:

`uniform_bits_le_type`: for every axes with knowledge ≠ `bound-n`, every goal, every uniform
program u and every instance w,
`(assembleUniform axes goal).bits u w ≤ ⌈log₂(u.states · u.dataStates · (w.D + 1))⌉`.

This is the formal form of "one port register plus constant data". It is a statement about the
model, not a row result, and it books nothing.

## 5. Computer checks

None (no experiments). `lake env lean` on the new file passes. The full build is recorded in
the lane's final report.

## 6. Caveats

* 4.1 covers one natural program, not every program. Whether some O(k) program fits one port
  register is open (Section 7).
* A missing algorithm is not a refutation. The rows stay STATED ONLY, not refuted.

## 7. What remains open, and a plan

There are two routes.

1. **Algorithmic (research).** Find an O(k)-round rooted dispersion with one port register
   and O(1) bits, using co-located agents and their labels as shared storage. The key
   sub-problem is to keep Θ(k) probers while every visited node stays recognisable and every
   stack node keeps its parent port. That rules out static markers on every node; Section 4.1
   shows such a scheme is at least Θ(k log k) on K_n for the natural program.

   A positive answer would be new: no paper is known to do it. The same algorithm with
   k = n gives the two collaborative-exploration rows through
   `GroupDFSTransfer.explores_within`.
2. **Engine (assembler decision; not this lane's to make).** Give uniform programs a constant
   number of port registers and an ℕ-valued register whose bits are counted by the values
   used. Then port the source algorithm. It has these parts:
   * empty-node selection;
   * oscillation with period ≤ 6;
   * probing with ⌈k/3⌉ seekers in ≤ 3 batches;
   * re-traversal with sibling pointers.

   A Lean proof in the style of `GroupDFSRun.lean` (1129 lines for the far simpler group DFS)
   would plausibly run to several thousand lines.

A cheaper intermediate row, `Sudo2024NearLinear_rooted_1` (O(k log min(k,Δ)) time), is not
reached by the program of 4.1 either: the backtracking chain of 4.2 costs it Θ(k²) on K_n-like
blocks. It needs the doubling recruitment, which runs into the same register problem.
