# Dispersion in O(k) rounds with O(log k) bits: degree truncation removes the log Δ term

Survey entry: `problems/dispersion.json`, variant **base**, open question 1, and variant **rooted**,
open question 1:

> "Can the memory be reduced to O(log k) bits, independent of Δ, while keeping O(k) time?
> Equivalently, is there an Ω(log Δ) memory lower bound for deterministic agents with identifiers?"
> (base) — "Is O(k) time achievable with O(log k) bits? Memory O(log(k+Δ)) is needed by every known
> algorithm to remember a port number." (rooted)

**Status (after refereeing).**
- **Rooted: solved, yes.** Theorem 1 gives O(k) rounds with O(log k) bits. It is correct with the
  fixes below, and conditional on KKMS RootedSyncDisp.
- **General starts with idmax known: conjecture.** Conjecture 2 comes with a proof plan, and five
  named gaps (G-1 to G-5) remain.
- **General starts with no known bound on k: open.**
- **Ω(log Δ):** none in the standard accounting. It holds trivially if the pin is counted.

**Corrections applied** (from `proof/dispersion-log-k-memory-review.md`):
1. **E1.** The fill crew's wait is now W = 14k + 14. That is the referee's 9k + 9, adjusted for
   lone-prober blocks of 14 rounds. The sink-phase bound is redone: at most k − 1
   ports, ≤ 14(k−1) + O(1) rounds. Proof (iii)/(iv) is updated.
2. **E2.** With a single seeker (k ≤ 3), or a crew of size 1, amax (or the settler at w) acts as
   the bounce partner, or the lone agent uses the parity-switching schedule (Observation C).
3. **E3.** Proposition 3(b) is re-argued. Molla–Moses's cut is in the region reachable through
   *visible* ports, and it fails once 2^x ≥ k and δ ≥ k. Running in (MM) needs identifiers and
   needs every agent to see the same ports 1..2^x.
4. **Theorem 2 is relabelled Conjecture 2.** G-1 to G-5 are listed in §6 as what a proof must
   handle, and the confidence is lowered.
5. **R1.** Remote writes belong to KKMS's CCM model, not to Sudo's. They can be simulated in
   Sudo's model.
6. **Literature.** The ICPP 2026 brief announcement is added to the table.

## 0. Verdict (short)

| Question | Answer | Confidence |
|---|---|---|
| Rooted configurations: O(k) rounds with O(log k) bits? | **Yes** (Theorem 1), in the standard model of [Sudo2024NearLinear] and [Kshemkalyani2025Almost]: the incoming port is an input, readable only in the round after the move, and is not counted as memory. So memory is **Θ(log k)**. The log Δ term is not needed. | High that the transformation is correct. The result is *conditional* on the correctness of RootedSyncDisp [Kshemkalyani2025Almost], which we use as a black box apart from one explicit change to its probing routine. |
| Arbitrary initial configurations: O(k) rounds with O(log k) bits? | **Conjectured yes, if the agents know the common upper bound idmax = poly(k) on identifiers** (Conjecture 2, with a proof plan). That knowledge is part of the model of [Sudo2024NearLinear]. A proof must handle five interactions with KS subsumption (G-1 to G-5, §6). | Low to medium. |
| Arbitrary configurations, with no known bound on k: | **Open.** The single missing ingredient is a common, known threshold H ≥ k with log H = O(log k). Section 7 explains why. | — |
| Is there an Ω(log Δ) lower bound? | **No** in the standard model, for rooted starts (Theorem 1). **Trivially yes** if the incoming-port register is counted as part of the state, as the literal wording of [Kshemkalyani2025Almost, §2] does (Proposition 3). The published Ω(log Δ) bound [Molla2019Randomness, Thm 7] is for anonymous randomized robots in a model where "nature" hides ports from small memories. Its cut argument needs the region reachable through *visible* ports to hold ≤ k − 1 nodes, which fails once 2^x ≥ k and δ ≥ k. So it gives Ω(log min(Δ, k)) only. | High. |

**Idea in one line.** A node of degree at least H (H = k in the rooted case, H = 2·idmax in general)
is never made a node of a DFS tree. When the DFS discovers such a node it **ends there**: the node
has more empty neighbours among its first H ports than there are agents, so the remaining agents
settle around it at once and never need to come back. Every other node that ever holds a waiting
agent has degree < H, so every port number an agent stores is < H. Every forward port is the
*smallest* free port, which is already ≤ k + 1.

## 1. The model

We use the model of [Sudo2024NearLinear, §2], which [Kshemkalyani2025Almost] adopts ("Under the
synchronous setting as in [DISC'24]").

- **Graph.** The graph is simple, undirected, connected, anonymous and port-labelled. The ports at a
  node v are 1..δ_v (or 0..δ_v − 1); the two port numbers of an edge are unrelated. Nodes have no
  memory. n, m, Δ are unknown to the agents.
- **Agents.** There are k ≤ n agents with distinct identifiers. Sudo et al. assume a common known
  bound idmax ≥ max ID with idmax = poly(k), and we use this only in Conjecture 2. Kshemkalyani et al.
  state IDs ∈ [1, k^{O(1)}]. The agents are deterministic.
- **Round (step).** At each synchronous step an agent at v receives three inputs: (i) δ_v; (ii) its
  ID; (iii) for every agent b at v, the triple (b.ID, state of b, b.pin). Here **b.pin is the port
  of v by which b entered at the previous step, and ⊥ if b did not move**. The agent then updates
  its own state and moves through a port or stays. Communication is local only. Sudo's model has
  **no remote writes**. KKMS's CCM cycle lets an agent write into a co-located agent's memory, but
  that is simulable here: every co-located agent sees all states and IDs, so the target can compute
  the intended write itself.
- **Memory.** Memory is log₂ of the number of reachable agent states plus the bits of the agent's
  own ID [Sudo2024NearLinear, §2, and the "Space complexity" note]. Working memory and the inputs
  (δ_v, pin) are not counted. **So an incoming port costs nothing if it is used in the very round
  after the move, and costs log δ bits if the agent keeps it.** This is exactly the
  distinction the open question is about.
- **Dispersion.** The goal is to reach a configuration where all agents are on distinct nodes and no
  agent moves afterwards (Sudo, Def. 1). This is non-terminating dispersion, as in the open
  question. Explicit termination is a separate open question, treated in
  `proof/dispersion-terminating.md`.
- **Initial configuration.** *Rooted*: all k agents on one node. They see each other at step 0, so
  they learn k and can store it in O(log k) bits. *General*: arbitrary.

Two other accountings appear in the literature. Section 4.3 treats them:
- **(L) Literal KKMS.** "The values of all variables in the agent, including ... pin and pout,
  constitute the state." Here pin counts.
- **(MM) Molla–Moses.** An agent with x bits "has access to" only 2^x ports of a node, chosen by
  nature.

## 2. Literature

Checked: arXiv, DBLP and Semantic Scholar via web search (extended mode), DROPS (DISC 2024 and
2025), the local PDFs in `MobilityMatters/papers`, and the full texts of [Kshemkalyani2025Almost]
(arXiv 2503.16216), [Sudo2024NearLinear] (arXiv 2310.04376), [Kshemkalyani2021NearOptimal],
[Pattanayak2025OptimalAsync] (arXiv 2507.01298, DISC 2025 BA), [Molla2019Randomness] and
[Das2021MemoryOptimal]. Forward citations up to October 2026: the DISC 2025 brief announcement and
its arXiv version, the 2025 JPDC directed-graph paper, Location-Aware Dispersion (arXiv
2602.05948), and the grid paper arXiv 2610.16935. None of them improves the memory below
O(log(k+Δ)) or proves an Ω(log Δ) bound for agents with identifiers.

| Paper | Model | Result | Answers / implies the question? |
|---|---|---|---|
| Augustine & Moses 2018 | k = n, deterministic, IDs, local | Ω(log n) bits (symmetry: identical states move in lockstep) | The Ω(log k) part only. No log Δ. |
| Kshemkalyani & Ali 2019; KMS 2019 (Fast) | det., IDs, local | O(log(k+Δ)) bits algorithms; several tables quote a lower bound "Ω(log(max(k,Δ)))" | The quoted log Δ term has no proof in these papers. No. |
| Molla & Moses 2019 (TAMC) | **anonymous, randomized**, ports visible only up to 2^memory ("by nature") | Ω(log Δ) bits, Thm 7 | Not for agents with IDs, and model-specific. The cut needs the region reachable through *visible* ports to contain ≤ k−1 nodes. One node alone shows min(2^x, δ) neighbours, so the argument fails once 2^x ≥ k and δ ≥ k. It gives Ω(log min(Δ,k)), consistent with our O(log k). |
| Das, Bose & Sau 2021 (CALDAM) | anonymous randomized, rooted | O(log Δ) bits, optimal by [MM19] | Different model. No. |
| Kshemkalyani & Sharma 2021 (OPODIS) | det., IDs, async | O(min(m,kΔ)) time, O(log(k+Δ)) bits; stores `parent` = entry port at the settled node | Gives the size-based subsumption (KS) used in Conjecture 2. No. |
| Sudo, Shibata, Nakamura, Kim & Masuzawa, DISC 2024 / Distrib. Comput. 2025 | det., IDs, idmax = poly(k) known, pin transient and not counted | rooted: O(k log k) time with O(log(k+Δ)) bits, O(k) time with O(Δ + log k) bits; general: O(k log² k) | Fixes the model. Memory stays ≥ log Δ (stores `parent ← pin`). No. |
| Kshemkalyani, Kumar, Molla & Sharma, arXiv 2503.16216 (SPAA 2025) | as Sudo, sync | **O(k) rounds, O(log(k+Δ)) bits**, rooted and general | The base algorithm we transform. Its log Δ comes from `parent ← pin`, from `checked ∈ [0,δ_w]`, and from waiting 6 rounds at a probed neighbour before returning by the pin. The last one needs pin kept for 6 steps, which costs log Δ bits in Sudo's model. No. |
| Pattanayak, Kshemkalyani, Kumar, Molla & Sharma, arXiv 2507.01298 (DISC 2025 BA) | async, IDs ∈ [1,k^{O(1)}] | O(k) epochs, O(log(k+Δ)) bits ("port-one tree") | Same memory. Its conclusion poses no memory question. No. |
| "Brief Announcement: Asynchronous Dispersion with Optimal Time Complexity", ICPP 2026 (doi 10.1145/3816782.3819188); found by the referee | fully async, Port-1 Tree | O(k) time, O(log(k+Δ)) memory (from the indexed abstract; the full text was not accessible, ACM returned 403) | No. It still has the log Δ term. |
| Kaur et al. 2026; Location-aware dispersion 2026; grid dispersion 2026 (oriented grid, Δ = 4) | variants | — | Do not address log Δ. The grid result is O(log k) only because Δ is constant. |

**Verdict.** Nobody has claimed O(log k) bits with O(k) time. Nobody has proved Ω(log Δ) for
deterministic agents with identifiers in the standard model. **We are fairly confident (about 85%)
that Theorem 1 is new.** The ingredients are standard, though: the observation that only
min(k, δ_v) ports need probing is already in KKMS §4.2. Their combination with "never let a node of
degree ≥ H into the tree" does not appear in the papers above.

**Not accessed.** Full texts of the journal version of [Sudo2024NearLinear] (Distrib. Comput.
2025) and of the SPAA 2025 version of KKMS. We used the arXiv versions; any later versions may
differ in details. Google Scholar was reached only indirectly through web search.

## 3. Method

1. We list where log Δ enters the O(k)-time algorithm RootedSyncDisp of KKMS (§6, Algorithms 2, 5, 6
   and 7, and the sibling-pointer paragraph):
   - (a) `parent ← amax.pin` at a newly settled node (Alg. 6, lines 15 and 24);
   - (b) `next`, `checked`, `firstchild`, `latestchild` and the sibling pointers: ports of a tree node;
   - (c) the ports used in oscillation trips: ports of the oscillator's home or of its parent, both
     tree nodes;
   - (d) Sync_Probe's "wait at the neighbour 6 rounds, and return": pin kept for 6 steps.

   Everything else is an ID, a counter ≤ k, a depth, or a constant-size flag.
2. **Observation A (forward ports are small).** At a node w a probe stops at the first port leading to
   a fully unsettled node, and at most k − 1 nodes are non-free. So `next ≤ k` and `checked ≤ k`,
   *whatever δ_w is*. Only (a), and the parent-side ports in (c), can be large. Both are ports of a
   tree node towards its parent.
3. **Observation B (high nodes are sinks).** If δ_x ≥ H ≥ k, then among ports 1..H of x at most
   (number of non-free nodes) ≤ k − 1 are blocked. A group of agents at x can therefore settle around
   x in one go and never needs to leave x. So x never needs a stored parent port.
4. **Observation C (probing without keeping the pin).** Replace "one agent waits 6 rounds at the
   neighbour" by **a pair of agents bouncing in antiphase**. Agent a goes w→u at step r, returns at
   r+1 using its fresh pin, and goes again at r+2. Agent b does the same shifted by one step. From
   step r+1 to r+7 one of them is at u at every step, so they meet any oscillating settler whose trip
   (≤ 6 rounds, KKMS Lemma 2) passes through u. Each agent only uses its pin in the round after
   arriving. The port w→u is a port of the tree node w. The cost is a factor ≤ 2 in probe iterations.
   **Lone prober (E2).** If only one prober is available, for example |A_seeker| = ⌈k/3⌉ = 1 when
   k ≤ 3, a single period-2 bouncer sees u only at instants of one parity. An oscillator's visits
   also have a fixed parity, since every trip length is even, so it could miss forever. Two fixes:
   - amax (or the settler at w, which returns in the next step anyway) bounces as the partner;
   - or the lone agent does 6 bounces, waits one round at w, and does 6 more. That covers both
     parities, so every residue mod 6, in 14 rounds.

   Both keep the pin one step old.

## 4. Results

### 4.1 Rooted configurations

**Algorithm TruncRooted.** H := k (known after step 0). Call a node *high* if δ ≥ H, *low*
otherwise.

0. If the root r is high: the agent with the smallest ID settles at r, and the i-th remaining agent
   (by ID rank, i = 1..k−1) leaves through port i. All neighbours are distinct (simple graph) and
   empty, so dispersion holds after one step.
1. Otherwise run RootedSyncDisp of KKMS, with Sync_Probe implemented by bouncing pairs
   (Observation C). Every probing agent also reports one bit: whether the node it probed is high.
2. **Terminal step.** Suppose that at a tree node v Sync_Probe returns port q = `next`, and the node x
   behind q is **high**. Then do not perform Forward_Move, and do not record x as a child of v. Let
   T be the DFS tree so far, t = |T| ≤ k − 1, s the number of settlers on T (oscillating or not),
   e = t − s the number of empty tree nodes, and g = k − s the number of unsettled agents at v, so
   g = (k − t) + e. Split the unsettled agents deterministically (by ID) into
   - the **sink crew** C of size k − t ≥ 1, which moves to x;
   - the **fill crew** F of size e, which stays in T.

   *Sink crew.* At x one member of C will settle on x. The others probe ports 1, 2, …, H of x in
   blocks, with bouncing pairs (if |C| = 2 the pair is the whole crew; if |C| = 1 there is nothing
   to probe; once a single unsettled member remains with ports still to find, it uses the
   parity-switching schedule of Observation C). After each block the crew members at x read each other's results, and the
   lowest-ranked unassigned members take the free ports of that block, in increasing order, and
   settle there. A free port is one whose node is seen neither by a settler nor by an oscillator
   during the 7 bounce steps. The block ends when k − t − 1 members have settled. The last member
   settles on x.

   *Fill crew.* It waits W := 14k + 14 rounds at v. That is an upper bound on the length of the
   sink-crew phase, even though the crew shrinks as members settle: the crew probes ports in
   increasing order and stops after k − t − 1 free ones, so it probes at most
   t + (k − t − 1) = k − 1 ports. Each block takes ≤ 9 rounds (≤ 14 for a lone prober) and probes
   at least one new port, so the phase lasts ≤ 14(k − 1) + O(1) ≤ W rounds. The counter costs
   O(log k) bits. (Equivalently, all crew members can keep probing until the last block and settle
   together; the block size then stays ⌊(k−t)/2⌋.) Then it runs KKMS Alg. 5,
   lines 13–14 on T: follow the parent pointers to the root, then re-traverse T with sibling
   pointers. Its members settle on the empty tree nodes, and each oscillator stops once the nodes it
   covered are filled (KKMS §4.2, Q3).

**Theorem 1.** In the synchronous model of §1, TruncRooted disperses k agents from a rooted
configuration on any graph in O(k) rounds, with O(log k) bits per agent, assuming
RootedSyncDisp of [Kshemkalyani2025Almost] is correct as stated. With the Ω(log k) bound of
Augustine–Moses, rooted memory is **Θ(log k)**, independent of Δ.

*Proof.*

**(i) The run coincides with KKMS up to the terminal step.** Before the terminal step the DFS head
only moves to nodes that Sync_Probe found fully unsettled and low (a high one triggers step 2), or
backtracks to tree nodes. So **every node of T is low**: δ < k. Observation C changes only how
Sync_Probe gathers its information, not the information returned. A tree node u is visited by its
oscillator once in every window of 6 rounds (KKMS Lemma 2), and some member of the pair is at u at
every step of a 7-step window. So Lemma 4 of KKMS holds verbatim, and the configuration sequence
matches KKMS's at the ends of probing phases. If the terminal step never happens, the run is a KKMS
run, and KKMS gives dispersion in O(k) rounds. The bouncing doubles each probe's length at most, so
the time is still O(k).

**(ii) Memory before the terminal step.** By the list in §3.1 every stored port is a port of a node
of T (items a, b, c), so it is < k. Item (d) is gone (Observation C), since every pin is used in
the step after it is set. The remaining variables are IDs (log idmax = O(log k); in the rooted case
we may assume IDs ≤ k^{O(1)} as KKMS do), counters ≤ k (number of children so far, `checked`,
probe ranks, x mod 3), depth parity, constant-size flags, and the bounce/oscillation phase mod 7.
Total: O(log k).

**(iii) Correctness of the terminal step.** x is not in T: T is low and x is high. At step 2 the
non-free nodes are exactly the nodes of T. Agents of the sink crew settle only outside T, and the
fill crew has not started. So at most t of the ports 1..H = k of x lead to non-free nodes. Since t
counts v and x is adjacent to v, at least k − t of those ports lead to nodes outside T. They are
distinct because the graph is simple, so k − t − 1 ≥ 0 free neighbours exist and the probing finds
them. Detection is sound: a node of T is either occupied by a settler at its home (seen
immediately) or empty and covered by an oscillator. Such an oscillator keeps oscillating, because
the fill crew starts only after W rounds, and W bounds the whole sink phase (E1). So it is seen
within the 7 steps (Observation C), or within 14 steps for a lone prober. Two
members never take the same port, because the assignment at x is a deterministic function of the
shared results. No node outside T ∪ {x} ∪ N(x) is ever occupied. Sink-crew agents never leave x
except to bounce (pin used immediately) or to settle. After W rounds the fill crew fills the e
empty tree nodes, exactly as in KKMS's final phase. KKMS's final phase needs only the tree T with
its parent and sibling pointers, and T is unchanged since x was not recorded as a child. The final
count is s + e + 1 + (k − t − 1) = k agents, all on distinct nodes. All settlers are non-oscillating
at the end, so the configuration is legitimate.

**(iv) Time.** Up to the terminal step: O(k) (KKMS). Sink crew: at most k − 1 ports are probed, and
each block (≤ 14 rounds) probes at least one new port, so ≤ 14(k − 1) + O(1) rounds.
Fill crew: W + O(t) = O(k) (KKMS Lemma 9 for the re-traversal). Total: O(k).

**(v) Memory after the terminal step.** Sink-crew members store a block index and a port index of x,
both ≤ H = k. Fill-crew members use KKMS's re-traversal variables on T (ports of low nodes) and a
wait counter ≤ W = O(k). Nobody stores a port of x or of a neighbour of x. Total: O(log k). ∎

*Remarks.*
- The threshold k (rather than 2k) suffices because only the first k ports of x are ever probed.
  In the rooted case H needs only k, which the agents count at step 0. No knowledge of idmax is used
  except to bound the cost of storing IDs, which is O(log k) under the standard assumption
  IDs ≤ k^{O(1)}.
- Observation C matters even for the original KKMS in Sudo's model. There, waiting at a neighbour
  and then returning by the pin means storing the pin, which costs Θ(log Δ) bits.

### 4.2 General configurations (with idmax known): a conjecture with a proof plan

**Algorithm TruncGeneral.** H := 2·idmax ≥ 2k, known to every agent. A node is *high* (a **sink**)
if δ ≥ H. Run the SYNC general algorithm of KKMS (§8.1: KS subsumption with RootedSyncDisp in the
growing phases), with these changes:

- **(G1) Probing.** As in Theorem 1: bouncing pairs, plus a "high" bit and a "frozen" bit (below).
- **(G2) Sinks are never tree nodes.** If an initial node is a sink, its group settles around it
  (as in (G3)). If a probe from the head w of DFS i finds that the chosen node x is a sink, or that
  a probed node is **frozen**, DFS i *ends*:
  - a fill crew of size e_i (the empty nodes of T_i) runs the KKMS re-traversal on T_i after a fixed
    wait;
  - the sink crew (the other unsettled agents, at least one when |T_i| < d_i) goes to the sink and
    settles around it. If the reported node is a frozen leaf ℓ (see G3), the crew first goes to ℓ
    and then to its sink through the port ℓ stores; if ℓ is itself high, it is a sink and they
    settle around ℓ directly.
- **(G3) Frozen region.** An agent that settles on a sink x, or on a neighbour ℓ of x as a member
  of a sink crew, is **frozen**. It never moves again. If δ_ℓ < H, ℓ stores the port to x, which is
  its pin on arrival and is < H. Several crews may share a sink. If two agents enter the same free
  ℓ in the same step, the larger ID stays and the other bounces back to x with its fresh pin. Free
  ports of a sink always remain: at most k nodes are non-free (settled, or reserved empty tree nodes
  — KKMS keep |T_i| ≤ d_i), and H − k ≥ k.
- **(G4) An ended DFS has size ∞.** In KS's size comparison, an ended DFS (and its frozen region)
  compares as larger than any live DFS, and ties among ended ones are broken by ID. So it is never
  collapsed. A DFS j that meets it is absorbed. j collapses as in KS, and its collected agents then
  go to the ended DFS's sink: up its tree to the root–v path, down that path with the `latestchild`
  pointers to v, and through the port of the sink stored at v (< H by Observation A). Or, if the
  meeting is in the frozen region, they go directly to the sink, as in G2.

**Conjecture 2.** Assume that the general SYNC algorithm of [Kshemkalyani2025Almost, Thm 8.1] is
correct and runs in O(k) rounds, as stated. In the model of §1 with idmax = poly(k) known, a suitably
completed TruncGeneral disperses from any initial configuration in O(k) rounds with O(log k) bits per
agent.

*Proof plan (not a proof).* The plan below leaves gaps G-1 to G-5 (§6, caveat 3) open.

**Memory.** By (G2) no sink is ever a node of a DFS tree, a DFS head, or a junction/meeting node of
KS. A meeting node is a tree node or a frozen node, and agents leave frozen nodes only towards their
sink. KS store only ports at the node where the storing agent sits: `parent`, `child`, and the
duplicate variables for re-traversal [Kshemkalyani2021NearOptimal, §3]. KKMS store only ports of
tree nodes. So every stored port belongs to a node of degree < H, or is a sink port index ≤ H, or a
frozen leaf's port to its sink (< H). log H = O(log idmax) = O(log k).

**Correctness.** Sinks absorb everyone: H − k ≥ k free ports. Ended DFSs act as absorbing maximal
elements in KS's size order. The order stays a strict total order, so KS's argument that meeting
graphs are acyclic and that some DFS keeps growing is unchanged. A live DFS that never meets a sink
or a frozen node runs exactly as in KKMS.

**Time.** Each agent is in at most one sink crew or absorption route, and these run in parallel.
Each costs O(k): enough free ports are found among the first k + (crew size) ≤ 2k ports, probed
in blocks of at least one pair, which is O(k) rounds; the route through a tree is
O(|T|) = O(k); the fill-crew wait and re-traversal are O(k). Before that, the agent is in the KKMS
run, which takes O(k).

The referee found that "the order stays a strict total order, so KS's argument is unchanged" is not
enough. KS's deadlock-freedom (junction locking, meeting-tree accounting) is about live DFSs that
keep a head, and an ended DFS changes what "collapse into the parent" means. Section 6, caveat 3
lists what a proof must handle.

### 4.3 Model sensitivity, and why no Ω(log Δ) bound exists in the standard model

**Proposition 3.**
- (a) Under accounting (L), where the pin register is part of the state, every dispersion algorithm
  needs ≥ log₂ Δ bits, already for k = 2.
- (b) Under accounting (MM), the argument of [Molla2019Randomness] gives Ω(log min(Δ,k)) and
  nothing more. Moreover, suppose the agents have identifiers and every agent sees the same ports
  1..2^x of each node, with x = c·log k and 2^x ≥ k. Then TruncRooted runs unchanged in (MM), so
  O(log k) suffices there too (rooted case).

*Proof.*
- (a) Take a star K_{1,Δ} with both agents on a leaf r. Some agent must move to the centre c, and on
  arrival its pin is p_c(r). The adversary can pick that port to be any of 1..Δ, so the state set
  contains ≥ Δ distinct states.
- (b) In (MM) an agent with x bits sees only 2^x ports of a node, chosen by nature, and the
  neighbours behind hidden ports can lie anywhere. The cut argument of Molla–Moses needs the region
  reachable through *visible* ports to contain ≤ k − 1 nodes, so that the agents cannot disperse
  inside it. But a single node y already shows min(2^x, δ_y) distinct neighbours, so the argument
  fails as soon as 2^x ≥ k and δ_y ≥ k. Hence it yields only Ω(log min(Δ, k)), and only for agents
  below that threshold.

  For the positive claim, assume identifiers and that every agent sees ports 1..2^x with 2^x ≥ k.
  This uniformity is needed: if different agents saw different subsets, "agent i leaves by port i"
  (step 0) and "the crew settles at free port q" could not be coordinated by port label.
  TruncRooted never uses a port above k: forward ports ≤ k (Observation A), port indices at x or r
  ≤ k, and stored back ports are at nodes of degree < k. So it runs unchanged. Without these
  hypotheses (anonymous randomized robots, nature-chosen subsets) we make no claim. ∎

So the "Ω(log(k+Δ))" quoted in several papers holds only under accounting (L), where it is
trivial. In the standard accounting of the field (Sudo et al.; KKMS's "persistent memory... from one
CCM cycle to the next") the right bound for rooted dispersion in O(k) rounds is Θ(log k).
Conjecture 2 asserts the same for general dispersion, given idmax.

## 5. Computer checks

None. A faithful simulation would require reimplementing RootedSyncDisp (empty-node selection,
oscillation and sibling pointers), and that is larger than the brief's budget. The new parts of the
argument are three counting facts and one scheduling fact, all short and checkable by hand:
- Observation A;
- the free-port count at the sink (≥ k − t ≥ (k − t − 1) + 1);
- the count s + e + 1 + (k − t − 1) = k;
- the 7-step antiphase cover of a ≤ 6-round oscillation.

No code was written, so `search/dispersion3/` was not created.

## 6. Caveats

1. **Black box.** Theorem 1 depends on RootedSyncDisp being correct as described in arXiv 2503.16216
   v1. We checked its variable list (Lemma 8 and its proof, Alg. 5–7, the sibling-pointer paragraph):
   every port it stores is a port of a tree node. If a version stores some other port (for example
   the pin of an agent in transit), the claim needs a re-audit. Some details of KKMS are terse, such
   as how the head finds the parent port at an *empty* odd-depth node. Whatever mechanism is used, it
   stores a port of a tree node, and that is all we need.
2. **Oscillation detection.** We assume, as KKMS Lemma 2 states, that every empty tree node is
   visited by its oscillator once in every 6 consecutive rounds, and that the visit lasts at least
   one step boundary.
3. **Conjecture 2** is not proved. A proof must handle these five gaps (from the review, §6):
   - **G-1. How "ended" is detected.** An ended DFS has no head. A KS explorer that enters T_i
     before the ∞-mark has reached every settler and oscillator of T_i walks to the old head v and
     finds nothing. The mark needs a Θ(|T_i|) traversal, for example carried by the fill crew, with
     explorers waiting at v. That must be specified and timed.
   - **G-2. The route to the sink.** v, and nodes holding `latestchild`, may be empty odd-depth
     nodes, so nobody holds the sink port. The fill crew could carry it (it is ≤ k + 1), and
     absorbed groups would wait at v. The time bound must absorb that wait.
   - **G-3. Races with live DFSs.** A live DFS j can probe y as free while a sink crew of an ended
     DFS settles on y, or the other way round. Then j's forward move enters a frozen node. This must
     count as a meeting with the ended DFS, and KKMS's meeting handling must be shown to trigger on
     a forward move, not only on probing.
   - **G-4. Shared sinks and crews of size 1.** A one-agent crew at an occupied sink has no partner,
     since the frozen settler never moves. It must use the parity-switching schedule. The time bound
     when several crews contend for the same free neighbours ("larger ID stays, the other bounces")
     is not argued. It is plausibly O(k), since each failure consumes a port someone took.
   - **G-5. Ending while being absorbed.** If DFS j is collapsing into a live DFS i and i then ends
     at a sink, j's robots travel towards a head that no longer exists. The same happens when i ends
     while its robots are exploring another DFS (KS's exploration phase).
4. **Knowledge.** Conjecture 2 uses the known idmax (Sudo's model). KKMS write only "IDs ∈ [1,k^{O(1)}]"
   and never use the bound. Without a known H ≥ k the sink rule cannot be applied (Section 7).
5. **Model.** We follow Sudo's definition: pin is an input, ⊥ unless the agent just moved, and
   visible to co-located agents. Our algorithms never read another agent's pin, so they also work
   if pins are private.
6. Identifiers are assumed to be ≤ k^{O(1)}. Otherwise storing one ID already costs more than
   O(log k), and the question is ill-posed.

## 7. What remains open

- **General configurations without any known bound on k.** A group arriving at a node x of huge
  degree cannot tell whether x will hold everybody, since it does not know whether δ_x ≥ k. If x
  turns out not to be enough, the group must leave by a port it can only have kept by storing the
  pin, which costs log δ_x bits. Two possibilities:
  - a lower bound: for instance, an adversary that makes a sink-like node fail only for groups that
    do not know k;
  - a cleverer algorithm: for instance, a sink whose capacity is certified on the fly by the KS size
    of the DFS that reaches it.

  We could not settle this.
- **Asynchrony.** The O(k)-epoch algorithm of [Pattanayak2025OptimalAsync] (port-one trees) also
  stores parent ports. The truncation idea should apply: its forward ports are again smallest-free.
  But its probing waits at neighbours asynchronously, so Observation C does not transfer as it is.
  Open.
- **Explicit termination** with O(log k) bits: combine with `proof/dispersion-terminating.md`. The
  rooted case should work, since Sudo's completion relay walks the DFS tree, whose nodes are all low.
