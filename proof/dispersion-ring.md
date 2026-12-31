# Terminating O(1)-bit dispersion of anonymous randomized agents on rings from arbitrary configurations

Survey entry: `problems/dispersion.json`, variant `ring`, open question 1 (and the
`anonymous-randomized` line of work):

> Anonymous randomized agents disperse from a rooted ring configuration with O(1) bits in O(n)
> rounds [Molla2019Randomness]. From an arbitrary configuration the known algorithm never
> terminates; is O(1)-bit dispersion with termination possible on rings?

The same question, asked for arbitrary graphs, is Open Problem 1 of Molla and Moses (TAMC 2019,
arXiv 1902.10489). Das, Bose and Sau ask it again (arXiv 2008.00701, CALDAM 2021, DAM 2023).

## Verdict (short)

The answer depends on one bit of the model: **can an active agent detect that a terminated
agent sits at its current node?**

* **Model of the papers that pose the question** (a terminated agent cannot be told apart from an
  empty node; Das–Bose–Sau say so explicitly, and Molla–Moses's argument that settled robots
  "must stay active" depends on it): **impossible for uniform algorithms**, that is, algorithms
  whose transition rule does not depend on n or k. This covers O(1) bits (the survey's question),
  O(log Δ) bits, and any memory size independent of n, even with unique identifiers. No such
  algorithm succeeds with probability 1 or w.h.p. (Theorem 1). A terminated agent leaves no
  trace, and agents that know neither n nor k cannot rule out an invisible agent at a far node.
  So Open Problem 1 of Molla–Moses has a **negative** answer in its own model for O(log Δ)-bit
  (hence O(1)-bit on rings) and other n-independent algorithms, on rings, on paths, and so on
  arbitrary graphs. The qualifier is necessary: if memory may grow with n (Molla–Moses allow
  memory "proportionate to ... D", and D = ⌊n/2⌋ on a ring), a counter up to some N ≥ n makes
  termination possible with probability 1 (Counter-Settle, Remark 6).
* **If a terminated agent's presence can be detected** (1 bit of sensing, no communication with
  it): **trivially possible.** There is an O(1)-bit algorithm that ends in at most k rounds with
  probability 1, from any configuration, with unknown n and k and no orientation (Theorem 2). This
  is optimal in time up to a factor of 2, since Ω(k) holds already for rooted configurations.

Confidence: high for both theorems. Both proofs are short and self-contained, and Theorem 2 was
also checked by simulation. My confidence that this is *new as a written theorem* is moderate to
high: I found no paper that states it (see Literature). The technique is classical: it is the
"a small ring's run embeds in a large ring" argument of Angluin (STOC 1980) and Itai & Rodeh
(Inf. Comput. 1990), used there to show that no randomized leader election in anonymous rings of
unknown size terminates with probability 1. Here invisible terminated agents play the role of the
undetectable intruder. The honest framing is "known technique, new statement". Sudo et al.
(DISC'24) note that the *existing* algorithms for general configurations require synchrony and
global knowledge, except one that requires the ability to detect a terminated agent at the current
node. This describes existing algorithms; it is not a necessity claim, and they prove no
impossibility.

## 1. Model (as pinned down from the papers)

Sources: Molla & Moses 2019 §2 (local file `Molla2019Randomness.pdf`) and Das, Bose & Sau,
arXiv 2008.00701 §2 (`Das2021MemoryOptimal.pdf`). Note: `Das2021FiniteMemory.pdf` is about
luminous robots under ASYNC (FSTA/FCOM). It is unrelated to dispersion.

* **Graph.** An anonymous ring C_n. Each node has ports 0 and 1. The labels are chosen by the
  adversary, with no relation between the two ends of an edge, so there is no orientation or
  chirality in general. An agent knows the port it entered through.
* **Agents.** Anonymous, with identical programs. Each has a private fair coin. Memory is limited
  (the question asks for O(1) bits; Molla–Moses: "a robot with x bits has access to 2^x ports",
  irrelevant for Δ = 2). Agents do not know n, k, or anything else about the graph. k ≤ n.
* **Rounds.** Synchronous. In each round, co-located agents first communicate. Local computation
  and message exchange are "bounded, but free" (Molla–Moses) within a round, organised in
  "sub-rounds"; this is what lets the Local
  Leader Election finish inside one round. Then each agent computes and moves through a port or
  stays. Agents swapping across an edge do not meet. Only co-location at a node allows
  interaction.
* **What an agent perceives.** Molla–Moses: "the robot can only view other robots colocated at
  the same node". Das–Bose–Sau are sharper: a robot cannot see robots at all. It learns about them
  only through their broadcasts, and "*a robot cannot distinguish between an empty node and a node
  with a terminated robot*". Molla–Moses use this implicitly. In the proof of Thm. 6 they say
  settled robots must stay active "to inform other exploring robots that the node is already
  occupied". That claim would be false if a terminated robot's presence were visible. The
  strongest evidence is their §8 (the k > n extension): "A node can be identified as a possible
  soon to be empty node (in the sense that the settled robot terminates execution)", and the
  nodes of terminated robots are then "re-populate[d]" by the next wave of robots. A node whose
  robot has terminated is treated as empty. So in the posing papers, **terminated agents are
  invisible and silent.**
* **Termination and success.** Each agent eventually enters a terminal state. After that it never
  moves or communicates again, but it stays physically on its node and counts in the final
  configuration. Success means all agents terminate within finitely many rounds and the final
  configuration has at most one agent per node (Das–Bose–Sau, Problem Definition). Molla–Moses's
  guarantees are w.h.p. in time. Correctness holds with probability 1 when Local Leader Election
  is run until it succeeds. "w.h.p." means probability 1 − n^{−c}, measured in the ring size n
  (not in k), as in Molla–Moses. In particular the k = 1 instance carries a guarantee: it must
  succeed with probability 1 − n^{−c}, hence bounded away from 0.
* **Memory and knowledge.** Molla–Moses: "Robots do not know the value of n, m, D, or ∆", but
  memory may be "proportionate to either parameter ∆ or D", and "robots may have an upper bound on
  those values but do not explicitly know those values". Memory that grows with n can encode an
  upper bound on n; this is why Theorem 1 is stated for uniform algorithms.
* **Ring size.** n ≥ 3, so that C_n is a simple cycle (n ≤ 2 would need a self-loop or parallel
  edges).
* **Rooted vs. arbitrary.** Rooted means all agents start at one node. The question is about
  arbitrary initial configurations.

Molla–Moses's Rooted-Ring: everybody leaves the root through port 0 and keeps going straight. At
each node a Local Leader Election picks one agent, which settles and terminates at once. This
works in the invisible model because the moving group never comes back to a settled node.
Their Arbitrary-Graph algorithm (independent random walks; settle at an empty node) needs settled
agents to stay active forever.

## 2. Literature check

Method: I gathered forward citations of Molla–Moses 2019 (35 citing records) and Das–Bose–Sau
(21 citing records) through the Semantic Scholar API. I ran WebSearch in standard and extended
mode for arXiv, Google Scholar-style and publisher pages. I read the arXiv abstracts and the
termination/model passages of the relevant full texts.

| Paper | Model | Result | Answers / implies the question? | Why |
|---|---|---|---|---|
| Molla & Moses, *Dispersion of mobile robots: the power of randomness*, TAMC 2019, arXiv 1902.10489 | anonymous, randomized, local comm., terminated robots invisible (implicit) | Rooted ring O(1) bits O(n); rooted tree/graph; Arbitrary-Graph by random walk, non-terminating; Open Problem 1 | Poses it | — |
| Das, Bose & Sau, *Memory optimal dispersion by anonymous mobile robots*, arXiv 2008.00701, CALDAM 2021, DAM 2023 | anonymous, randomized, cannot see robots, terminated robot ≡ empty node (explicit) | Rooted, arbitrary graphs, O(log Δ) bits, terminating | No; restates the question in its conclusion | Rooted only |
| Das, Bose & Sau, *A Study on the Problems of Dispersion and Exploration on Graph Topology*, ICDCN 2022 companion (ACM 10.1145/3491003.3491302), 2 pp. | same | Summary of the memory-optimal rooted result | No (abstract only) | Rooted only |
| Molla, Mondal & Moses, weak Byzantine robots on a ring, arXiv 2004.11439 (ALGOSENSORS 2020; journal 2021) | unique IDs, deterministic | O(n) rounds, O(log n) bits, terminating | No | IDs, Byzantine setting, n robots |
| Molla, Mondal & Moses, *Byzantine dispersion on graphs*, arXiv 2102.07528 | IDs, n robots, arbitrary configuration | Terminating, large memory | No | IDs; n robots on n nodes |
| Kshemkalyani, Molla & Sharma, arXiv 1812.05352; Kshemkalyani & Sharma, *Near-optimal dispersion on arbitrary anonymous graphs*, arXiv 2106.03943 (OPODIS 2021) | IDs, Θ(log(k+Δ)) bits, general configuration | O(min(m,kΔ)) | No | IDs. Settled agents stay responsive. Termination needs global knowledge or detection of terminated agents |
| *Efficient dispersion of mobile agents without global knowledge*, arXiv 2008.09379 | IDs, general configuration, no global knowledge | Dispersion with settled agents that keep answering | No | Does not address termination |
| Sudo, Shibata, Nakamura, Kim, Masuzawa, *Near-linear time dispersion of mobile agents*, arXiv 2310.04376 (DISC 2024; Distrib. Comput. 2025) | IDs | O(k log k) rooted, O(k log² k) general | No, but **consistent with our dichotomy** | Their "Note (Termination)": in the general setting, the existing terminating algorithms require synchrony plus global knowledge (m_k, k), except one algorithm that needs "the ability to detect whether or not there is a terminated agent". Stated as a remark, not proved |
| Kshemkalyani et al., *Dispersion is (almost) optimal under (a)synchrony*, arXiv 2503.16216; *Optimal dispersion under asynchrony*, arXiv 2507.01298 | IDs, O(log(k+Δ)) bits | O(k) sync / async | No | IDs; termination not the issue |
| Gorain et al., *Collaborative dispersion by silent robots*, arXiv 2202.05710; *Optimal dispersion of silent robots in a ring*, arXiv 2408.05491 | IDs, no communication, weak multiplicity detection; ring version oriented, multi-source | O(log L + k) on rings | No | Deterministic with IDs |
| Kaur, Gorain & Mondal, *Efficient D-2-D via leader election: arbitrary initial configuration and no global knowledge*, arXiv 2410.19468 (and *Memory optimal D-2-D with termination*, journal 2025) | IDs, O(log n) bits, **exactly n agents** | D-2-D/MIS with termination, no knowledge of graph parameters | No | Different problem, and the promise k = n is a form of global knowledge. Our impossibility needs k unknown (see Caveats) |
| Shibata, Mega, Ooshita, Kakugawa, Masuzawa, *Uniform deployment of mobile agents in asynchronous rings*, JPDC 2018 | tokens, async rings | Termination detection impossible without knowledge of n or k | Analogous only | Different problem; same "no global knowledge implies no termination detection" theme |
| Angluin, *Local and global properties in networks of processors*, STOC 1980; Itai & Rodeh, *Symmetry breaking in distributed networks*, Inf. Comput. 1990 | anonymous rings, message passing, randomized | No leader election terminates with probability 1 when the ring size is unknown | No (different problem), but **the technique of Theorem 1** | A small ring's run embeds in a larger ring; Theorem 1 is a mobile-agent version, with invisible terminated agents as the undetectable intruder |
| Agarwalla et al. 2018 (dynamic rings); Mondal et al. 2025 (D-k-D on dynamic rings) | IDs, dynamic rings | — | No | Different setting |

Remaining forward citations (gathering, grids, MIS/dominating set via agents, dynamic graphs,
balanced dispersion): titles checked; none is about anonymous, randomized, terminating dispersion
from arbitrary configurations.

**Verdict on the literature:** as far as I can determine, the question has not been answered
(2019 to Oct 2026), either positively or negatively. Medium-high confidence.

**Could not access:** the DBLP search API (bot wall); the full text of the DAM 2023 journal version
of Das–Bose–Sau (ScienceDirect 403; the arXiv v2 conclusion was read instead); the full text of the
2-page ICDCN 2022 paper and of the 2025 journal *Memory optimal D-2-D with termination* (abstracts
only); 2026 records without arXiv versions ("Asynchronous Dispersion with Optimal Time Complexity",
"Balanced dispersion on time-varying dynamic graphs", "Maximal Independent Set via Leader
Election … without global knowledge", journal version of "Optimal dispersion of silent robots in
a ring"), which I saw by title only; and theses (none found). Google Scholar was reached only
indirectly through WebSearch.

## 3. Results

### Theorem 1 (impossibility in the invisible-termination model)

**Model M_inv.** As in §1, with these strengthenings for the adversary to beat: unbounded memory
(used uniformly), optional unique identifiers, arbitrary randomness. The assumptions used are:
(a) an active agent's step depends only on its own state, its coins, the port it entered, and the
states/messages of the **active** agents at its node;
(b) terminated agents never move and are undetectable;
(c) agents know neither n nor k, and the algorithm is **uniform**: its transition rule (including
its memory size) is the same for all n and k.

For an algorithm A, let σ(A) be the infimum, over all n, all 1 ≤ k ≤ n, all initial
configurations and all port labellings, of the probability that all agents terminate and the
final configuration is dispersed.

**Theorem 1.** For every uniform algorithm A (transition rule independent of n and k) with
σ(A) > 0 there is p = p(A) > 0 with σ(A) ≤ 1/(1+p) < 1. In particular, no uniform algorithm
solves terminating dispersion on rings from arbitrary configurations with probability 1, or w.h.p.
(in n). This holds for any uniform algorithm, whatever its memory (in particular O(1) or O(log Δ)
bits, or any memory size independent of n), with or without identifiers. It does not hold for
algorithms whose memory grows with n; see Remark 6.

**Proof.** Write σ = σ(A). On every ring, use the *oriented* labelling: port 0 leads clockwise at
every node. Identify C_n with Z_n, with clockwise = +1.

*Step 1 (a lone agent).* Put one agent c alone on C_n (an instance with k = 1). It never meets
anyone. Its state sequence and its displacement D_r ∈ Z on the universal cover after r rounds
depend only on its coins, because every node looks the same, it gets no messages, and A's
transition rule does not depend on n (uniformity). So the joint
law of (T, D_T), where T is its termination round, **does not depend on n**. Success on this
instance forces T < ∞, so P(T < ∞) ≥ σ. Fix t with P(T ≤ t) ≥ σ/2, then fix x ∈ [−t, t] with

  p := P(T ≤ t, D_T = x) ≥ σ / (2(2t+1)) > 0.

t, x and p depend only on A.

*Step 2 (a big group).* For n ≥ 6t+3, let G be n−1 agents all at node 0 of C_n (an instance with
k = n−1). Let succ_G be the event that G, running alone, terminates dispersed, and let S be its
final set of occupied nodes, so |S| = n−1. Then Σ_z P(succ_G ∧ z ∈ S) = (n−1)P(succ_G) ≥ (n−1)σ.
Let F be the set of nodes at ring distance ≥ 3t+1 from 0, so |F| = n−6t−1. Then
Σ_{z∈F} P(succ_G ∧ z ∈ S) ≥ (n−1)σ − (6t+1). So some z* ∈ F has

  q := P(succ_G ∧ z* ∈ S) ≥ σ − (6t+1)/(n−6t−1).

*Step 3 (the combined instance I).* On C_n, place G at node 0 and c alone at u := z* − x. This
uses k = n agents. Then dist(u, 0) ≥ 3t+1 − t = 2t+1.

*Coupling lemma.* Give each agent the same coins in I as in its isolated run (c alone; G alone).
Suppose the event E_c = {T ≤ t, D_T = x} holds; it depends only on c's coins. Then every agent's
position and state in I equal those in its isolated run, at every round.
*Proof:* by induction on rounds. Assume equality at the start of round r. If r ≤ T (≤ t), c is
within distance r ≤ t of u and every G-agent is within distance r ≤ t of 0. These balls are
disjoint because dist(u, 0) ≥ 2t+1. So no G-agent shares a node with c, and every agent sees
exactly the active agents it sees in isolation. If r > T, c is terminated and, by (b),
undetectable, so again every G-agent sees exactly what it sees in isolation, and c does nothing.
By (a), with the same coins, round r has the same effect. ∎

On E_c ∩ {succ_G ∧ z* ∈ S}, c terminates on u + x = z*, and some G-agent also ends on z*, since
G's run equals its isolated run for all time. The final configuration therefore has two agents on
z*, and A fails. The two events depend on disjoint sets of coins, so they are independent:

  P(A fails on I) ≥ p · (σ − (6t+1)/(n−6t−1)).

Hence σ ≤ 1 − p(σ − (6t+1)/(n−6t−1)) for every n ≥ 6t+3. Letting n → ∞ gives σ ≤ 1 − pσ. ∎

(W.h.p. is ruled out too: a guarantee 1 − n^{−c} on all instances, including k = 1, would give
P(T < ∞) = 1 by n-independence, and then the failure probability on I would be ≥ p − o(1), not
≤ n^{−c}.)

**Remarks on Theorem 1.**
1. *Where each assumption is used.* Lack of knowledge of n is used in Step 1: the lone agent's
   termination law is the same on all rings. Lack of knowledge of k is used in the coupling: the
   agents in I (k = n) behave as in instances with k = 1 and k = n−1. Invisibility of terminated
   agents is used in the coupling after round T. Uniformity is used in Step 1: the lone agent's
   transition rule must be the same on every ring. Beyond that, the memory size and identifiers
   are never used. With identifiers, fix c's identifier to one legal for every n (e.g. 1) and G's
   identifiers in advance; nothing changes.
2. *No assumption about "agents that start alone must terminate immediately".* The lone agent is
   only forced to terminate eventually, because k = 1 is a legal instance.
3. *Other graphs.* The same proof works on long paths: keep G's root, c's start and z* at distance
   ≥ 2t+1 from the endpoints, and replace "far" by "far from the root and from both ends". So it
   works on any graph class containing arbitrarily long rings or paths. Molla–Moses's Open
   Problem 1 ("algorithms for non-rooted versions … without requiring robots to stay active
   indefinitely") therefore has a negative answer in their model for O(log Δ)-bit agents (O(1)
   bits on rings) and, more generally, for every uniform algorithm. It does not have a negative
   answer for Θ(log D)-bit agents if counter overflow may be used, and Molla–Moses's model allows
   such memory (Remark 6). Graph classes without arbitrarily long paths, such as bounded-diameter
   classes or grids, need a separate argument.
4. *k much smaller than n.* The proof needs instances where the group G holds a constant fraction
   α of the nodes: replace n−1 by αn and the bound becomes q ≳ ασ. If the algorithm only has to
   work under a promise k ≤ o(n), the argument does not apply as written.
5. *Quiescence vs. termination.* Molla–Moses's random-walk algorithm already becomes quiescent
   (nobody moves after cover time w.h.p.). So the only notion left open in the invisible model is
   explicit termination, and Theorem 1 rules it out for uniform algorithms.
6. *Uniformity is necessary (Counter-Settle).* If agents know some N ≥ n (or N ≥ k), or have
   ⌈log₂ N⌉ counter bits whose overflow is detectable, termination is possible with probability 1
   in M_inv. *Counter-Settle:* explorers walk straight as in Straight-Settle. At a node with no
   **active settled** agent they run LLE, and the leader settles but **stays active**. Settled
   agents broadcast, so explorers pass them. All agents terminate together at round N. The
   counting proof of Theorem 2 applies verbatim with "active settled" in place of "terminated", so
   every agent has settled by round k−1 ≤ N−1; at round N the configuration is dispersed and
   everyone terminates. This uses ⌈log₂(N+1)⌉ + O(1) bits and N rounds. Since Molla–Moses allow
   memory "proportionate to ... D" with D = ⌊n/2⌋ on a ring, a memory bound that grows with n can
   play the role of N, so the uniformity hypothesis of Theorem 1 cannot be dropped.

### Theorem 2 (positive result when terminated agents are detectable)

**Model M_vis.** Same as M_inv, except that an active agent can tell whether a terminated agent is
on its current node. This is a presence bit only; terminated agents still neither move nor
communicate. This is the usual "settled agent marks the node" convention of the ID-based
literature, and it is what Sudo et al. call "the ability to detect whether or not there is a
terminated agent at the current location".

**Algorithm Straight-Settle.** An agent's memory holds:
* status ∈ {active, terminated};
* e ∈ {⊥, 0, 1}, the port it last entered through (⊥ at start);
* the O(1) bits of Molla–Moses Local-Leader-Election (LLE).

In every round, each active agent at node v does the following:
1. If a terminated agent is present at v, do nothing in this step.
2. Otherwise, run LLE with the active agents at v. A lone agent is its own leader. The leader
   terminates at v.
3. Every active agent that did not just terminate leaves v through port 0 if e = ⊥, and through
   port 1 − e otherwise ("keep going straight"). It records its new entry port.

**Theorem 2.** In M_vis, on any ring with any port labelling, any 1 ≤ k ≤ n, any initial
configuration, and with n and k unknown, Straight-Settle uses O(1) bits per agent. With
probability 1, every agent terminates by the end of round k−1 (rounds numbered from 0), and the
final configuration is dispersed. Each round's LLE ends with probability 1 and takes O(log k)
sub-rounds w.h.p.

**Proof.**
*Safety.* An agent terminates only at a node with no terminated agent, and LLE picks exactly one
terminator per node per round. Terminated agents never move. So every node holds at most one
terminated agent at all times, and once all agents have terminated, the configuration is
dispersed.

*Liveness and time.* Consider agent a. After its first move, a keeps the same direction around the
ring, because it leaves through the port it did not enter by and every node has degree 2. Let v_r
be its node in round r. As long as a is active, v_0, v_1, … are consecutive nodes in one
direction, so v_0, …, v_{k−1} are distinct (k ≤ n). Suppose a is still active after round k−1.
In each round r ≤ k−1, a did not terminate at v_r. So either v_r already held a terminated agent,
or LLE elected another agent, which terminated there in round r. Either way, after round k−1 each
of the k distinct nodes v_0, …, v_{k−1} holds a terminated agent other than a. That makes at least
k+1 agents, a contradiction. Hence every agent terminates within rounds 0, …, k−1.

*Memory.* 1 bit for status, 2 bits for e, and O(1) bits for LLE (Molla–Moses Thm. 1). ∎

Time O(k) is optimal up to a factor of 2: Ω(k) already holds for rooted configurations (the
farthest agent must travel ⌈(k−1)/2⌉ hops). The proof assumes n ≥ 3, so that the ring is a simple
cycle (§1).
The same algorithm works under arbitrary port labellings, with no chirality needed, and handles
simultaneous arrivals: agents arriving from both sides take part in the same LLE. Agents that
start alone terminate in round 0. Molla–Moses's random-walk Arbitrary-Graph algorithm would also
terminate in M_vis, but slowly: O(n² log n) on rings.

**Simulation.** `search/dispersion/ring_visible_sim.py` runs 7,840
random instances: n ≤ 39 plus n ∈ {100, 257}, random k ≤ n, random or clustered starts, and random
port labels. All instances dispersed. The last termination round was always ≤ k−1; the maximum
ratio (last round)/k was 0.995. Total CPU time was under 1 s.

## 4. Caveats and what remains

* **The answer depends on the model.** The survey's question does not say whether terminated
  agents can be detected. The report shows that this single assumption decides the question: it
  is impossible for every uniform algorithm (in particular with O(1) bits) if they cannot be
  detected, and trivial with O(1) bits and O(k) rounds if they can. A suggested rewording of the
  survey entry: "In the model of [Molla2019Randomness] and [Das2021MemoryOptimal], where
  terminated agents cannot be detected, terminating dispersion from arbitrary configurations with
  unknown n and k is impossible for any uniform algorithm, in particular with O(1) bits
  (indistinguishability argument); with detectable terminated agents, straight walks plus Local
  Leader Election give O(1) bits and O(k) rounds."
* **Knowledge.** If agents know n, an upper bound on n, k, or an upper bound on k (or have memory
  that encodes such a bound), the impossibility disappears: Counter-Settle (Remark 6) terminates
  with probability 1 using O(log N) bits and N rounds. In particular the question "in M_inv with n
  known, is there an O(log n)-bit terminating algorithm?" is **solved**: yes, with
  ⌈log₂(n+1)⌉ + O(1) bits and n rounds. Theorem 1 needs k unbounded and unknown. Open
  sub-questions (O(1) bits, so no counting):
  * Under the promise k = n (as in the D-2-D/MIS works), is there an O(1)-bit anonymous
    terminating algorithm on rings? Theorem 1 does not cover this case.
  * Under a promise k ≤ αn with constant α < 1, Remark 4 still gives impossibility. Under k = o(n)
    the question is open.
* **Success probability.** Theorem 1 gives σ ≤ 1/(1+p_A) < 1. I did not determine whether some
  algorithm achieves constant success probability (for example 1/2) in M_inv. Such an algorithm
  would not be accepted as a solution in this literature anyway.
* **Edge-crossing detection** (agents noticing that they swapped across an edge) plays no role in
  the proof, because the space-time regions used are disjoint.
* **Not formalised** in Lean. The proofs are elementary coupling and pigeonhole arguments.
