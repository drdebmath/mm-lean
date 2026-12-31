# Dynamic ring with a landmark, two agents, no chirality: O(n) time suffices

Survey: `problems/dynamic-exploration.json`, variant `ring`, open question:

> "With a landmark but no chirality, is $O(n\log n)$ time necessary?" [DiLuna2020Dynamic]

**Corrections applied (22 Oct 2026)** after the referee report `proof/dynamic-ring-landmark-review.md`. The referee found no mathematical error: Theorem A holds. Changes:
- **G1 (mandatory).** *Informed*, *Fact 0* and *Fact 1* are now defined before their first use (Section 4.2, "Definitions"). The section also says that the doubling phases depend only on the common clock.
- **G2.** The order of the rules at the Look of round $S_j+W_j$, and in the post-catch protocol, is now stated (Sections 4.2.1 and 4.2.3).
- **G3 / M3.** What counts as a new co-location at round 0 is now stated (Section 4.2.2).
- **G4.** In Lemma 6, Lemma 1's window now starts two rounds later, because the agents may start co-located.
- **M1.** The crossing-detection wording is changed: detection is the adversary's choice, and LWR ignores it (Sections 1 and 6).
- **M2.** Section 4.2.3 now says what a terminated agent standing on a port does.
- **F1.** In Section 5, the solver threshold is now 2n−4, from the referee's solver, which allows every start.
- **S1.** Section 5 now states the mutation limits of the simulations, and the referee's independent checks are recorded there.
- **Status.** Theorem A is now marked refereed, with presentation fixes.

## 0. Status

| claim | status |
|---|---|
| **A. O(n) algorithm.** Algorithm LWR explores the ring with explicit termination of both agents in at most about 4300n rounds. Setting: two anonymous agents, a landmark, no chirality, n unknown (no bound), FSYNC, 1-interval-connected ring, arbitrary starts (also the same node), crossings on an edge detected or not, as the adversary chooses (LWR ignores detection). | **Proved** (Section 4.3). **Refereed**: correct with presentation fixes, which are now applied (see `proof/dynamic-ring-landmark-review.md`). The two lemmas that carry the new idea (Lemmas 3 and 4) are checked exhaustively on small rings, by the author and independently by the referee. The whole algorithm is checked by two independent simulators. |
| **B. Θ(n).** With the paper's lower bound (Obs. 3: 2n−3) the time is Θ(n), with or without chirality. So **the answer to the question is no: O(n log n) is not necessary.** | follows from A |
| C. The paper's log n factor is unavoidable *for its own kind of algorithm*. Take symmetry breaking by an ID, followed by a direction schedule indexed by the ID that does not react to later events. Every such schedule needs Ω(n log n) rounds (Theorem B, Section 4.5.3). | proved |
| D. Termination needs a loop or a co-location (Lemma R). There is an unconditional lower bound of 2n rounds (Theorem U), a slight improvement of 2n−3. | proved |

**Answer.** Without chirality, O(n log n) is not necessary. Two agents can explore and terminate in Θ(n) rounds, as with chirality. The log n in Di Luna et al. comes from their symmetry-breaking method (identifiers of Θ(log n) bits read by an oblivious schedule), not from the problem.

**Confidence.** About 90% that the theorem is correct as stated, which is the referee's estimate. The referee re-derived every lemma by hand and found no mathematical error. The remaining risk is the length of the case analysis of Lemmas 5–9: no machine checks it at full generality (Section 5, S1).

## 1. Model

From Di Luna, Dobrev, Flocchini, Santoro, *Distributed exploration of dynamic rings*, Distrib. Comput. 33 (2020), Sec. 2.1 (FSYNC part, Sec. 3.2.3), as used here.

- **Ring.** The ring is $v_0,\dots,v_{n-1}$ with $n \ge 3$. One node, the **landmark** $L$, is recognised by an agent standing at it; all other nodes are anonymous. Port labels need not be globally consistent.
- **Dynamics.** In each round an adversary may remove at most one edge (1-interval connectivity). The adversary is adaptive: it knows the algorithm, the state, and the moves the agents are about to try.
- **Agents.** There are two anonymous agents running the same deterministic algorithm, with unbounded memory (LWR uses $O(\log n)$ bits).
  - They start at arbitrary nodes, possibly the same one ("Initially located at arbitrary nodes, not necessarily distinct").
  - FSYNC: both are active in every round from round 0, so the round number is common knowledge.
  - There are no marks and no communication other than seeing each other at the same node.
- **No chirality.** Each agent has a private, consistent left/right. The two may disagree, and they do not know whether they do.
- **Round = Look, Compute, Move.**
  - *Look.* The agent learns whether it stands in the node or on a port, and which port. It learns whether the node is the landmark. If the other agent is at the same node, it learns whether that agent stands in the node or on which port.
  - *Moving.* To move, an agent must first take the port. Port access is mutually exclusive: of two agents trying the same port, one gets it, and the loser stays in the node and knows it failed. If the edge is present the agent crosses; otherwise it stays on the port and knows it did not move. An agent on a port may step back into the node; the paper's state FComm does this.
  - *Crossings.* Two agents crossing the same edge in opposite directions in the same round "might not be able to detect each other" (paper). So whether a crossing is detected is the adversary's choice. LWR ignores any crossing detection, so it is correct either way.
- **Knowledge.** n is unknown, and no bound is known. Without a bound and without a landmark, termination is impossible (paper Thms 1, 2), which is why the landmark is there.
- **Explicit termination.** Both agents must enter a terminal state in finite time, and neither may enter it before every node has been visited. (The paper's "partial termination" needs only one agent to terminate.)
- **Time.** Time is the number of rounds until both agents have terminated, in the worst case over n, starts, orientations and adversaries.

Known before this report (paper Table 1):
- With a bound N ≥ n: 3N − 6 rounds.
- With a landmark and chirality: O(n) (Thm 6, LandmarkWithChirality).
- With a landmark and no chirality: O(n log n) (Thm 8, LandmarkNoChirality).
- Lower bound: 2n − 3 (Obs. 3, from Erlebach–Hoffmann–Kammer), even with chirality.

*Where the paper's log n comes from.* Algorithm LandmarkNoChirality works in two stages.
- Each agent computes an ID by interleaving the bits of $k_1, k_2, k_3 \le O(n)$, which are times of its first two blocked moves and of a landmark crossing. So IDs have Θ(log n) bits.
- The agent then follows a direction schedule $d(\mathrm{ID},t)$, with each bit of a padded ID string stretched over $2^{j-\bar j}$ rounds in phase $j$. This guarantees a window of $c\,n$ rounds in which both agents move the same physical way (Lemma 3 of the paper). With IDs of length ℓ, that costs $\Theta(n\,\ell) = \Theta(n\log n)$.

## 2. Literature

Search done 21–22 Oct 2026:
- web search (standard and extended);
- Semantic Scholar forward citations of the DC 2020 paper (DOI 10.1007/s00446-018-0339-1, 40 citing items) and of the ICDCS 2016 version and the arXiv version 1512.05306 (about 30 each);
- arXiv abstracts;
- local copies in `MobilityMatters/papers`.

DBLP's API did not answer.

| paper | model | result | answers / implies the question? |
|---|---|---|---|
| Di Luna, Dobrev, Flocchini, Santoro, Distrib. Comput. 2020; ICDCS 2016 "Live exploration of dynamic rings"; arXiv 1512.05306 | as Section 1 | O(n) with landmark and chirality; O(n log n) with landmark, no chirality; 2n−3 lower bound; SSYNC results | poses it. No lower bound above linear. |
| Mandal, Molla, Moses, ALGOSENSORS 2020 (arXiv 2001.04525); TCS 2023 "Efficient live exploration of a dynamic ring with mobile robots" | no landmark, no knowledge of n; IDs + edge-crossing detection, or randomness | 3 robots terminate in O(n) (with IDs of O(1) bits) or O(n log n) w.h.p. (randomised); 2 robots impossible | no: no landmark, 3 robots |
| Das, Bose, Sau, SSS 2021 / arXiv 2107.02769 "Exploring a dynamic ring without landmark" | no landmark, IDs, no chirality, no crossing detection | 3 agents explore with termination | no |
| Di Luna, Flocchini, Pagli, Prencipe, Santoro, Viglietta, "Gathering in dynamic rings", SIROCCO 2017 / TCS 2020 | gathering, 1-interval ring | feasibility; without crossing detection, an O(n log n) schedule with a log n-slot "logic ring" | no (other problem); the same kind of log factor |
| Mondal, Goswami, Sau, ICDCN 2024 (arXiv 2408.12220); arXiv 2507.14723 "Simulating chirality …" | distance-k-dispersion; agents with IDs and global visibility (2024) | chirality is simulated in O(ln) rounds for l agents | no: IDs, visibility, other task |
| Agarwalla et al., ICDCN 2018 (dispersion in dynamic rings) | dispersion, k agents | — | no |
| Gotoh, Flocchini, Masuzawa, Santoro, OPODIS 2019 / "Exploration of dynamic tori" TCS 2021 | temporal graphs / tori | exploration bounds | no (other graphs, no landmark question) |
| 2024–2026 citing papers: black hole search in dynamic rings and cacti; partial gathering in dynamic rings and tori; "Semi-synchronous exploration in dynamic graphs" (arXiv 2605.14375); "Exploration on highly dynamic graphs" (DC 2026); treasure hunt in vertex-permuted rings | various | — | none treats two agents with a landmark and no chirality |

**Verdict.** No published result improves O(n log n) for this setting, and none proves a super-linear lower bound. The question was open, and the O(n) algorithm below appears to be new. Confidence in novelty: fairly high (about 80%).

**Not accessed:**
- the full text of the TCS 2023 Mandal–Molla–Moses paper (the arXiv version and the abstract were read);
- the full texts of the 2026 citing papers (titles and abstracts only);
- theses (none found by search).

## 3. Method

Two higher-effort sub-attacks were run in parallel, one for an O(n) algorithm and one for an Ω(n log n) lower bound, and then cross-checked.

- **The lower-bound attempt** proved:
  - that the paper's style of symmetry breaking cannot beat n log n (Theorem B);
  - that the natural adversary for that bound is beaten by adaptive agents (Proposition C).

  This pointed to Θ(n).
- **The algorithm attempt** found the key primitive, the **landmark window**:
  - for 2W rounds, both agents walk to the landmark and park there;
  - two agents at the landmark see each other, so the adversary must keep one of them out;
  - with W ≥ 2n it cannot keep both out (Lemma 3).

  This yields a *complementary bit* (exactly one agent parked) in O(n) rounds, with no identifiers. The rest of the algorithm turns the bit into roles; it reuses the paper's same-direction and post-catch arguments, re-proved.
- **Computer checks** used about 3 CPU-minutes on one core in total:
  - exact game solving for the window lemma;
  - exhaustive checking of the certificate lemma;
  - a full simulator with adversarial strategies;
  - a bounded exhaustive safety search, which found and fixed one bug.

## 4. Result

### 4.1 Idea

Without chirality, two agents that follow the same rules with opposite orientations move in opposite physical directions. The adversary can then pin them head-on on an edge and let them cross unseen, so that neither ever walks a full loop. The paper breaks this symmetry with Θ(log n)-bit identifiers. Theorem B (Section 4.5.3) shows that this costs Ω(n log n) for *any* oblivious schedule.

The new observation is that **the landmark is a mutual-exclusion resource.**
- If both agents try to reach the landmark and stay there, an adversary that avoids a meeting must keep at least one of them out.
- Keeping one out is cheap, but keeping *both* out for 2W ≥ 4n rounds is impossible:
  - it needs a permanent pin;
  - the agents escape a pin by reversing at the fixed round W, after which they walk to the landmark along the two complementary arcs.
- So the bit "I am at the landmark" at round 2W is complementary.
- A pin at round W followed by a meeting at the landmark certifies that the ring has been explored (Lemma 4). This handles the symmetric case in which both arrive together.

The complementary bit gives roles:
- **F** never reverses.
- **B** reverses after 9G consecutive blocked rounds.

With these roles, either the agents move in one physical direction for 5n rounds, and both learn n (Lemma 1), or one of them goes round the ring (Lemma 5). An agent that knows n then acts as a *helper*: it reverses once, after 6n rounds. The other agent cannot reverse in that time, so a 6n-round same-direction window follows (Lemma 7). Whenever the agents catch each other they obtain a common orientation and switch to a simplified version of the paper's post-catch protocol (Lemmas 8–9). Phases double, and all the work is done by phase $j_0+3$ with $2^{j_0} \ge n$, so the total time is O(n).

### 4.2 The algorithm LWR

**Definitions and two facts (used throughout).**
- **Displacement.** Each agent keeps its *displacement* x: its net number of successful moves in its own frame, which is its position in the universal cover. It also records the displacements at which it stood at the landmark at a Look.
- **Informed.** An agent is *informed* once it has stood at the landmark at two different displacements. The first two such displacements differ by exactly n:
  - the displacement changes by at most 1 per round, and every arrival at a node is seen at the next Look;
  - so between the two sightings the walk passes through every intermediate displacement, and the landmark's copies in the cover are spaced n apart.

  An informed agent therefore knows n exactly, and it has visited every node: its walk covered n+1 consecutive displacements.
- **Fact 0.** If an agent's walk contains 2n−1 consecutive moves in the same direction, the agent is informed at the end of them. The reason: 2n consecutive displacements contain two copies of the landmark.
- **Fact 1.** If in some round both agents attempt to move and neither moves, then either they are co-located and one lost the port contention, or they are head-on on an edge e and e is missing (pinned). At most one edge is missing; two agents trying two different edges cannot both be stopped by it; and two agents trying the same edge from the same end are at the same node.
- **Common clock.** The phases below are fixed functions of the common round counter alone. G_j = 2^j needs no knowledge of n. Only the analysis uses j0 = ⌈log₂ n⌉. The helper rule (rule 5) uses n only in an agent that is informed and therefore knows n.

**Parameters.** For j = 0, 1, 2, ...: G_j = 2^j, W_j = 2G_j, theta_j = 9G_j, R_j = 128G_j, and phase j occupies the
rounds [S_j, S_{j+1}) with S_j = 132(2^j - 1). Phase j consists of the **landmark window** LW_j = A_j B_j, where
A_j = [S_j, S_j+W_j) and B_j = [S_j+W_j, S_j+2W_j), followed by the **role phase** RP_j = [S_j+2W_j, S_{j+1}) of
length R_j. An informed agent uses P = 6n. Every agent starts in mode BASE with direction d = left (own frame).

The rules below are executed at the Look of round t; "the previous attempt failed" refers to round t-1.

#### 4.2.1 Mode BASE

The bookkeeping of rules 1, 2 and 5 is done at the stated Looks even while a meeting protocol runs (a protocol
round is never a failed attempt, so rule 2 then gives phi = 0); while a protocol runs, its actions replace the
moves of rules 4, 6, 7 and 8.

*Order.* At each Look the rules are applied in the order listed. In particular, at t = S_j + W_j rule 2 is applied before rule 3. Either order gives φ = 0 to an agent that arrives at the landmark at that Look: its attempt in round t−1 succeeded, so rule 2 does not reverse it, and it is parked anyway. So the order does not affect the proofs.

*Landmark window, t in LW_j.*
1. At t = S_j: parked := [at the landmark]; frozen := false; roles undefined.
2. At t = S_j + W_j: if the agent is not parked, not frozen, and its attempt in round t-1 failed, it **reverses**
   (d := -d) and sets its **flag** phi := 1; otherwise phi := 0.
3. If at the landmark and not frozen: parked := true.
4. If parked or frozen: stay in the node. Otherwise attempt to move in direction d.

*Role phase, t in RP_j.*
5. At t = S_j + 2W_j: if at the landmark and not frozen, parked := true (an arrival in the last round of B_j
   counts). If the roles were not fixed by a landmark meeting (4.2.2), role := F if parked, else B. Set c := 0. If
   the agent is informed and G_j >= n, it becomes a **helper** with h := t.
6. Helper: at t = h + 2P terminate; at t = h + P reverse; attempt to move in direction d.
7. Role F: attempt to move in direction d (F never reverses).
8. Role B: if the previous attempt failed, c := c+1; if it succeeded, c := 0 (rounds without an attempt change
   nothing). If c >= theta_j: reverse and c := 0. Attempt to move in direction d.

#### 4.2.2 Meeting protocol in mode BASE

It starts at the Look of round r at which the agent sees the other agent at its node, provided no protocol is
running, r is not suppressed (rule L below), and either the two were not co-located at the Look of r-1 or the
configuration is a catch configuration. At r = 0, the Look of round −1 counts as *not* co-located: a co-located start begins protocol N at round 0, or protocol L if the start node is the landmark (round 0 lies in LW_0), or protocol C if it is a catch configuration (impossible at round 0). Both agents see the same thing, so both start the same protocol in the
same round (Lemma 2). "Signal" means: attempt to move (in direction d); everything else in a protocol is
"stay in the node" (an agent on a port steps back into it).

* **C (catch configuration).** r: stay. r+1: an informed agent signals, an uninformed one stays. r+2: an agent
  that signalled, or that sees the other not standing in the node, terminates. Otherwise both switch to mode PC;
  the agent that stood on a port at r is X, the other is Y, and the **forward** direction phi_f is the physical
  direction of that port (each agent stores it in its own frame).
* **L (both in the node, at the landmark, at a Look in [S_j, S_j+2W_j]).** r: informed agents signal. r+1: an
  agent that signalled, or sees the other not in the node, terminates. Otherwise *flag round*: the flag of the
  meeting is phi if r >= S_j + W_j and 0 otherwise; agents with flag 1 stay, agents with flag 0 signal (attempt to
  move in d). r+2: an agent with flag 1 that sees the other in the node terminates (**certificate**: flags 1,1).
  Otherwise roles are fixed: role := B if flag 1, F if flag 0; both become frozen until the end of B_j, and new
  meetings are suppressed until then.
* **N (any other co-location, both in the node).** r: informed agents signal. r+1: an agent that signalled, or
  sees the other not in the node, terminates; otherwise both resume BASE (direction unchanged).

#### 4.2.3 Mode PC (post-catch protocol; both agents enter it in the same round, both uninformed)

* X attempts to move forward in every round.
* Y runs cycles. Each cycle starts with a **bounce**: Y attempts to move backward; counters s (moves) and
  beta (failed attempts) start at 0; as soon as beta > s, or Y is informed, Y switches to **return**: it attempts to
  move forward, counting its moves in rho (starting at 0).
* **PC meeting** (started like 4.2.2: new co-location or catch configuration). At its first Look r each agent
  computes cert: an informed agent has cert; Y has cert if it is bouncing, or if it stands on a port (X caught Y),
  or if X stands on a port and rho <= 2s; X has cert if it stands in the node and Y on a port, or if both stand in
  the node. r: stay. r+1: agents with cert signal (X forward, Y backward), others stay. r+2: an agent that
  signalled, or sees the other not in the node, terminates; otherwise Y starts a new cycle (bounce) and X goes on.
* **Deadline**: an agent that becomes informed at time t_I while in PC terminates at t_I + 12n at the latest.
* *Order in PC.* At each Look the deadline is checked first, then the meeting trigger, then the cycle rules. Y's certificate "X on a port and ρ ≤ 2s" applies only during a *return*; during a bounce Y has cert anyway.

An agent that terminates stays at its node forever. If it stands on a port, it either stays on the port or steps back into the node; both are harmless, and the referee's simulator tries both.

### 4.3 Proofs

Throughout, j0 = ceil(log2 n), so n <= G_{j0} < 2n, and every phase j >= j0 has W_j >= 2n, theta_j >= 9n,
R_j >= 128 n.

#### 4.3.1 Same-direction windows

**Lemma 1.** Let delta be a physical direction. Suppose that in each of the rounds t1, ..., t1+5n-1 both agents
attempt to move in direction delta, and that they are not co-located at any Look in [t1, t1+5n]. Then both are
informed at time t1+5n.

*Proof.* Let g(t) in {1, ..., n-1} be the number of steps in direction delta from agent a to agent b at the Look
of t (g != 0 since they are not co-located). In every round at least one agent moves: by Fact 1 the alternative is
co-location (excluded) or head-on (impossible, both face delta). If m_a, m_b in {0,1} are the moves in a round,
g changes by m_b - m_a; it can never reach 0 or n, since that would be a co-location at the next Look. Hence over
the window the move counts satisfy |M_a - M_b| <= n-2 and M_a + M_b >= 5n, so each agent moves at least
(5n-n+2)/2 > 2n-1 times, all in direction delta, consecutively in its own walk. By Fact 0 both are informed.
QED

#### 4.3.2 Meeting protocols

**Lemma 2.** (a) The two agents start the same protocol at the same Look and run it in lockstep. (b) In a signal
round, at the next Look a non-signalling agent stands in the node and a signalling agent does not (it stands on
a port or has left). So a staying agent learns exactly whether the other signalled. (c) The only agents that
signal a termination are informed agents (protocols C, L, N) and agents with cert (PC). (d) During a continuous
co-location (co-located at consecutive Looks) neither agent moves, so no agent becomes informed during it.

*Proof.* (a) The trigger is the same for both: co-location is seen by both; "not co-located at the previous Look"
and "catch configuration" are symmetric facts; the type (C, L, N) depends only on the configuration, the landmark
and the round number; the suppression after protocol L and the mode switch to PC happen in the same round for
both (induction on rounds). (b) At the start of a signal round both stand in the node (protocols C and PC first
spend a round stepping into the node; L and N start with both in the node by definition). The non-signaller
does not attempt to move. A lone signaller therefore gets its port without contention, and at the next Look it is
on the port (edge missing) or at the neighbour. If both signal, each terminates because it signalled. (c) By the
rules. The flag round of protocol L is not a termination signal; the termination it can trigger is justified by
Lemma 4. (d) If an agent crosses an edge in a round, the other is at a different node at the next Look unless it
crossed the same edge in the same direction in the same round, which port exclusion forbids. QED

Remark (informed agents meet only once). If an agent is informed at a Look at which the agents are co-located,
then by (d) it was already informed when the co-location began; at that Look a protocol started (a protocol L
suppression is only created when both agents are uninformed), in which it signalled. So any co-location while
some agent is informed makes both agents terminate within two rounds (both terminate at the read round, the
signaller because it signalled and the other by (b)), unless the other agent has already terminated, in which
case the informed one terminates alone.

#### 4.3.3 The landmark window

An agent is **parked** in LW_j if it has stood at the landmark at a Look in [S_j, current time] while not
frozen (rules 1, 3, 5). A parked agent stays in the node at the landmark until S_j + 2W_j unless a landmark
meeting occurs. A **landmark meeting** in LW_j is a Look in [S_j, S_j+2W_j] at which both agents stand at the
landmark (it starts protocol L, unless both already stood there together at S_j).

**Lemma 3 (landmark window).** Let W_j >= 2n. Suppose both agents are in mode BASE throughout LW_j, neither
terminates, and no catch configuration is seen at a Look in [S_j, S_j+2W_j]. Then at the Look of S_j + 2W_j
either a landmark meeting has occurred in LW_j, or exactly one agent is parked.

*Proof.* If both are parked, then at the later of the two parking Looks both stand at the landmark: a landmark
meeting. Suppose, for a contradiction, that there is no landmark meeting and no agent is parked at S_j + 2W_j.
Then no agent stands at the landmark at any Look of the window, so both agents attempt to move in every round of
the window, except rounds of protocol N (a meeting in a node other than the landmark costs one round in which
both stay; afterwards both keep their directions; a protocol N running at S_j from the previous phase costs at
most one round). Directions change only at S_j + W_j (rule 2). In the cases (S) and (T) below there is no
meeting in a node, so a half that starts in (S) or (T) has at least W_j - 1 >= 2n-1 rounds of attempts (one round
may be lost to a protocol N started just before the half).

For an agent with direction d let D be the number of steps in direction d from its node to the landmark
(1 <= D <= n-1). Each move decreases D by one, so within a half an agent moves at most D-1 <= n-2 times. Call the
configuration at the start of a half
* (S) if both directions are the same physical direction,
* (T) "on track" if the directions are opposite and neither agent stands on the other's path to the landmark
  (the D nodes ahead of it), and
* (X) "crossing" if the directions are opposite and each stands on the other's path.
If the agents are co-located at the start of a half, they are in (S) (same direction) or in (T).

(S): the agent closer to the landmark (front) has the other (rear) behind it, at distance g, and
D_rear = g + D_front <= n-1. The first co-location after the first round is a catch configuration: if a moved onto
b's node in a round where b attempted and failed, b did not lose contention (they were not co-located), so b stands
on its port. So there is none, and if the agents start co-located the winner of the first contention moves
(a blocked winner is a catch configuration). Hence in every round at least one agent moves (Fact 1) and the rear
never reaches the front's node: M_rear <= M_front + g - 1. If nobody reaches the landmark,
M_front <= D_front - 1 and the total is at most 2(D_front - 1) + g - 1 <= D_rear + D_front - 3 <= 2n - 5,
less than the number of rounds of the half. Contradiction.

(T): the agents walk along disjoint paths towards the landmark, so they can be co-located only at the landmark
and can never be head-on; by Fact 1 at least one moves in every round, and the total number of moves is at most
(D_a - 1) + (D_b - 1) <= 2n - 4. Contradiction.

(X): before they become head-on (or meet in a node) at least one agent moves in every round (Fact 1), and the
number of nodes strictly between them on the arc they are closing decreases with every move; so within n-2
rounds they are head-on or meet in a node. While the shared edge is missing in every round they stay pinned. If
they cross (edge present: both cross unseen) or meet in a node (protocol N, then both go on), each has passed
the other and from then on they are in (T) for the rest of the half.

So the first half A_j does not start in (S) or (T); it starts in (X), and at its end one of the following holds:
* (P) they are pinned in the last round of A_j, i.e., both are blocked by the same missing edge e = {u, u'};
* (Q) they have crossed (or met) and are on track, and in the last round of A_j at most one of them failed
  (two failures would mean pinned or co-located, impossible on track; a failure by contention needs a co-location).

Second half. (P): both flags are 1 and both reverse. Each now walks away from e towards the landmark along one of
the two arcs of the ring without e; this is (T) with D_a + D_b = n - 1, so someone reaches the landmark within n-2
rounds. Contradiction. (Q) without reversal: still (T); contradiction as above. (Q) with exactly one reversal
(agent b failed in the last round): both now move in a's direction delta, b behind a. The stretch from b to a in
direction delta consists of nodes visited by the two agents after their crossing, which contain no landmark (no
one is parked), and the landmark lies ahead of a within D_a steps; so this is (S) with a in front, and someone
reaches the landmark within the half. Contradiction. QED

**Lemma 4 (flag certificate).** If protocol L runs at a landmark meeting detected at a Look in
[S_j + W_j, S_j + 2W_j] and both agents have flag 1, then every node has been visited.

*Proof.* Flag 1 means: at the Look of S_j + W_j the agent was not parked and not frozen, and its attempt in round
S_j + W_j - 1 failed. A failure by contention requires a co-location at the Look of S_j + W_j - 1; with the same
port the winner either moved (then it did not fail) or was blocked, which gives a catch configuration and mode PC,
so no protocol L can follow; with different ports both cannot fail. So both were blocked by the single missing edge
e, from its two ends u and u' (Fact 1): they were pinned on e. Both reversed at S_j + W_j. Afterwards each walks
away from e (no further reversal in B_j); they cannot meet except at the landmark, because they walk on the two
arcs of the ring without e. A landmark meeting means that both have reached the landmark, i.e., one walked the
whole arc from u to the landmark and the other the whole arc from u' to the landmark. These arcs cover the ring.
QED

By Lemma 2(b), at protocol L an agent with flag 1 learns the flag of the other (it sees it in the node iff the
other stayed, i.e., iff it has flag 1); an agent with flag 0 knows that the flags are not (1,1). So the
certificate is used exactly when it is valid, and the roles after protocol L are B for flag 1 and F for flag 0,
consistently.

#### 4.3.4 Role phases

**Lemma 5 (complementary roles).** Let j >= j0. Suppose that when RP_j starts (after a protocol L that may still
be running in its first two rounds) one agent has role F and the other role B, and neither is a helper. Then by
the end of RP_j some agent is informed, or a catch configuration has been seen (mode PC), or an agent has
terminated.

*Proof.* Suppose none of these happens. From round S_j + 2W_j + 3 on, both attempt to move in every round except
rounds of protocol N; F never reverses; B reverses only after theta_j = 9G_j >= 9n consecutive failed attempts
(rounds without an attempt neither count nor reset).
(a) Once the two physical directions coincide, B cannot reverse any more: a co-location would be a catch
configuration (argument of case (S) in Lemma 3), so whenever B fails, F moves (Fact 1) and comes one step closer to
B's node from behind; after fewer than n such rounds F would reach B's node while B stands on its port. So B's
counter stays below n. Thus the same direction lasts until the end of RP_j, and by Lemma 1 both agents are
informed 5n rounds after it begins. So the directions can coincide only during the last 5n rounds.
(b) If the directions coincide at the start, (a) gives a contradiction (R_j - 3 >= 5n). So they are opposite
until B's first reversal, and fixed (F never reverses). Each agent's walk is monotone and
neither is informed, so each moves at most 2n-2 times (Fact 0): at most 4n-4 moves in total. A round without any
move is (Fact 1) a pinned round or a protocol-N round. Call an *encounter* a maximal interval during which the
agents are head-on (it ends when they cross, or with B's reversal), or a protocol-N meeting. After an encounter
that does not end with B's reversal the agents are back to back (they have crossed, or they leave the meeting node
in opposite directions), so the next encounter needs at least n-2 further moves. Hence there are at most
1 + (4n-4)/(n-2) <= 9 encounters (n >= 3). In a pinned round B fails, so an encounter that lasts theta_j rounds makes B
reverse. Hence, if B never reverses, RP_j has at most 3 + (4n-4) + 9 theta_j + 9 <= 85 G_j + 8 < 128 G_j = R_j
rounds, a contradiction. So B reverses by round S_j + 2W_j + 85G_j + 8; then the directions coincide (F never
reverses) and at least 43G_j - 8 >= 5n rounds remain, and (a) and Lemma 1 make both agents informed. QED

**Lemma 6 (roles F, F).** Let j >= j0. Suppose both agents are uninformed and get role F in RP_j because of a
landmark meeting in LW_j at a Look tau0 (protocol L with flags (0,0), or both standing at the landmark at S_j).
Suppose no agent terminates and no catch configuration is seen until the end of LW_{j+1}. Then at the end of
LW_{j+1} some agent is informed, or the roles for RP_{j+1} are complementary.

*Proof.* From tau0 until S_{j+1} + W_{j+1} each agent's walk is monotone: in protocol L a flag-0 agent attempts
one move in its direction d, frozen agents stay, in RP_j both are F (not helpers, being uninformed) and never
reverse, protocol N keeps directions, and in A_{j+1} they move in direction d (the only reversal in LW_{j+1} is at
S_{j+1} + W_{j+1}). Hence an agent that has moved since tau0, has not reversed since tau0, and stands at the
landmark has made a monotone walk from the landmark to the landmark, i.e., at least a full turn of the ring: it is
informed. Also, at
least one agent moves during RP_j: if both stood still at the landmark they would be co-located and attempting
to move every round; with the same port the contention winner would move or produce a catch configuration; with
different ports at most one of them is blocked.

If the directions coincide during RP_j, Lemma 1 gives informed agents. Lemma 1 assumes no co-location, so apply it to a window that starts two rounds after the coincidence begins (correction G4). If the agents are co-located then, for instance after both stood at the landmark, the first contention round lets the winner move, or a blocked winner gives a catch configuration and mode PC. After that they are not co-located, and R_j leaves ample room for the 5n rounds. Otherwise apply Lemma 3 to LW_{j+1}. If
exactly one agent is parked, the roles of RP_{j+1} are complementary. Otherwise there is a landmark meeting in
LW_{j+1}. If its flags are (1,1), both terminate (excluded); if they are (1,0), the roles are complementary. If the
flags are (0,0) or the meeting is in A_{j+1}, neither agent reversed before reaching the landmark, and at least one
of them has moved since tau0; that agent is informed. QED

**Lemma 7 (helper).** Let j >= j0 and let H be a helper in RP_j (h = S_j + 2W_j, P = 6n) while the other agent U
is not a helper. If no co-location occurs at a Look in [h, h+2P], then U is informed at time h + 2P. If a
co-location occurs, both agents terminate within two rounds (remark after Lemma 2).

*Proof.* If U is informed at h we are done; otherwise U is uninformed, has role F or B, and attempts to move in
every round of [h, h+2P) (R_j >= 128n > 2P). H attempts to move in every round, with direction constant on
[h, h+P) and on [h+P, h+2P) and different on the two intervals.
U does not reverse during [h, h+2P): consider a maximal run of consecutive failed attempts of U and let delta be
U's direction and e its edge. In each round of the run e is missing (a contention failure needs a co-location),
so H fails only if it is head-on with U on e. On an interval where H moves in direction delta, H approaches U's node
from behind and would reach it, with U on its port, within n-1 rounds; so the run covers fewer than n rounds of
such an interval. On an interval where H moves in direction -delta, H becomes head-on with U within n-1 rounds and is
then pinned until H reverses. So the run covers at most n-1 rounds of the interval before, one whole interval of
length P, and n-1 rounds after: its length is less than P + 2n = 8n < 9n <= theta_j.
So U's physical direction is constant on [h, h+2P), and on one of the two intervals both agents move in the same
physical direction in every round. That interval has length P = 6n >= 5n, so by Lemma 1 U is informed by
h + 2P. QED

#### 4.3.5 The post-catch protocol PC

PC starts at the read round t0 of a protocol C: both agents are uninformed, stand in the node at the same node,
and agree on the forward direction (the port on which X stood, seen by both). A **cycle** starts at t0 and after
every PC meeting that does not end with termination; at its start both stand in the node at the same node. In the
proofs we use cover coordinates in which forward is +1 and the cycle starts at 0; f is the number of moves of X in
the current cycle (X is at +f), Y is at -s during the bounce and at -s + rho during the return.

**Lemma 8 (soundness of the PC certificates).**
(a) A PC meeting during a bounce happens only when every node has been visited; at such a meeting both agents
stand in the node. (b) During a return, a co-location is a catch configuration; if Y stands on the port
(X caught Y), every node has been visited. (c) If Y returns because beta > s and X stands on the port (Y caught X)
with rho <= 2s, every node has been visited. Hence every agent with cert knows that the ring has been explored.

*Proof.* (a) During a bounce X moves forward and Y backward. A catch configuration is impossible: if X stands on
its port at v (so the edge from v forward is missing in the last round) and Y arrived at v in that round, Y crossed
that same edge backward; symmetrically for Y on its port. So a co-location is a meeting in a node with f + s > 0
and f = -s (mod n), hence f + s >= n, and X's positions [0, f] and Y's positions [-s, 0] cover n+1 consecutive cover
positions, i.e., the ring. (b) In the return both move forward; as in case (S) of Lemma 3, the first co-location is
a catch configuration. If f + s >= n at some time in the cycle, the ring has been covered as in (a). Otherwise
Y stays behind X in cover coordinates until the meeting, and X arriving at Y's node from behind means
f - (-s + rho) is a positive multiple of n, so f + s >= n: covered. (c) The bounce lasted 2s+1 rounds with s moves
and beta = s+1 failures of Y. If f + s >= n at some time the ring is covered. Otherwise Y stays behind X and catches
it at the same cover position: rho = s + f, so rho <= 2s gives f <= s. Then X moved at most s times during the
bounce, so it failed in at least s+1 of its 2s+1 rounds; Y failed in s+1 of them; so in some round of the bounce
both failed, and by Fact 1 (they were not co-located) they were pinned head-on: X at f, Y at the next node forward,
-s = f + 1 (mod n), so f + s + 1 >= n and [-s, f] covers the ring. For an informed agent, cert is trivially sound.
QED

(Within a cycle there is no meeting protocol, so Y attempts to move in every round of the cycle, which the counts
above use. The rule "an informed Y stops bouncing" matters: without it an informed Y could keep walking backward
around the ring, crossing X unseen once per turn while the adversary blocks X in all other rounds, and then leave
X uninformed at Y's deadline. With the rule, (c) is only used for an uninformed Y, whose return was caused by
beta > s.)

**Lemma 9 (PC terminates in O(n)).** Let PC start at t0.
(i) Some agent is informed by t0 + 27n, or both have terminated.
(ii) If an agent A becomes informed at t_A and has not terminated, then by t_A + 9n + 3 either both agents have
terminated (at a PC meeting) or the other agent is informed.
(iii) Both agents terminate by t0 + 48n + 3, and every termination is sound.

*Proof.* (i) In a cycle in which no agent is informed, the bounce lasts at most 2s+1 <= 4n-3 rounds (Y's backward
walk is monotone, so s <= 2n-2 by Fact 0), and the return at most 5n rounds before a meeting (Lemma 1, both move
forward every round). Consider a cycle that ends with a meeting without termination. Then both are uninformed, and
by Lemma 8 and the cert rules it is a catch configuration with X on its port and rho > 2s. Writing the meeting
position of Y as -s + rho = f - kn with k >= 0 (Y is not ahead of X), rho = s + f - kn <= s + f, and rho > 2s gives
f > s, in particular f >= 1. While Y fails during the return, X moves (Fact 1, same direction, no co-location), so
the return has at most rho + f rounds. The cycle therefore lasts at most (2s+1) + (s+f) + f + 3 <= 5f + 4 <= 9f
rounds. X's walk in PC is monotone, so X is informed once the sum of the f's reaches 2n-1. Hence the
non-terminating cycles before that last at most 9(2n-2) rounds in total, and the next cycle at most 9n rounds before
someone is informed: total at most 27n.
(ii) If A = X: Y's current bounce ends within 4n-3 rounds (or earlier, if Y becomes informed), then Y returns; within
5n further rounds there is a PC meeting or both are informed (Lemma 1). At a meeting X has cert and signals; both
terminate at the read round (Lemma 2(b)). If A = Y: Y returns at once, both move forward, and within 5n rounds there
is a meeting (Y signals) or X is informed (Lemma 1).
(iii) An informed agent terminates at a meeting or at its deadline t_A + 12n. At the deadline, by (ii) the other
agent is informed (no meeting has happened since t_A, or A would have terminated); the other then terminates at a
meeting (it signals, even if A has already terminated) or at its own deadline, at most 9n + 3 + 12n after t_A. With
(i): by t0 + 27n + 21n + 3. Soundness: the deadline is used only by informed agents; signals only by agents with
cert (Lemma 8); a receiver terminates only after a signal (Lemma 2(b)). QED

#### 4.3.6 Main theorem

**Theorem.** Algorithm LWR explores the ring and both agents terminate explicitly, from every initial
configuration, against every adversary; no agent terminates before every node has been visited; both agents have
terminated by round 4224n + 48n + 3 < 4300n.

*Proof.* **Safety.** An agent terminates (1) at its helper deadline or its PC deadline - it is informed, hence has
visited every node; (2) after signalling - it is informed (BASE) or has cert (PC, Lemma 8); (3) after receiving a
signal - by Lemma 2(b) the other agent signalled, so (2) applies to it; (4) by the flag certificate - Lemma 4.

**Liveness and time.** If mode PC starts at t0, Lemma 9 finishes everything by t0 + 48n + 3. Terminations in BASE
always involve both agents at the same round (signals, Lemma 2; flag certificate: both have flag 1 and both see
each other in the node), except helper deadlines, which are covered by Lemma 7. So it suffices to follow BASE.

Step 1: by the end of phase j0 + 1 some agent is informed, or PC has started, or both agents have terminated.
Suppose not. Apply Lemma 3 to LW_{j0}. If exactly one agent is parked, the roles of RP_{j0} are complementary and
Lemma 5 gives a contradiction. Otherwise there is a landmark meeting in LW_{j0}: with flags (1,1) both terminate;
with flags (1,0) the roles are complementary (Lemma 5); with flags (0,0), a meeting in A_{j0}, or both agents at the
landmark at S_{j0}, both get role F, and Lemma 6 gives an informed agent by the end of LW_{j0+1} or complementary
roles for RP_{j0+1}, after which Lemma 5 applies. (No helper exists, since nobody is informed.)

Step 2: let H be informed at time t_H while both agents are in BASE. Let RP_k be the first role phase with k >= j0
that starts at or after t_H. H is a helper in RP_k, terminates at h + 2P, and by Lemma 7 the other agent U is
informed by then (or both have terminated at a meeting). U, if not terminated, is a helper in RP_{k+1} and
terminates by its end (if it meets the terminated H earlier, it signals and terminates). By Step 1, t_H is at most
the end of phase j0 + 1, so k <= j0 + 2 and everything in BASE ends by S_{j0+4}.

Time: S_{j0+4} = 132(2^{j0+4} - 1) < 132 * 16 * 2n = 4224n. If PC starts (necessarily before S_{j0+4}), add at most
48n + 3. QED

The bound is linear with a large constant; it was not optimised (the simulations stay below 250n).

### 4.4 Remarks on the paper's claims

- **Post-catch protocol.** The paper's claim in the proof of Thm 7 is that after a catch, LandmarkWithChirality finishes in O(n). It is consistent with Lemmas 8–9, which re-prove it for a simplified version. Two details matter, and both are present in the paper's protocol:
  - An agent that is bouncing and learns n must stop bouncing (the paper's "N time > 0: Return"). Otherwise it can go round the ring, crossing the other agent unseen, and leave that agent uninformed at its own deadline. This was found by reasoning while the protocol was being designed. The bounded safety search of Section 5 found a different bug: a stale counter in the certificate.
  - The certificate "returnSteps ≤ 2·bounceSteps" is sound only when the bounce ended because of blocking.
- **Pseudocode.** The paper's pseudocode names the same algorithm both StartFromLandmarkNoChirality and StartAtLandmarkNoChirality. Its ID bookkeeping ($k_1 = $ T time − 1, …) differs slightly from the prose. Neither affects the results here.

### 4.5 Lower-bound side

These results do not bound general algorithms beyond 2n (Theorem A shows nothing super-linear can hold). They explain the paper's log n and state what any algorithm must achieve. In this section an agent is called **looped** once it has seen the landmark at two different displacements, which is the same as knowing n. Displacement is the agent's net number of moves in its own frame. Results R and U hold with or without chirality.

#### 4.5.1 Termination needs a loop or a co-location

**Lemma R.** Fix a correct algorithm and an execution E on a ring of size n. Let T ≥ 0, and
suppose:
- (a) in rounds 0..T the two agents are never at the same node at a Look;
- (b) agent X has range ≤ n−1 at the Look of round T.

Then X is not in the terminal state in round T.

*Proof.* Let [m, M] be X's displacement interval up to round T, so M − m ≤ n−1. In E, X saw
the landmark at most at one displacement d* ∈ [m, M]. Build an execution E′ on a ring of size
N = n + 2T + 6, as follows.

- Put X at some node, with its left pointing clockwise.
- Put the landmark at X-displacement d* if d* exists, and at M+1 otherwise.
- Put the other agent Y at X-displacement M + T + 3, with either orientation.
- The adversary, in each round r ≤ T: if X's move failed in round r of E, it removes the edge
  X now tries to cross. Otherwise it removes the edge Y tries to cross, if any.

By hypothesis (a), every failure of X in E was caused by a missing edge, not by port
contention. By induction on rounds:
- X has the same state and the same snapshots in E′ as in E. Its moves and failures coincide.
  It sees the landmark exactly at displacement d*, because N > M − m + 2, so no other
  displacement in [m, M] is congruent to d* mod N.
- Y moves only in rounds in which X fails, so at most T+1 times. Y stays within displacements
  [M+2, M+2T+4] of X's frame. That interval is disjoint mod N from [m, M], so X never sees Y.

At round T, at most (M−m+1) + (T+2) ≤ n+T+2 < N nodes have been visited in E′. If X were
terminal by round T in E, it would be terminal in E′ before the exploration is complete, which
contradicts correctness. ∎

**Corollary R′ (first termination).** In every execution of a correct algorithm, at the first
round in which some agent enters the terminal state, either the agents have been co-located at
some round so far, or both agents have looped.

*Proof.* Let X terminate first, in round T₁, with no co-location so far. By Lemma R, X has
looped. If Y also terminates in round T₁, apply Lemma R to Y. Otherwise continue the execution
as follows: X is terminal and never moves, and in every later round the adversary removes the
edge that Y tries to cross. Then Y never changes node and is never co-located with X. Its range
is frozen at its value at T₁. By correctness Y terminates at some T₂, and Lemma R at T₂ shows
that Y had looped, already by T₁. ∎

**Lemma K (knowledge).** If X terminates first, in round T₁, then *every* execution in which X
has the same view up to T₁ (on any ring size, any start, any orientation, any adversary) has a
co-location, or both loops, by T₁.

*Proof.* Apply Corollary R′ to each such execution. If in it Y terminates before T₁, apply it
at Y's termination round. ∎

So the worst-case termination time is at least the value of the **loop-or-meet game**: the
adversary must avoid co-location and keep at least one agent unlooped. Lemma K adds that the
first agent to terminate must *know* that the other has looped.

#### 4.5.2 An unconditional bound: 2n rounds

**Theorem U.** Let n ≥ 3. For every correct algorithm, with or without chirality, there is an
execution on a ring of size n in which no agent terminates in rounds 0, 1, …, 2n−1.

*Proof.* Start the agents at distinct nodes. In every round the adversary uses the following
rule ("one mover").
- If both agents try to cross the same edge from its two ends, remove that edge.
- Otherwise, if X tries to move, remove X's edge, unless that would let Y step onto X's node.
  In that case remove Y's edge instead.
- If neither of these applies, remove Y's edge (if Y tries to move).

If removing X's edge would let Y step onto X's node, *and* removing Y's edge would let X step
onto Y's node, then the agents are trying to cross the same edge from its two ends, which is the
first case. Hence the agents are never co-located, and at most one of them changes node per
round. Range ≤ number of moves, so after T ≤ 2n−1 rounds one agent has
made ≤ n−1 moves and has not looped. Corollary R′ then shows that nobody has terminated. ∎

Remarks.
- This is a small strengthening of Obs. 3 (2n−3 for exploration only). It does not use the
  absence of chirality.
- I did not find a no-chirality-specific improvement of the constant. Symmetric adversaries let
  both agents move in the same round, which is worse for the adversary than "one mover". The
  natural improvement would come from Lemma K (the terminator must know that the other has
  looped), but the obvious alternative executions again give only 2n.

#### 4.5.3 Restricted class: oblivious label schedules — Ω(n log L), hence Ω(n log n)

##### 4.5.3.1 Definitions

- A *schedule* is a map x : ℕ → {+1 (left), −1 (right)}.
- An algorithm has a **label-oblivious continuation from round t₀** if there are a label map
  (labels being functions of an agent's view at round t₀) and schedules x_λ such that, from
  round t₀ on, an agent with label λ tries in each round t to move in direction x_λ(t) of its
  own frame. This holds as long as it has not looped and has not been co-located with the other
  agent; what it does afterwards does not matter. The agent never stays put voluntarily.
- A set Λ′ of L labels is **realisable at t₀ with spread ρ** on rings of size n if, for every
  ordered pair (λ, λ′) of distinct elements of Λ′, there is an execution prefix up to round t₀
  with opposite orientations in which:
  - the agents are never co-located;
  - A has label λ and B has label λ′ at round t₀;
  - each agent's positions in rounds 0..t₀ lie in an arc of at most ρ nodes.

##### 4.5.3.2 The centre-tracking adversary (CTA)

Let σ = opposite, with A's left = clockwise (+1) and B's left = −1. Unwrap positions to
integers p_A, p_B with g := p_B − p_A ∈ [1, n−1] at round t₀. In round t the physical
directions are a = x_A(t) and b = −x_B(t). Write
- c = (p_A + p_B)/2, the centre;
- F(t) = Σ_{u=t₀}^{t−1} (x_A(u) − x_B(u));
- Ĉ(t) = c(t₀) + F(t)/2, the *intended centre*: it is where the centre would be if no agent
  were ever blocked, since a + b = x_A − x_B.

CTA, in each round:
1. a = b (same physical direction): remove nothing; both move. g is unchanged, and c and Ĉ both
   move by a.
2. a = −b and head-on adjacent ((g = 1, a = +1) or (g = n−1, a = −1)): remove the edge between
   them (a pin).
3. a = −b and about to meet at a node ((g = 2, a = +1) or (g = n−2, a = −1)): remove the edge
   of one agent. Blocking B moves c by a/2; blocking A moves c by b/2 = −a/2. Choose the one
   that brings c − Ĉ to 0 if it is ±1/2, and either one if it is 0.
4. Otherwise: remove nothing; both move (g changes by ±2 and stays in [1, n−1]).

**Lemma C.** Let n ≥ 4. While both agents follow their schedules, CTA removes at most one edge
per round, g(t) ∈ [1, n−1] (so the agents are never co-located and never cross), and
|c(t) − Ĉ(t)| ≤ 1/2.

*Proof.* Induction over the four cases.
- Ĉ moves only in case 1, where c moves equally.
- In case 3, c − Ĉ ∈ {−1/2, 0, 1/2} beforehand, and both signs ±a/2 are available, so the new
  value is again in {−1/2, 0, 1/2}.
- g leaves [1, n−1] only through a step of −2 from g = 1 or 2, or of +2 from g = n−1 or n−2.
  These are cases 2 and 3.
- In case 1 nobody can step onto the other's node, because g ≢ 0 (mod n). ∎

##### 4.5.3.3 Pigeonhole on quantised walks

**Lemma Q.** For each label λ let E_λ(t) = Σ_{u=t₀}^{t−1} x_λ(u). Let s ≥ 1, K ≥ 0 and
L > 3^K. Then among L labels there are λ ≠ λ′ with |E_λ(t) − E_λ′(t)| < 3s for all
t ∈ [t₀, t₀+Ks].

*Proof.*
- Let Q_λ(k) = ⌊E_λ(t₀+ks)/s⌋ for k = 0..K. Then Q_λ(0) = 0, and |E_λ(t₀+(k+1)s) −
  E_λ(t₀+ks)| ≤ s gives Q_λ(k+1) − Q_λ(k) ∈ {−1, 0, 1}. So there are at most 3^K sequences,
  and two labels share one.
- At the sample times, the two walks are in the same level interval, so they differ by < s.
- In between, F changes by at most 2 per round, so by at most 2s within a sampling period. ∎

##### 4.5.3.4 The theorem

**Theorem B.** Let n ≥ 48 and s = ⌊n/24⌋. Suppose the algorithm has a label-oblivious
continuation from t₀, and a set Λ′ of L labels is realisable at t₀ with spread ρ ≤ n/4 + 5.
Then for every T with 3^{⌈(T−t₀)/s⌉} < L there is an execution in which no agent terminates by
round T. In particular, the worst-case termination time is ≥ t₀ + s·(⌈log₃ L⌉ − 1).

*Proof.*
1. Take λ ≠ λ′ from Lemma Q with K = ⌈(T−t₀)/s⌉, and the prefix that realises (λ, λ′).
2. From round t₀ on, run CTA. By Lemma C there is no co-location, and
   |c(t) − c(t₀)| < 1.5s + 1/2. So p_A(t) = c(t) − g(t)/2 ∈ [c(t₀) − 1.5s − n/2, c(t₀) + 1.5s].
   This interval has length 3s + n/2 and contains p_A(t₀).
3. Adding the prefix positions (an arc of ≤ ρ nodes through p_A(t₀)), A's range is
   ≤ ρ − 1 + 3s + n/2 ≤ 7n/8 + 4 < n. The same holds for B.
4. So up to T neither agent loops or is co-located: both keep following their schedules, and
   Lemma R applies. ∎

**Corollary B (the paper's framework).** Fix any function d(ID, t) ∈ {left, right}. Consider
the paper's algorithm LandmarkNoChirality with its schedule direction(ID, t) replaced by d, and
in particular the paper's algorithm itself:
- go left until the first failed move;
- then right until the second;
- the ID is an injective function of (r₁, r₂ − max(r₁, r₃), max(0, r₃ − r₁));
- then follow d(ID, t) until a catch or until n is known.

For n ≥ 64, its worst-case termination time is ≥ ⌊n/24⌋·(⌈log₃⌊n/16⌋⌉ − 1) = Ω(n log n).
So **within the paper's framework, n log n is optimal for every choice of schedule.**

*Realisation.* Let R = ⌊n/16⌋, Δ = R+1 and t₀ = R + Δ + 1. The setup:
- σ = opposite;
- A at node 0 with left = +1, and B at node ⌊n/2⌋ with left = −1, so they head towards each
  other;
- the landmark at ⌊3n/4⌋.

For r ≠ r′ in [1, R], the adversary removes A's edge exactly in rounds r and r+Δ, B's edge
exactly in rounds r′ and r′+Δ, and nothing else before t₀. These four rounds are pairwise
distinct, because Δ > R. Then:
- A's ID is a function of (r, Δ, 0), injective in r. In particular r₃ = 0: the landmark is never
  visited, so the state AtLandmark is never entered.
- Each agent stays within distance t₀ ≤ 2R+2 of its start, so ρ ≤ 4R+5 ≤ n/4 + 5.
- The agents stay ≥ n/2 − 4R − 5 > 0 apart, and nobody loops or is caught.

So Λ′ = {ID(r) : r ≤ R} is realisable, with L = R.

##### 4.5.3.5 Remarks

- **Partial complementarity.** A simpler block argument (blocks of length m/2; complementarity on a block is a
  complete bipartite relation, and covering $K_L$ by bipartite graphs needs $\log_2 L$ of them) bounds only the
  time until a *fully* complementary window of length m. Theorem B also covers *partially* complementary
  windows: under CTA, survival depends only on the drift F of the intended centre, and Lemma Q bounds that
  drift for some pair whatever the schedules are.
- **Correctness forces many labels.** If two realisable views got the same label, then F ≡ 0, CTA
  survives forever, and the algorithm never terminates. So a correct label-oblivious algorithm
  must separate every realisable clique of views. For the paper's procedure, the realisable
  clique above has size ⌊n/16⌋. The adversary picks each agent's first failed move independently,
  and the same construction works for any procedure that starts with "go one way until blocked"
  and stays far from the other agent and from the landmark for Θ(n) rounds.
- **What "label" can mean.** Theorem B allows *any* map from views to labels, and *any*
  symmetry-breaking prefix, as long as a large realisable clique exists. It does not allow the
  motion after t₀ to react to blocks or to landmark sightings. Section 4.5.4 shows that this
  restriction is essential to the proof method.

#### 4.5.4 Adaptivity beats the centre-tracking adversary

**Proposition C.** Consider the setting of Theorem B, with labels in $[1, n/8]$, n even and an odd initial gap. A four-step adaptive continuation beats CTA in about 2.4n rounds:
1. go left until blocked;
2. go right until blocked;
3. go right for m rounds, then left until blocked;
4. compare the timing of that last pin with one's own label, and pick a direction.

Why this works:
- Every failure under CTA is then a pin, seen by both agents in the same round.
- The timing of the third pin tells each agent which label is larger.

A simulation over all label pairs (n = 16 … 1024) shows both agents looped by 2.38n.

So a super-linear lower bound would need an adversary that corrupts timing with single blocks. Algorithm LWR shows that even this does not help: its landmark window reads *position*, which blocks cannot change.

The lower-bound attempt also found, independently, a second O(n) candidate that was not completed:
- reversal only after a blocked streak proportional to the round in which the streak began;
- a four-way landmark "class" read during sweeps;
- a landmark race for the symmetric "refuge" configuration (n odd, landmark antipodal to the pin edge).

It is not needed given LWR, but it supports the conclusion.

## 5. Computer checks

All code is in `search/dynamic-ring/` (Python, standard library; run with `.venv/bin/python`). Total CPU time was about 3 minutes on one core, including re-runs by this session.

| file | what it checks | result |
|---|---|---|
| `alg_lw_check.py`, `alg_lw_table.py` | Lemma 3 as a two-player game solved exactly by memoised search. State: positions, directions, parked flags, last-round failures. Every start with distinct nodes and every W ≤ 3n. A co-location anywhere counts as a loss for the adversary. | Re-run here for n ≤ 9: the adversary keeps both agents off the landmark exactly when W ≤ 2n − 6 (n ≥ 4); W = 2n is safe. |
| `alg_lw_coloc.py` | the same with co-located starts and port contention | safe for W ≥ 2n − 4 (n ≤ 11) |
| `alg_lw_mp.py` | the same where a meeting at a non-landmark node only costs one round in which both stay (protocol N), as in the algorithm; co-located starts included | Re-run here for n ≤ 9: largest unsafe W = 2n − 5; W = 2n safe. This solver omits a protocol-N round at S_j after a co-located start. |
| `alg_twin_check.py` | simultaneous arrivals at the landmark in the second half: flags are equal, and flags (1,1) imply that the second-half walks cover the ring | n ≤ 9, W = 2n: no violation |
| `alg_lmeet_check.py` | Lemma 4 for every landmark meeting in the second half (first and second arrivals) | n ≤ 8, W ∈ {n−2, 2n, 3n}: no violation, and all three flag patterns occur. Re-run here for n ≤ 7. |
| `alg_sim.py`, `alg_run*.py` | Full simulator of LWR. Agents use only local information; port contention and unseen crossings are modelled. Adversaries: random; greedy (four objectives); a static missing edge; a periodically moving edge; a "pinner"; and one that targets the post-catch protocol. | About 600 runs, n = 4 … 48: no early termination, every run terminates, worst time about 240n. `alg_run4.py` re-run here: 0 errors. |
| `alg_safety_dfs.py` | Exhaustive search over adversary choices (missing edge, contention winner) for n = 3 with shortened phases, depth 40, 60 s cap | Found one real bug: a post-catch certificate read a counter before it was updated. The bug is fixed. 724k states afterwards with no violation. This search is not complete. |
| `lb_cta.py`, `lb_cta_sample.py` | CTA invariants (Lemma C) and the survival of CTA against the paper's own schedule | 200 random schedule pairs show no violation. Survival is 26n at n = 128 and 58n for n = 256 … 2048, consistent with Θ(n log n) at the paper's power-of-two padding. |
| `lb_adaptive_vs_cta.py` | Proposition C | both agents looped by 2.38n (n = 16 … 1024) |

**Corrected threshold (F1).** The referee wrote an independent solver from the rules (`review/lw_game.py lw 11`). It allows every initial configuration: agents holding a port at S_j, co-located starts with or without prior co-location, and a protocol-N round pending at S_j. With it, the adversary keeps both agents off the landmark **exactly when W ≤ 2n − 4** (n = 4 … 11), and W ≥ 2n − 3 is safe. The extra round comes from a co-located start that triggers protocol N at S_j. LWR uses W ≥ 2n, so Lemma 3 holds with a margin.

**Referee's independent checks** (about 6 CPU-minutes; code in `search/dynamic-ring/review/`, written from the report's text, not from the author's code):

| script | what | result |
|---|---|---|
| `lw_game.py lw 11` | exact game for Lemma 3, every start | adversary wins exactly for W ≤ 2n−4 (n = 4…11); n = 3: only W ≤ 1 |
| `lw_game.py l4 11` | exhaustive check of Lemma 4 over the whole window, with parking and protocols N and L; tracks the nodes visited from Look W on | n = 3…11, W ∈ {n−2, n, 2n}: no violation, all flag patterns occur; the mutant "flag 1 without a failure" gives 122 violations at n = 6 |
| `lwr_sim.py` with `run_sim.py`, `run_sim2.py`, `run_sim3.py` | independent simulator with the exact constants. Adversaries: random, Lead, Alternate, PinNearL, Greedy, Keeper, PinUntil(k), PassBlockX, Symmetric (the refuge), OneMover, Starve, StarveThenKeep, Mixed | 624 + 108 936 + 11 423 runs, n = 3…30, co-located starts included: 0 errors; worst time 260n; every termination route occurs (flag certificate in 9 195 runs, helper and PC deadlines in 7 499 runs) |
| `mutants.py` | mutation tests | caught: "reverse at W without a failure", "no reversal at W"; **not caught**: "helper P = 2n", "PC deadline 3n", "informed Y keeps bouncing" |

**Limits of the simulations (S1).** No simulation, the author's or the referee's, exercises the margins of Lemma 7 (the helper's P = 6n against the threshold θ_j) or of the post-catch deadlines (12n, and the rule that an informed Y stops bouncing). The three mutants above survive. For those parts the evidence is the written proofs (Lemmas 7–9), which the referee re-derived by hand, and nothing else. The simulations confirm only that the unmutated algorithm behaves correctly against the adversaries tried.

## 6. Caveats

1. **Refereed, not machine-checked.** The proof of Theorem A (Section 4.3) is long. The referee (`proof/dynamic-ring-landmark-review.md`) re-derived every lemma by hand and found no mathematical error, only presentation gaps, which are now fixed. Lemmas 3 and 4 are confirmed by two independent exhaustive solvers on small rings. Lemmas 7–9 rest on the hand proofs alone (S1, Section 5).
2. **Model assumptions used** (all as in the paper):
   - (a) an agent standing on a port may step back into the node (paper state FComm). This is used only in the meeting protocols.
   - (b) an agent sees on which port a co-located agent stands;
   - (c) the loser of port contention knows it failed;
   - (d) FSYNC with a common round counter from round 0.

   Crossing detection is the adversary's choice (the paper: crossing agents "might not be able to detect each other"). LWR ignores it, so it is correct whether or not a crossing is detected.
3. **Constants.** The proof gives at most about 4300n rounds; the simulations stay below 250n. Nothing was optimised.
4. **Scope.** FSYNC only. The landmark window uses the common clock, and the fact that a parked agent stays visible at the landmark. The paper's SSYNC models (NS, PT, ET) are not addressed.
5. **Theorem B.** It covers schedules that do not react to blocks or landmark sightings after the symmetry-breaking prefix, and agents that never stay voluntarily. It is a statement about a class of algorithms, not about the problem.

## 7. What remains open

- A machine check of Lemmas 5–9, for instance a model check, or simulations that kill the mutants of Section 5. Ideally also a cleaner, shorter proof with better constants.
- The best constant: between 2n (Theorem U) and about 4300n (proved), or about 260n (simulated). It is open whether the absence of chirality costs anything at all in the constant.
- The SSYNC variants of the paper (NS, PT, ET models) with a landmark and no chirality.
- Whether the landmark-window idea, or a "mutual-exclusion resource" in general, removes the log n factor elsewhere. A candidate is gathering in dynamic rings without chirality or crossing detection, where a landmark is available.

**Survey update suggested.** For `dynamic-exploration.json`, variant `ring`, optimality.time: Θ(n) also without chirality, with this report as the source (refereed; see `proof/dynamic-ring-landmark-review.md`).
