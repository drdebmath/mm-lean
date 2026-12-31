# Terminating dispersion on rings with invisible terminated agents: the promise k = n, the promise k = o(n), and constant success probability

Follow-up to `proof/dispersion-ring.md` (and its review `dispersion-ring-review.md`), which showed
that in the model M_inv (terminated agents cannot be detected) no uniform algorithm achieves
terminating dispersion on rings from arbitrary configurations with probability 1 or w.h.p.
(Theorem 1 there), and listed three open sub-questions. This report settles all three to the
extent stated below. Agents = robots of the survey; "uniform" = the transition rule (and memory
size) does not depend on n or k.

## Verdict (short)

| Question | Answer | Confidence |
|---|---|---|
| (1) Promise k = n, O(1) bits, invisible terminated agents, n unknown | **Possible.** Algorithm *Fenced-Settle*: O(1) bits, correct with probability 1 (safety is deterministic, termination is almost sure), all agents terminate within 3(n−1) + O(log n) rounds w.h.p. (Theorem A). Theorem 1 of `dispersion-ring.md` does not apply: its lone agent comes from a k = 1 instance, which the promise excludes, and under Fenced-Settle a lone agent never terminates on its own. | High (full proof + simulation of 3,000 instances with k = n and 1,500 with k < n) |
| (3) Constant success probability, no promise | **Impossible, in the strongest sense.** For every uniform algorithm, the worst-case success probability over n-node instances tends to 0 as n → ∞ (Theorem B). This strengthens Theorem 1 (σ ≤ 1/(1+p_A)) to σ = 0. Technique: the dispersion counterpart of Itai–Rodeh 1990 Thm 4.2 / AAHK / Doty–Eftekhari ("correctness probability cannot be bounded away from 0"). | High (short proof) |
| (2) Promise k ≤ f(n) (e.g. k = o(n)), O(1) bits | **Dichotomy for probability 1 / w.h.p.:** if f is bounded (k ≤ K, K a known constant) there is an O(1)-bit algorithm that succeeds with probability 1 (Counter-Settle with N = K). If f is unbounded, every uniform algorithm fails with probability ≥ c_A·min(1, f(n)²/n) on some n-node instance (Theorem C); so no algorithm succeeds with probability 1, nor with probability ≥ 1 − 1/n for all n, and if f(n) ≥ C√n not even with probability 1 − o(1). **Open:** constant success probability for √n ≲ f(n) ≤ αn, and success 1 − O(f²/n) for f = o(√n). | High for the stated bounds; the remaining regime is open |

The picture: the obstacle is the k = 1 instance. If a lone agent must terminate (with any
positive probability) before meeting anyone, then on k = n instances with many lone agents and one
hole the algorithm fails with probability → 1 (Theorem B). The promise k = n removes the k = 1
instance, and then fenced arcs of terminated agents make termination locally safe (Theorem A).
A promise k ≤ f(n) keeps the k = 1 instance but removes the "one hole" instances, leaving a
quantitative gap.

## 1. Model

As in `dispersion-ring.md` §1 (Molla & Moses, TAMC 2019 / arXiv 1902.10489, §2; Das, Bose & Sau,
arXiv 2008.00701, §2), checked again in the local PDFs:

* Ring C_n, n ≥ 3, anonymous nodes, ports 0/1 at every node chosen by the adversary, no relation
  between the two ends of an edge (no orientation, no chirality). An agent knows the port it
  entered through.
* k ≤ n anonymous agents with identical programs, private fair coins, O(1) bits of memory. They
  know neither n nor k (except for an explicit promise, see below).
* Synchronous rounds, all agents start in round 0. Each round: co-located agents first exchange
  messages in a finite number of sub-rounds, which costs no rounds (Molla–Moses: "bounded, but
  free"; the number of sub-rounds may be random, as for LLE, which is bounded only w.h.p. but ends
  with probability 1); then each agent
  moves through a port or stays. Das–Bose–Sau: agents cannot see each other, they only receive
  broadcasts, with 0 / 1 / many collision detection; this is what Local Leader Election (LLE)
  uses, and LLE elects exactly one leader among the co-located participants, ending with
  probability 1 (O(log k) sub-rounds w.h.p.). Agents do not know the round number (Molla–Moses),
  but they can keep the round number modulo a constant, since they all start together.
* **M_inv:** a terminated agent stays on its node forever, never moves or communicates, and
  cannot be distinguished from an empty node (Das–Bose–Sau §3.2 explicitly; Molla–Moses §7–8
  implicitly). It still counts in the final configuration.
* **Success:** all agents terminate within finitely many rounds and the final configuration has at
  most one agent per node. Correctness "with probability 1" or "w.h.p." (≥ 1 − n^{−c}, measured
  in the ring size n).
* **Promises.** (1) *k = n*: every instance has exactly as many agents as nodes (n still
  unknown). (2) *k ≤ f(n)*: instances are restricted to k ≤ f(n), for a fixed function f; the
  algorithm may depend on f only through being designed for it (it is still uniform, i.e. its
  rule does not depend on n). With the promise k = n, success means a final configuration with
  exactly one agent on every node.

## 2. Literature

Method: the searches of `dispersion-ring.md` §2 (forward citations of Molla–Moses and
Das–Bose–Sau through the Semantic Scholar API, WebSearch in standard and extended mode) were
repeated with the promise k = n and "success probability" in mind, by a delegated literature
agent that read abstracts and the relevant full-text passages; I checked the model passages of
the two posing papers myself in the local PDFs.

| Paper | Model | Result | Answers / implies our questions? |
|---|---|---|---|
| Molla & Moses, TAMC 2019, arXiv 1902.10489 | anonymous, randomized, synchronous, no knowledge of n, k; terminated robots treated as empty (§7–8) | Rooted algorithms terminate; Arbitrary-Graph (random walks) never terminates; informal argument that settled robots must stay active since they cannot count to the cover time; Open Problem 1 | Poses the question. Their informal claim is refuted for rings under k = n by Theorem A |
| Das, Bose & Sau, arXiv 2008.00701 (DAM 2023) | anonymous, randomized, rooted; "a robot cannot distinguish between an empty node and a node with a terminated robot" | Terminating rooted dispersion, O(log Δ) bits | No; restates the non-rooted terminating question |
| Molla, Mondal & Moses, arXiv 2004.11439 (ALGOSENSORS 2020, TCS 2021) | ring, **k = n**, arbitrary start, unique IDs, Byzantine robots, robots **know n**; terminated robots "become invisible" | Terminating Byzantine dispersion | No: IDs and known n. Shows k = n + invisible terminated robots is an accepted setting |
| Kaur, Gorain & Mondal, arXiv 2410.19468 (and *D-2-D with termination by a strong team*, CALDAM 2024) | **exactly n agents** (resp. n+1), arbitrary start, IDs, O(log n) bits, deterministic, no global knowledge | Terminating distance-2 dispersion / MIS, leader election | No (different problem, IDs). Closest constructive analogue of using k = n: an agent that sees an unsettled neighbouring node knows the task is unfinished |
| Sudo, Shibata, Nakamura, Kim, Masuzawa, arXiv 2310.04376 (DISC 2024, Distrib. Comput. 2025) | IDs, deterministic | Termination note: existing general-configuration algorithms need synchrony + global knowledge, or detection of terminated agents | No; consistent with Theorems B, C |
| Shibata, Mega, Ooshita, Kakugawa, Masuzawa, JPDC 2018 | anonymous deterministic agents with tokens, asynchronous unidirectional ring | Uniform deployment with termination detection impossible without knowledge of k or n; the proof embeds a ring into a larger ring with half the density | Analogue of Theorem 1/B for a different problem; its density-changing proof does not apply under k = n (and indeed Theorem A shows the promise changes the answer for dispersion) |
| Itai & Rodeh, Inf. Comput. 88 (1990), §4 | anonymous asynchronous message-passing ring | Thm 4.2: no processor-terminating algorithm computes the ring size correctly with probability α > 0 when n is unknown | **Technique of Theorem B** ("error cannot be bounded away from 1"); different problem and model |
| Abrahamson, Adler, Higham, Kirkpatrick, PODC 1986 / TR 86-26; JACM 1994 | anonymous asynchronous ring, solitude verification | With n unknown, no distributively terminating algorithm is correct with probability bounded away from 0 | Same phenomenon as Theorem B, different problem |
| Doty & Eftekhari, PODC 2019, arXiv 1808.08913 | uniform population protocols (random pairwise interactions) | Uniform protocols for non-constant-time tasks cannot terminate with probability bounded above 0 (dense initial configurations) | Strongest analogue of Theorem B, different model |
| Filling problem (Hsiang et al. 2002; Hideg & Lukovszki 2017–18) | robots enter through doors | Rooted by construction | No |

**Verdict.** I found no paper that treats terminating dispersion by anonymous agents from
arbitrary configurations under the promise k = n (question 1), none that proves a
dispersion-specific impossibility in M_inv, and none on constant success probability. Theorem A
appears to be new (moderate-to-high confidence; it is an elementary construction, so a folklore
version cannot be excluded). Theorem B is new as a statement about dispersion, but its technique
is classical: it is the mobile-agent counterpart of Itai–Rodeh Thm 4.2, AAHK's solitude
verification bound and Doty–Eftekhari's result that uniform protocols cannot terminate with
probability bounded away from 0. Theorem C (the f(n)²/n bound and the bounded/unbounded
dichotomy) was not found anywhere. Note that the classical lifting proofs change the density of
processors or agents, which is why they cannot rule out the promise k = n; Theorem A shows that
this is not just a gap in the proofs.

**Could not access:** the full text of *Dispersion on directed anonymous graphs* (JPDC 2025; 403,
snippets say it is non-terminating unless parameters are known); full texts of several 2026
journal versions (TCS / JCSS / SN Comput. Sci.) whose earlier versions use IDs; the JACM 1994
version of AAHK (the 1986 technical report was used); the DAM version of Das–Bose–Sau. DBLP's API
was not used (bot wall in the earlier round); Google Scholar only through WebSearch.

## 3. Method

* Re-read Theorem 1 of `dispersion-ring.md` and located the exact place where it uses the k = 1
  instance (Step 1: the lone agent must terminate with probability ≥ σ). Under the promise k = n
  the only k = 1 instance is n = 1, which is not a ring, so nothing forces a lone agent to
  terminate. This suggested an algorithm in which no agent ever terminates on its own.
* For (1): the danger in M_inv is an active agent that settles on a node whose agent has already
  terminated, because the node looks empty. Fenced-Settle keeps every maximal arc of terminated
  agents bordered on both sides by active settled agents ("fences") that know which of their
  ports leads into the arc; moving agents learn from fences whether they are crossing an arc, and
  settle only at genuine holes. Termination of an agent is made locally safe by a three-agent
  handshake. The promise k = n is used only for liveness: with k < n the agents next to a
  permanent hole can never terminate (consistent with Theorem 1).
* For (3): re-ran the indistinguishability argument with two changes: average over the position
  of the lone agent instead of fixing its displacement, and use L lone agents instead of one.
* For (2): the same arguments with groups of size ≤ f(n), plus a second-moment (Bonferroni)
  calculation.
* Simulation of Fenced-Settle under adversarial-looking and random configurations, with random
  port labels and assertions of every invariant (`search/dispersion2/fence_sim.py`).

## 4. Results

### 4.1 Why Theorem 1 of `dispersion-ring.md` does not cover the promise k = n

Theorem 1's combined instance (lone agent c plus a group of n−1 agents) does have k = n. But
Step 1 uses the k = 1 instance on C_n to conclude that the lone agent terminates with probability
≥ σ, independently of n. Under the promise k = n, the k = 1 instance would be C_1, which is not
a ring (n ≥ 3), so the algorithm owes nothing to a lone agent, and the law of its termination time
may well be "never". In Fenced-Settle, an agent terminates only after each of its two neighbours
has either visited it as a helper or terminated (a flagged side needs no visit); a lone agent with
nobody around has neither, so it never terminates. So the coupling of
Theorem 1 cannot even start. (Theorem B below shows that this is exactly the point: any algorithm
in which a lone agent terminates with positive probability fails on k = n instances with
probability → 1.)

### 4.2 Theorem A (promise k = n): Fenced-Settle

**State of an agent** (O(1) bits):
* status ∈ {extra, settled, terminated} (initially extra);
* entry ∈ {⊥, 0, 1}: the port through which it last entered a node (initially ⊥);
* for an extra: arc ∈ {0, 1}, its belief "the node I am at belongs to an arc of terminated
  agents" (initially 0);
* for a settled agent: flag[0], flag[1] ∈ {0, 1}, meaning "the neighbour behind port p is
  terminated" (set to (0, 0) when the agent settles); role ∈ {candidate, helper}; a target port
  tp; a bit commit;
* the round number mod 3; the O(1) bits of LLE.

The settled agent at node v is the *owner* of v. *Exit port* of an extra: 0 if entry = ⊥, else
1 − entry (keep going straight).

**Phase j** consists of rounds 3j, 3j+1, 3j+2.

*Round 3j (settling and moving extras).* At every node v:
1. If v has an owner (it is always at home in this round), the owner broadcasts flag[0], flag[1];
   each extra at v sets arc := flag[its exit port].
2. If v has no owner, the extras at v with arc = 0 (if any) run LLE; the leader becomes settled
   at v with flag = (0, 0). (Extras with arc = 1 do not take part.)
3. Every settled agent draws its role for this phase: if flag = (1, 1) it is a candidate;
   otherwise, with probability 1/2 it is a candidate, and with probability 1/2 a helper with a
   target port tp chosen uniformly among the ports p with flag[p] = 0. It sets commit := 0.
4. Every extra moves through its exit port (and records its entry port). Settled agents stay.

*Round 3j+1.* Every helper moves through tp. Everyone else stays.

*Round 3j+2.* At every node v whose owner is a candidate (and hence at home): the helpers present
announce their entry port at v (helper with entry port 0 in one sub-round, entry port 1 in the
next, so there are no collisions). If for both ports p of v, either flag[p] = 1 or a helper
entered v through p, then the owner **commits**: it broadcasts "commit"; every helper present
sets commit := 1; every extra present sets arc := 1; and the owner terminates at the end of the
round. Then every helper moves back through the port it entered by (so it is home at round
3j+3) and, if commit = 1, sets flag[tp] := 1.

Extras never stop except by settling; settled agents leave their node only as helpers, in rounds
3j+1 and 3j+2, when no extra moves and nobody settles.

**Theorem A.** Under the promise k = n, in M_inv, on every ring C_n (n ≥ 3) with any port
labelling and any initial configuration, Fenced-Settle uses O(1) bits per agent and:
(a) (safety, deterministic) no node ever holds two agents that are settled or terminated, and in
particular the final configuration, if reached, is dispersed;
(b) every extra settles by phase k − 1, i.e. by round 3(k−1) (this holds for every k ≤ n);
(c) with probability 1 every agent terminates, and with probability ≥ 1 − n^{−c} all have
terminated by round 3(n − 1) + 96(c+1) ln n + 3.
Each round's LLE ends with probability 1, in O(log n) sub-rounds w.h.p.

The algorithm never uses the promise; it only needs it for liveness. For k < n it remains safe,
all extras still settle by phase k − 1, but the agents next to a permanent hole never terminate.

**Proof.** Call a node *terminated* if a terminated agent is on it, *owned* if a settled (active)
agent has it as home, and a *hole* otherwise. We prove that the following hold at the start of
every round 3j:

* (I1) every node has at most one agent that is settled or terminated on it (as home);
* (I2) for every owner at v and every port p of v: flag[p] = 1 iff the neighbour behind p is
  terminated;
* (I3) every extra with arc = 0 is on a node that is not terminated; every extra with arc = 1 is
  on a node that is terminated or owned;
* (I4) both neighbours of every terminated node are terminated or owned (never holes);
* (I5) owners never become extras again and terminated agents never move (trivial from the
  rules).

At round 0 there are no settled or terminated agents and all extras have arc = 0, so (I1)–(I4)
hold. Assume they hold at round 3j.

*Round 3j.* All owners are at home (helpers returned in round 3j−1). Consider an extra e at v.
- If v is owned, e copies the exact flag of its exit port (I2). It then moves to the neighbour w
  behind that port. If the flag was 1, w is terminated; if it was 0, w is not terminated, and no
  agent terminates before round 3j+2. So (I3) holds for e at round 3j+1.
- If v is not owned and e has arc = 1, then v is terminated by (I3). Its exit neighbour w is
  terminated or owned by (I4), so (I3) holds for e at w.
- If v is not owned and e has arc = 0, then v is not terminated (I3), so v is a hole. LLE elects
  exactly one agent among such extras and it settles at v; this is the only way a node acquires
  an owner, and it happens only at a hole, so (I1) is preserved. The neighbours of a hole are not
  terminated (contrapositive of (I4)), so the new owner's flags (0, 0) are exact: (I2) holds. The
  other extras move on to a neighbour of the hole, which is not terminated, keeping arc = 0:
  (I3) holds.
(I4) is unaffected: the new owners make holes owned, they never create holes.

*Rounds 3j+1, 3j+2.* No extra moves, nobody settles, flags change only at round 3j+2, and
terminations happen only at the end of round 3j+2. Suppose the owner V of v commits. For each
port p of v, either flag[p] = 1, so the neighbour behind p is terminated (I2), or a helper came
through p; a helper is the owner of the neighbour behind p (it moved one step from home), so
that neighbour is owned, and since it is a helper in this phase it does not commit in this
phase. Hence after V terminates, both neighbours of v are terminated or owned: (I4) holds for v,
and for other terminated nodes it is preserved because owned nodes only change to terminated.
Two adjacent owners cannot both commit in the same phase (each would need the other as a
helper). The owners next to v are exactly the helpers that visited v, and they set the flag of
the port leading to v when they return, before round 3j+3: (I2) holds. Every extra on v at round
3j+2 sets arc := 1, and v is terminated: (I3) holds. An extra at a neighbour u of v will read
U's updated flag at round 3j+3 before moving. (I1): V terminates at its own home and stays there;
no node gains a second owner.

So (I1)–(I4) hold forever. (I1) and (I5) give (a): two agents never terminate on the same node,
because an agent terminates only at its home, and homes are distinct by (I1).

*(b), settling.* Let a be an extra that has not settled by the end of phase k−1. It moves one
step in every round 3j and always leaves by the port it did not enter, so on a ring it keeps one
direction: let v_j be its node at round 3j; v_0, …, v_{k−1} are distinct (k ≤ n). At round 3j,
either v_j is owned or terminated, or it is a hole; in the latter case a has arc = 0 (I3), so
it takes part in the LLE at v_j, and since it is not elected another agent settles there. By (I5)
each v_j, j ≤ k−1, then permanently holds a settled or terminated agent other than a. That is
k + 1 agents, a contradiction.

*(c), termination.* By (b), from round 3(k−1) on there are no extras; with k = n and (I1), every
node is owned or terminated, so no hole is ever present again. Consider an active owner V at v in
a later phase, with neighbours U, W. If V's flag for the side of U is 0, U is an active owner;
U is a helper with probability 1/2, and then picks the port towards v with probability ≥ 1/2. So
V commits in the phase with probability ≥ (1/2)(1/4)(1/4) = 1/32, using fresh coins of V, U,
W, whatever happened before. Hence P(V still active after m further phases) ≤ (31/32)^m, and by a
union bound over the n agents, all have terminated within m = 32(c+1) ln n phases after round
3(n−1) with probability ≥ 1 − n^{−c}; and with probability 1 eventually. Total: at most
3(n−1) + 3 + 96(c+1) ln n rounds w.h.p. Once all agents are terminated the configuration is
dispersed by (a), and with k = n every node holds exactly one agent.

*Memory and communication.* status 2 bits, entry 2, arc 1, flags 2, role and tp 2, commit 1,
round mod 3 2 bits, plus O(1) bits for LLE. All messages are O(1) bits; broadcasts are
scheduled in fixed sub-rounds (owner's flags; helpers by entry port; "commit"), so 0/1/many
collision detection as in Das–Bose–Sau suffices. ∎

**Remarks.**
1. *Where k = n is used.* Only in (c): with k < n there is a hole at every time, and the owner next
   to a hole never gets a helper from that side (and its flag towards the hole stays 0), so it
   never commits. This is unavoidable in general: Theorem 1 of `dispersion-ring.md` and Theorem B
   below show that no uniform algorithm can terminate reliably when k < n is allowed.
2. *The points listed in agents.md.* Co-located agents in the same state: LLE. Agents arriving at
   the same node in the same round: they take part in the same LLE or read the same flags. Telling
   terminated agents from active ones: not possible in M_inv; the arc bit carried by extras, set by
   fences, replaces it. Agents that start alone: they settle at round 0 and do not terminate until
   each neighbour has either visited them as a helper or terminated; in particular a lone agent
   never terminates. k = n vs k < n: Remark 1.
3. *Time.* Ω(n) rounds are necessary already for rooted configurations (the farthest agent must
   travel ⌈(n−1)/2⌉ hops), so the time is optimal up to a constant factor.
4. *Molla–Moses's claim that settled robots "need to stay active for an indefinite number of
   rounds"* (proof of their Thm 6) is about their random-walk algorithm and their counter
   argument; Theorem A shows that on rings with k = n settled agents need not stay active forever.
5. *Global start.* The phase structure uses the round number mod 3, i.e. that all agents start in
   the same round (standard in these papers; with a rooted start it is automatic).

### 4.3 Theorem B (no promise): success probability tends to 0

Model M_inv, no promise (1 ≤ k ≤ n arbitrary), any uniform algorithm A (any memory size not
depending on n; randomness arbitrary). Agents are anonymous; for identifiers see Remark 5.

**Theorem B.** For every uniform algorithm A,
  lim_{n→∞} min { P(A succeeds on I) : I an instance on C_n } = 0.
In particular no uniform algorithm achieves any constant success probability (e.g. 1/2), let
alone probability 1 or w.h.p. The bad instances have k = 1 or k = n.

**Proof.** Use the oriented labelling (port 0 clockwise at every node) and identify C_n with
Z_n. As in Step 1 of Theorem 1, the run of an agent that never meets anyone depends only on its
coins (A is uniform, every node looks the same, its entry port is determined by its own moves,
it gets no messages), so the joint law of its termination round T and its displacement D_T is the
same for all n. Let τ := P(T < ∞) and τ_t := P(T ≤ t).

If τ = 0, the k = 1 instance fails with probability 1 on every ring, and we are done. Assume
τ > 0. Fix t ≥ 0 and L ≥ 1, let s = 2t + 1, b = ⌊(n − (L+1)s)/L⌋ (n large, so b ≥ 1), and
blocks U_i = {s + (i−1)(b+s), …, s + (i−1)(b+s) + b − 1}, i = 1, …, L. Any two points of
different blocks are at ring distance ≥ s + 1, and every block point is at distance ≥ s from 0.

*Instance I(u)* for u = (u_1, …, u_L) with u_i ∈ U_i: a group G of n − L agents at node 0, and
lone agents c_1, …, c_L at u_1, …, u_L. So k = n. Let E_i be the event that c_i, in its
isolated run, terminates by round t (it depends only on c_i's coins; P(E_i) = τ_t), and let
z_i = u_i + D^{(i)}_{T_i} be its final node. Let R_i be the instance I(u) without c_i: n − 1
agents, whose configuration does not depend on u_i.

*Coupling.* On E_i, in I(u), up to round T_i ≤ t agent c_i stays in the ball B(u_i, t) and every
other agent stays within distance t of its start (agents move one edge per round); these balls are
disjoint, so c_i meets nobody and runs as in isolation; after T_i it is invisible. Hence, by
induction on rounds with the same coins, every agent of R_i behaves in I(u) exactly as in the
isolated instance R_i. So on E_i the final configuration of I(u) is that of R_i plus c_i at z_i.
If I(u) succeeds, R_i terminates dispersed (occupying n − 1 nodes) and its unique hole h(R_i)
equals z_i. Since c_i's coins and R_i's coins are independent,

  P(E_i ∧ I(u) succeeds) ≤ Σ_x P(E_i, D^{(i)} = x) · P(h(R_i) = u_i + x).

For fixed u_{−i}, the events {h(R_i) = u_i + x}, u_i ∈ U_i, are disjoint, so the average over
u_i ∈ U_i of the right-hand side is ≤ τ_t / b.

*Bound.* If no E_i occurs we bound success by 1; the E_i are independent, so

  P(I(u) succeeds) ≤ (1 − τ_t)^L + Σ_i P(E_i ∧ I(u) succeeds).

Averaging over u uniform on U_1 × … × U_L, there is a choice of u with

  P(I(u) succeeds) ≤ (1 − τ_t)^L + L τ_t / b ≤ (1 − τ_t)^L + L² / (n − (L+1)(2t+1) − L).

Given ε > 0, choose t with τ_t ≥ τ/2, then L with (1 − τ/2)^L ≤ ε/2, then n_0 such that the last
term is ≤ ε/2 for n ≥ n_0. Every n ≥ n_0 has an instance (with k = n) of success probability ≤ ε.
∎

**Remarks.**
1. This supersedes the quantitative part of Theorem 1 (σ ≤ 1/(1+p_A)). Already L = 1 with the
   averaging gives σ ≤ 1 − τ + o(1) ≤ 1 − σ, i.e. σ ≤ 1/2; L → ∞ gives σ = 0.
2. The proof uses the k = 1 instance only to get τ ≥ σ > 0. What it really shows is a dichotomy
   for any uniform algorithm: either a lone agent never terminates before meeting someone
   (τ = 0) — then the k = 1 instance fails — or the algorithm fails with probability → 1 on k = n
   instances with one hole. Under the promise k = n the first branch is allowed, and Fenced-Settle
   takes it.
3. Uniformity is needed: with a known bound N ≥ n (or ⌈log N⌉ bits whose overflow is visible),
   Counter-Settle succeeds with probability 1 (`dispersion-ring.md`, Remark 6).
4. The same proof works on long paths and hence on every graph class containing arbitrarily long
   rings or paths (keep the blocks away from the ends).
5. *Identifiers.* O(1)-bit agents cannot carry unbounded identifiers, so in the model of this
   report the agents are anonymous. If agents do carry identifiers (with memory large enough to
   store them), the lone agent's law depends on its identifier x, so τ becomes τ(x), and the proof
   needs a case split. If some admissible x has τ(x) = 0, the k = 1 instance with identifier x
   fails. If inf_x τ(x) = 0, the k = 1 instances with identifier x have success ≤ τ(x), which is
   arbitrarily small; this needs the identifier range to grow with n. Otherwise τ(x) ≥ τ_0 > 0 for
   all x; give the lone agents L fixed identifiers x_1, …, x_L (the group gets the others), choose
   t as the maximum of the t's for which τ_t(x_i) ≥ τ_0/2, and the same bound holds.

### 4.4 Theorem C (promise k ≤ f(n))

**Theorem C.** Let f : N → N with f(n) ≥ 1, and consider instances with k ≤ min(f(n), n).
(i) If f(n) ≤ K for all n, a known constant, then Counter-Settle with N = K (explorers walk
    straight, settle at nodes without an active settled agent via LLE, settled agents stay active,
    everybody terminates at round K) uses O(log K) = O(1) bits and succeeds with probability 1.
(ii) For every uniform algorithm A and every σ > 0 there are constants c_A > 0, K_A (depending
    on A and σ) such that: if A succeeds with probability ≥ σ on every legal instance on rings
    with at least n_0 nodes (for some n_0), then for every n ≥ n_0 large enough with
    f(n) ≥ K_A some instance on C_n with k ≤ f(n) fails with probability ≥ c_A · min(1, f(n)²/n).
Consequently, for unbounded f no uniform algorithm succeeds with probability 1, and none succeeds
with probability ≥ 1 − 1/n for all n (the failure is ≥ c_A f(n)²/n > 1/n once f(n) is large);
if f(n) ≥ C√n for infinitely many n, the failure probability is bounded below by a constant on
those n, so not even 1 − o(1) is possible. In particular k ≤ αn (α < 1 constant) and
k = Θ(n^{1/2+δ}) both give constant failure.

**Proof of (i).** Straight walking with active settled agents: by the counting argument of
Theorem 2 of `dispersion-ring.md` (with "active settled" in place of "terminated"), every agent
has settled by round k − 1 ≤ K − 1; at round K the configuration is dispersed and everybody
terminates. A counter up to K is O(1) bits for constant K.

**Proof of (ii).** Let σ > 0 be as in the statement. The k = 1 instance on any C_n, n ≥ n_0, is legal,
so the lone agent's (n-independent) law has P(T < ∞) ≥ σ. All instances below live on one large
C_n. Fix t with P(T ≤ t) ≥ σ/2 and x with
p := P(T ≤ t, D_T = x) ≥ σ/(2(2t+1)); let s = 2t + 1.

*Instance I(u):* a group G of m agents at node 0 and lone agents c_1, …, c_L at u_1, …, u_L,
with m + L ≤ min(f(n), n). Let W be the set of nodes at distance ≥ s from 0, |W| = n − 2s + 1.
Say u is *separated* if all pairwise distances among the u_i are ≥ s. Let E_i = {c_i terminates
by round t with displacement x} (probability p, depends only on c_i's coins), z_i = u_i + x,
R_i = I(u) minus c_i, R_ij = I(u) minus c_i, c_j (legal instances, with fewer agents).

As in Theorem B, if u is separated and E_i holds, then R_i runs in I(u) exactly as in isolation
and c_i ends terminated on z_i; if moreover the isolated run of R_i terminates with an agent on
z_i, then I(u) fails. Call this event D_i. So, for separated u, by Bonferroni,

  P(I(u) fails) ≥ Σ_i P(D_i) − Σ_{i<j} P(D_i ∧ D_j).

With S(R) the final occupied set of an isolated run of R (empty if R does not terminate), and
using the independence of the coins of c_i, c_j and of R_i, R_ij:
* P(D_i) = Q_i(u) := p · P(u_i + x ∈ S(R_i)).
* On E_i ∧ E_j (u separated), c_j also terminates on z_j ≠ z_i in the isolated run of R_i, so
  S(R_i) = S(R_ij) ∪ {z_j}; hence P(D_i ∧ D_j) ≤ Q_ij(u) := p² · P(z_i, z_j ∈ S(R_ij)).
So for every u (for non-separated u the right-hand side below is ≤ 0, so it holds trivially):

  P(I(u) fails) ≥ 1[u separated] · Σ_i Q_i(u) − Σ_{i<j} Q_ij(u).

Now take u_1, …, u_L i.i.d. uniform on W and average.
* R_ij does not depend on u_i, u_j and |S(R_ij)| ≤ m + L, so
  E[Q_ij] ≤ p² E|S(R_ij)|² / |W|² ≤ p² (m+L)² / |W|².
* For fixed u_{−i}: E_{u_i}[Q_i] = p · E|S(R_i) ∩ (W + x)| / |W| ≥ p σ (m + L − 2s)/|W|, because
  R_i is legal and succeeds with probability ≥ σ, then |S(R_i)| = m + L − 1, and W + x misses
  only 2s − 1 nodes. The probability that u_i is within distance s − 1 of some other u_j is
  ≤ (L−1)(2s−1)/|W|, and the probability that u_{−i} is not separated is ≤ L² s/|W|. Hence
  E[1[sep] Q_i] ≥ (1 − L² s/|W|) · p [σ(m + L − 2s) − (L−1)(2s−1)] / |W|.
Let λ := σ/(4s) (≤ 1/4) and m₀ := ⌊min(f(n), n)/2⌋. Take
  m := min(m₀, ⌊√(|W|/(2s))/λ⌋, ⌊√(σ|W|/(32pλ))⌋),  L := ⌊λm⌋.
For f(n) ≥ K_A := 2·max(8s, ⌈2/λ⌉) + 2 and n large, m ≥ 8s and L ≥ 1; also L ≤ λm ≤ σm/(4s),
L ≤ √(|W|/(2s)), L ≤ m, and y := Lm/|W| ≤ λm²/|W| ≤ σ/(32p). With these choices the bracket
above is ≥ σ(m − 2s) − 2sL ≥ σm − σm/4 − σm/2 = σm/4, and the factor (1 − L²s/|W|) is ≥ 1/2. Using
(m + L)² ≤ 4m² in the pair term,

  E_u[P(I(u) fails)] ≥ L · (1/2) · pσm/(4|W|) − (L²/2) · 4p²m²/|W|² = (pσ/8) y − 2p² y² ≥ (pσ/16) y,

the last step because y ≤ σ/(32p). Finally y ≥ λm²/(2|W|) ≥ c·min(m₀², |W|) / n for a constant
c > 0 depending on A (σ, s, p), i.e. y ≥ c'·min(f(n)²/n, 1). Some u achieves at least the
average. ∎

**Remarks.**
1. For f(n) = Θ(n) the single-lone-agent argument (Theorem 1, Remark 4) already gives constant
   failure; the point of (ii) is that constant failure persists down to f(n) ≈ √n, and that for
   every unbounded f probability 1 and w.h.p. (1 − 1/n) are impossible.
2. The proof of (ii) for a single n only needs f(n) ≥ K_A. So Theorem 1's phenomenon does not
   need k ≈ n: for every uniform A and every σ > 0, either A's minimum success probability over
   the instances with k ≤ K_A(σ) on rings with at least n_0 nodes is below σ, or there are
   instances with k ≤ K_A(σ) agents (a constant depending on A and σ) on which A fails with
   probability Ω(1/n). (K_A depends on σ, so this is a dichotomy for each fixed σ; σ refers to
   these small instances only.) This does not contradict (i):
   Counter-Settle for the promise k ≤ K lets a lone agent terminate only at round K, so its own
   constant K_A = Θ(t) = Θ(K) is larger than K, and its bad instances are not legal for it.

## 5. Computer checks

`search/dispersion2/fence_sim.py` (pure Python, one core, about
11 s CPU for the default run `python fence_sim.py 3000 2`). The simulator lets agents act only on
the active agents at their own node (terminated agents are invisible); global bookkeeping of
terminated agents is used only in assertions, which check (I1)–(I4) at every phase start, that no
second agent ever terminates on a node, and that the final configuration is dispersed. Port
labels are random per node; LLE is abstracted as a uniform random choice of leader.

* k = n: 3,000 instances, n ∈ {3,…,39, 64, 100, 200}, six configuration types (random; rooted;
  lone + group of n−1; dispersed; dispersed with one double node and one hole; 1–4 clusters).
  All terminated dispersed; every invariant held; the last extra settled by phase n − 1 (bound
  attained); total time ≤ 63n for tiny n (the O(log n) termination phases dominate) and about
  3n for large n: n = 100: ≤ 3.69n rounds; n = 400: ≤ 3.17n; n = 1600: ≤ 3.03n (random and
  rooted starts).
* k < n: 1,500 instances (random k): safety held, all extras settled by phase k − 1, and no
  instance terminated, as predicted by Remark 1.

*Independent checks by the referee* (`dispersion-promise-review.md` §1.5; code in
`search/dispersion2/review/`, written from this report's text, not
from `fence_sim.py`):
* `modelcheck.py`, `mc7.py`: exhaustive model checking of Fenced-Settle, deciding only from the
  active co-located agents and branching on every leader choice and every role choice. It checks
  (I1)–(I4) at every phase start, no second termination on a node, settling by phase k − 1, a
  dispersed final state, and that the all-terminated state is reachable from every reachable state
  (termination with probability 1). For k = n: all reachable states from all initial
  configurations, for every port labelling of n = 3, …, 6 (126,472 states for n = 6) and for 8
  labellings of n = 7; all passed. For k = n − 1, n − 2 (n ≤ 6): safety held and nothing
  terminated. Mutation tests (extras with arc = 1 joining LLE; a commit needing only one side
  covered; extras keeping their arc bit on a commit) are each caught at once.
* `randsim.py`: adversarial randomized runs up to n = 256 (oriented, alternating, split and random
  labellings; rooted, group-behind-long-terminated-arc, double-node-before-hole, Theorem-B-like,
  antipodal-groups and random starts). All terminated dispersed with the invariants intact, the
  settling bound n − 1 was attained, and the total time stayed within 3(n − 1) + 3 + 192 ln n
  for n ≥ 8.

Theorems B and C are proved, not simulated.

## 6. Caveats

* *Model points used by Theorem A:* simultaneous start (round number mod 3), free local
  communication within a round (finitely many sub-rounds, bounded w.h.p. for LLE) with 0/1/many
  collision detection (LLE), knowledge of the entry
  port, and that terminated agents do not block movement. These are the assumptions of
  Molla–Moses and Das–Bose–Sau. If agents may start at different rounds, the phase alignment needs
  another argument (not attempted).
* *Ring-specific.* Fenced-Settle uses degree 2 (straight walks and two-sided fences). Whether the
  promise k = n makes terminating O(log Δ)-bit dispersion possible on general graphs is not
  addressed (fences would have to guard every port of a terminated region).
* *Success notion.* Theorem A gives probability-1 correctness and w.h.p. time. Theorems B and C are
  about the infimum of the success probability over instances, for uniform algorithms only; with
  memory that grows with n (a counter whose overflow encodes a bound on n) all three impossibility
  statements disappear (Counter-Settle).
* *Literature.* See §2 for what could not be accessed.
* Not formalised in Lean.

## 7. What remains open

* **Promise k ≤ f(n), f unbounded, constant success.** For f(n) = o(√n), Theorem C allows success
  1 − O(f(n)²/n); is there an O(1)-bit algorithm achieving success 1 − o(1)? For √n ≲ f(n) ≤ αn,
  Theorem C gives constant failure; can some algorithm succeed with a constant probability (say
  1/2), or does the success probability tend to 0 as in Theorem B? Theorem B's proof needs
  instances with a single hole, which the promise excludes.
  - **Progress** (`proof/dispersion-promise-mid.md`): the obstruction is sharpened and the obvious
    constructions are killed, but D1 and D2 stay open. The constant in `c_A = Θ(σ²p/s)` is read
    off explicitly, and the two natural "promise" refinements are settled *negatively*: the
    promise `k ≥ 2` does **not** help (the bad instances already have `k ≥ 3`), and the promise
    `n − k ≤ h` is no better than no promise at all, because the instances of Theorem B have
    `k = n` and are therefore legal under it. The only escape from the obstruction is an
    algorithm whose lone agent never terminates, that is, one that relies on rendezvous. The
    adversary can *target* "walk around and stop together": with a common deadline `T` the
    failure probability is at least `1 − (3/4)^{k/2}`, and with independent deadlines in
    `[1, M]` it is at least `1 − (1 − 1/(4M))^{k/2}`; so with `O(1)` bits and unbounded `f(n)`
    the worst-case success tends to 0. The random-walk variant needs `T = Ω(k⁴)` rounds, hence
    `Ω(log k)` bits, so it does not settle the `O(1)`-bit question either.
* **Other promises.** E.g. k ≥ 2 (excluding only the lone instance), or n − k ≤ h for a known
  constant h. Theorem B's dichotomy (Remark 2) shows that any algorithm must keep lone agents from
  terminating before they meet someone; whether that is compatible with k < n instances that
  contain lone agents far apart is open.
* **General graphs under the promise k = n** (see Caveats).
* **Asynchronous start / ASYNC.**
