# Dispersion on rings under a promise on the number of agents: the lone-agent obstruction, two extra promises, and why the obvious constructions fail

Follow-up to `proof/dispersion-ring.md` (and its review) and to `proof/dispersion-promise.md` (and its
review). Those two reports settle the ring question in the model M_inv (terminated agents are invisible
and silent): no uniform algorithm terminates with probability 1 without a promise (Theorem B there);
under the promise k = n it is possible (Theorem A there, "Fenced-Settle"); and under the promise
k ≤ f(n) every uniform algorithm fails with probability ≥ c_A·min(1, f(n)²/n) on some legal instance
(Theorem C there). This report

* re-derives the obstruction in a self-contained way and gives its **sharp form** (which instance
  families force failure, and how the constant depends on the algorithm);
* settles **two of the promises listed as open** in `dispersion-promise.md` §7 — the promise
  "k ≥ 2 (exclude only the lone instance)" and the promise "n − k ≤ h for a known constant h";
* gives a **dichotomy for two-sided promises** (e.g. √n ≤ k ≤ αn): the only escape route from the
  obstruction is an algorithm whose *solo* agent never terminates;
* and shows, with a theorem, that the **two obvious constructions** ("walk around and everybody stops
  at a common deadline"; "walk around and everybody stops at a random deadline") **fail**: the
  adversary can *target* them, and with O(1) bits their worst-case success probability tends to 0 as
  soon as f(n) is unbounded. A bit-cost calculation shows that the random-walk variant needs
  Ω(log k) bits, so the O(1)-bit question is not settled by these designs either.

Agents = robots of the survey; "uniform" = the transition rule (and the memory size) does not depend
on n or k.

## 0. Verdict (short)

| Question | Answer | Confidence |
|---|---|---|
| (D1) Promise √n ≲ f(n) ≤ αn: is there an O(1)-bit algorithm with success probability ≥ a constant (say 1/2)? | **Open.** The obstruction gives success ≤ 1 − c_A (a constant, since min(1, f²/n) = Θ(1)); the two obvious constructions have worst-case success → 0 as soon as f(n) is unbounded (Theorem 5), so they do not answer it. What is missing is a construction whose failure is O(1) in that range. | High for the negative statements; the positive statement is genuinely open |
| (D2) Promise f(n) = o(√n): is success 1 − o(1) achievable? | **Open, but the obstruction is vacuous in this regime:** the failure bound is c_A·f(n)²/n → 0, and the *constant* c_A is dominated by the solo agent's "point mass" p (the probability that a lone agent terminates with one particular displacement) and by the separation radius s = 2t+1. A candidate construction can therefore weaken the obstruction only by spreading the solo displacement over many values (p small) or by making the solo agent terminate late (t large) — and the latter has its own price (Example 7). | Medium-high |
| (D3) A sharper bound than c_A·min(1, f²/n)? | **Partly.** The Bonferroni balance inside the proof of Theorem 1 shows that the "group + probes" family cannot do better than the f²/n order, and Proposition 2 gives the exact one-probe form. But the constant c_A hides a real dependence: c_A = Θ(σ²p/s), where p = P(solo agent terminates by round t with one fixed displacement) and s = 2t+1. So an algorithm can lower the obstruction only by making the solo displacement law diffuse (or by delaying the solo termination, which has its own price — Example 7). | High |
| (D4) A clean statement of the obstruction | **Yes.** Proposition 2 gives the exact one-probe form: the failure probability of "a group of m agents + one lone agent at u" is ≥ p·P(u + d ∈ S(G)), where S(G) is the group's final occupied set. Averaging over u gives the m/n factor; but for an algorithm whose group clusters, the factor is 1. | High |
| Promise "k ≥ 2" (exclude only the lone instance) | **Does not help** (Theorem 3(a)): the obstruction instances have k ≥ 3. | High |
| Promise "n − k ≤ h" (h a known constant) | **No better than no promise**, for every algorithm whose solo agent terminates with positive probability (Theorem 3(b)): the success probability still tends to 0. For h = 0 the promise is k = n, which is answered positively by Fenced-Settle. | High |
| Two-sided promise (e.g. √n ≤ k ≤ αn) | **Dichotomy** (Proposition 4): either the solo agent terminates with positive probability, and then the obstruction applies verbatim; or it never terminates, and then the only legal instances on which the algorithm can hope to succeed are those in which agents meet each other. | Medium-high |

## 1. Model

As in `dispersion-ring.md` §1 and `dispersion-promise.md` §1 (checked against the local PDFs of
Molla–Moses and Das–Bose–Sau, see §2):

* **Graph.** An anonymous ring C_n, n ≥ 3. Each node v has ports 0 and 1 leading to its two
  neighbours; the port labels are chosen by the adversary and there is **no relation between the two
  ends of an edge** (no orientation, no chirality). An agent knows the port through which it entered a
  node. A *port-labelled* ring is fixed for the whole run.
* **Agents.** k ≤ n anonymous agents with identical programs, private fair coins, O(1) bits of memory.
  They know neither n nor k. (A *promise* is a restriction on the legal instances; the algorithm may be
  designed for the promise but its rule may not depend on n.)
* **Rounds.** Synchronous; all agents start in round 0. Each round: (i) a finite (random) number of
  sub-rounds of free local communication among co-located agents, with 0/1/many collision detection on
  broadcasts; (ii) each agent moves through a port or stays. Agents do not see each other; they only
  receive broadcasts. The "Local Leader Election" (LLE) subroutine of Molla–Moses, used throughout,
  elects exactly one leader among the co-located agents, in O(log k) sub-rounds w.h.p., with O(1) bits.
* **M_inv.** A terminated agent stays on its node forever, never moves, never communicates, and
  **cannot be distinguished from an empty node**. It still counts in the final configuration.
* **Success.** All agents terminate within finitely many rounds **and** the final configuration has at
  most one agent per node. (Note: only the *final* configuration matters; mid-run co-location is
  harmless.)
* **Uniformity.** One transition rule (and one memory size) for all n and k.
* **Promises.** An *instance* is a triple (n, port labelling, initial configuration of k agents). Under
  the promise *k ≤ f(n)* only instances with 1 ≤ k ≤ f(n) are legal. Under the promise *n − k ≤ h* only
  instances with n − h ≤ k ≤ n are legal. Under a *two-sided* promise (e.g. √n ≤ k ≤ αn) only instances
  with k in that range are legal.

Two elementary facts about ports on a ring, used repeatedly below.

* **(P1)** If an agent always leaves a node through the port it did **not** enter, then it never
  backtracks. On a cycle, a non-backtracking walk is monotone: after the first move the agent traverses
  the whole ring in one rotational direction, forever. (Proof: at v entered through port q it leaves
  through 1 − q, i.e. it goes to the neighbour it did not come from; on a cycle this forces the same
  rotational direction at every step.) This is the traversal used by Molla–Moses's Rooted-Ring.
* **(P2)** Consequently two agents that move monotonically in the *same* direction never meet, while
  two that move in opposite directions meet periodically (roughly every n/2 rounds).

## 2. Literature

Method: I read the model passages of the two posing papers and of Sudo et al. in the local PDFs, and
re-ran targeted searches (arXiv API, three query families; the Semantic Scholar API was rate-limited
from this host and returned HTTP 429 on every attempt, so forward-citation counts could not be
refreshed; DBLP was not used). The forward-citation search of `dispersion-ring.md` §2 (35 records for
Molla–Moses, 21 for Das–Bose–Sau, gathered via the Semantic Scholar API in the earlier round) was not
repeated.

| Paper | Model | Result | Answers / implies our questions? |
|---|---|---|---|
| Molla & Moses, *Dispersion of mobile robots: the power of randomness*, TAMC 2019, arXiv 1902.10489 | anonymous, randomized, synchronous; no knowledge of n, k, Δ, D; settled robots "stay active indefinitely" because they must tell later robots that a node is occupied (§7, proof of Thm 6) | Rooted-Ring: n robots, O(1) bits, O(n) rounds on a rooted ring; Rooted-Tree/Graph; Arbitrary-Graph (random walks) disperses in the cover time but the robots "stay active for an indefinite number of rounds"; Open Problem 1 | Poses the question. Its informal claim (settled robots must stay active forever) is exactly what the promise k = n overturns (`dispersion-promise.md`, Thm A). Its Rooted-Ring traversal is the monotone walk of (P1) |
| Das, Bose & Sau, *Memory optimal dispersion by anonymous mobile robots*, arXiv 2008.00701 (CALDAM 2021; DAM 2023) | anonymous, randomized, rooted; "a robot cannot distinguish between an empty node and a node with a terminated robot"; 0/1/many collision detection; LLE | Terminating rooted dispersion with O(log Δ) bits | No: rooted only. It states the model (M_inv) we use and asks the non-rooted terminating question |
| Das, Sharma & Sau, arXiv 2104.12202 (the "FiniteMemory" PDF in the local library) | luminous robots (FSTA/FCOM/OBLOT) under the asynchronous scheduler | Power of finite memory and finite communication | **Unrelated to dispersion** (confirmed by reading the abstract); it is cited in `dispersion-ring.md` §1 only to note that it is not about dispersion |
| Sudo, Shibata, Nakamura, Kim, Masuzawa, arXiv 2310.04376 (DISC 2024; Distrib. Comput. 2025) | identifiers; deterministic | Near-linear dispersion; a "Note (Termination)": in the general setting the listed algorithms "require both a synchronous setting and global knowledge such as (asymptotically tight upper bounds on) m_k and k", except one algorithm that requires "the ability to detect whether or not there is a terminated agent at the current location" | No. It is a *description of existing algorithms*, not a necessity claim (the referee of `dispersion-ring.md` corrected this wording once already). It does confirm that "detecting a terminated agent" is treated as an extra ability |
| Molla, Mondal & Moses, arXiv 2004.11439 (ALGOSENSORS 2020; TCS 2021) | identifiers, deterministic, **k = n**, n known, Byzantine | Terminating Byzantine dispersion on a ring | No (IDs, known n). It shows that "k = n + invisible terminated robots" is an accepted setting |
| Kaur, Gorain & Mondal, arXiv 2410.19468 (and the 2025 journal version) | identifiers; **exactly n agents**; arbitrary start; no global knowledge | Terminating Distance-2-Dispersion / MIS | No (different task, IDs). Closest constructive analogue of exploiting "k = n": an agent that sees an unsettled neighbouring node knows the task is unfinished |
| Shibata, Mega, Ooshita, Kakugawa, Masuzawa, JPDC 119 (2018) | tokens, asynchronous rings, anonymous | Uniform deployment *with termination detection* is impossible when n and k are both unknown | Analogue only. The proof embeds a ring into a larger ring of lower density, which is the same technique as `dispersion-ring.md` Thm 1 |
| Itai & Rodeh, Inf. Comput. 88 (1990) §4.2; Angluin, STOC 1980 | anonymous rings of unknown size | No randomized leader election terminates with probability 1; the correct probability cannot be bounded away from 0 | **Technique** of `dispersion-ring.md` Thm 1 and of `dispersion-promise.md` Thm B ("a small instance's run embeds in a large one") |
| *Location-Aware Dispersion on Anonymous Graphs*, arXiv 2602.05948 (2026) | anonymous graph, colour-labelled nodes, colour-labelled robots | Deterministic algorithms for colour-aware dispersion; an impossibility and a lower bound for deterministic algorithms | No. Checked: different task (colours), and it does not treat termination of the invisible-terminated-agent model |

**Verdict.** I found **no paper** that treats terminating dispersion by anonymous agents under a
promise on the number of agents, and none that discusses the *success probability* of such an
algorithm. The obstruction of `dispersion-promise.md` Thm C (the f(n)²/n bound) and the question
"can one get a constant success probability?" appear to be new as written statements. Confidence:
moderate-high.

**Could not access:** the full texts of the DAM 2023 and several 2025/2026 journal versions (403
walls); the Semantic Scholar API from this host (HTTP 429, so no fresh forward-citation counts); DBLP
(bot wall); Google Scholar only indirectly (WebSearch was unavailable in this session, so I used the
arXiv API only). Theses were not searched.

## 3. Method

### 3.1 The solo law

Fix a uniform algorithm A. Use the *oriented* labelling (port 0 leads clockwise at every node) and
identify C_n with Z_n, clockwise = +1.

An agent that never meets anybody receives no message; every node looks the same; and A's rule does not
depend on n. Hence the trajectory of such an agent on the universal cover, and its termination round,
are functions of its own coins only, and their joint law is **the same for every n**. Write

* (T, D) ∈ (N ∪ {∞}) × Z for the termination round and the displacement at termination
  (D = X_T, the position on the universal cover when the agent terminates);
* τ := P(T < ∞) and τ_t := P(T ≤ t) for the *solo termination probability* by round t;
* p_d(t) := P(T ≤ t, D = d) for each d ∈ Z. Note |D| ≤ T, so p_d(t) = 0 for |d| > t, and
  Σ_d p_d(t) = τ_t.

The *solo law* (τ, (p_d)) is the only handle the adversary has on A's behaviour when it places a
single agent far away from everything else.

### 3.2 Coupling lemma (a "probe" far from a "group")

**Lemma 1 (coupling).** Let I be an instance on C_n (with n ≥ 4t+2, so that ring distances up to
2t+1 are meaningful) consisting of a set G of *group* agents placed on node 0 and a set
C = {c_1, …, c_L} of *probe* agents placed on nodes u_1, …, u_L, such that the u_i are pairwise at
ring distance ≥ s := 2t+1 and at distance ≥ s from 0. Then:

1. for every i, up to round t the probe c_i runs exactly its solo trajectory and meets nobody;
2. if c_i terminates by round t, then from that round on it is inert and invisible, and therefore the
   agents of I \ {c_i} evolve in I exactly as they do in the instance I \ {c_i} (for all rounds).

*Proof.* Induction on rounds. During rounds 0, …, t every agent of G stays within distance t of node 0
and every probe stays within distance t of its own start (an agent moves at most one edge per round);
the two families of balls are disjoint because the distances are ≥ 2t+1 > 2t (and n ≥ 4t+2, so ring
distance and universal-cover distance agree on these balls). So no probe ever meets any other agent
during the first t rounds, and each probe's view is exactly its solo view. After the termination round
of c_i, c_i neither moves nor broadcasts, and in M_inv it is indistinguishable from an empty node, so
the remaining agents cannot distinguish I from I \ {c_i}. ∎

The point of the separation is that it makes the probes' behaviour *independent of the group and of
each other*, which is what allows the adversary to add up many probes.

### 3.3 The reservation lemma

**Lemma 2 (reservation).** Suppose that in the final configuration of a run two agents occupy the same
node. Then the run failed. Consequently, if a probe c_i terminates at node z while some other agent
ends on z, the run fails. Since terminated agents are invisible, the probe "wastes" node z: any agent
that later settles on z creates a collision.

This is the entire mechanism of the obstruction: a lone agent that terminates early and invisibly
occupies a node that another agent may want.

### 3.4 The "sharp form" of one probe

Let G_m denote the instance with m agents on node 0 of C_n, and let S(G_m) be the set of nodes that
hold a terminated agent at the end of its run (S(G_m) = ∅ if the run does not end with all agents
terminated).

**Proposition 2 (one probe: the exact shape of the obstruction).** Fix t and d with
p := p_d(t) > 0 and put s := 2t+1. For every node u at ring distance ≥ s from 0, let I(u) be the
instance "the group G_m on node 0, plus one probe at u". Then

  P( I(u) fails )  ≥  p · P( u + d ∈ S(G_m) ),                                    (2.1)

where the probability on the right is over the coins of the group only. Consequently

  max_u P(I(u) fails)  ≥  p · max_u P(u + d ∈ S(G_m))  ≥  p · σ (m − 2s) / n,       (2.2)

where σ is a lower bound on the success probability of A on legal instances (the second inequality is
an average over u, see the proof below). The middle factor max_u P(u + d ∈ S(G_m)) is
algorithm-dependent: it is ≈ m/n for an algorithm that disperses its group uniformly over the ring,
and it is 1 for an algorithm that disperses its group inside a bounded neighbourhood of the start.

*Proof.* By Lemma 1 with L = 1, on the event E = {the probe terminates by round t with displacement d}
the run of I(u) is the run of G_m plus an inert, invisible probe at u + d. The final configuration is
therefore S(G_m) ∪ {u + d}, so the run fails if u + d ∈ S(G_m) (two agents on that node), and also if
G_m itself failed. Since E depends only on the probe's coins, which are independent of the group's,
P(fails) ≥ P(E)·P(u + d ∈ S(G_m)) = p·P(u + d ∈ S(G_m)). For (2.2): average over u in the set
W := {v : d_ring(v,0) ≥ s} of size |W| ≥ n − 2s. For each *fixed* outcome of the group, the fraction
of u ∈ W with u + d ∈ S(G_m) is |S(G_m) ∩ (W+d)|/|W| ≥ (|S(G_m)| − 2s)/|W|; on the event that G_m
succeeds, |S(G_m)| = m, and G_m is a legal instance, so P(G_m succeeds) ≥ σ. Hence
E_u P(u + d ∈ S(G_m)) ≥ σ(m − 2s)/|W|. ∎

**Reading of Proposition 2.** The obstruction is exactly this: *a probe that terminates early
invisibly wastes a node, and it wastes a node that the group wants with probability ≈ m/n.* The
adversary's leverage is (i) the probability p that the probe terminates early with the *predicted*
displacement, and (ii) the density of the group's occupied set. An algorithm that disperses its group
uniformly over the ring is exposed with probability ≈ m/n; an algorithm that disperses it *locally*
(say always within a bounded neighbourhood of the start) is exposed with probability ≈ 1, which is
much worse for it.

## 4. Results

### 4.1 The quantitative obstruction (self-contained)

**Theorem 1.** Let A be a uniform algorithm and let f : N → N with f(n) ≥ 1. Assume that for every
legal instance (k ≤ f(n)) on a ring with n ≥ n_0 nodes, A succeeds with probability ≥ σ > 0. Then
there is a constant c_A = c_A(A, σ) > 0 such that for every n ≥ n_0 large enough with f(n) ≥ K_A
(for a constant K_A = K_A(A, σ)) there is a legal instance on C_n on which the failure probability is
at least c_A · min(1, f(n)²/n).

The instances have a very explicit shape: **a group of m agents on one node, plus L probe agents on
pairwise well-separated nodes far from the group**, with m + L ≈ f(n)/2.

This is Theorem C of `dispersion-promise.md`, re-proved here so that this report is self-contained and
so that the constant can be read off explicitly (Remark 4.1.1). The proof also shows exactly which
step is delicate.

*Proof.* Write F := f(n) and assume F ≥ K_A.

**Step 0 (the solo law).** The instance with k = 1 is legal (F ≥ 1), and A must succeed on it with
probability ≥ σ. So τ ≥ σ. Choose t ≥ 0 with τ_t ≥ σ/2 and then d ∈ [−t, t] with

  p := p_d(t) ≥ σ / (2(2t+1)) = σ/(2s),   s := 2t+1.                                    (1)

**Step 1 (the group).** Let G_m be the instance with m agents on node 0; it is legal, so it succeeds
with probability ≥ σ and then occupies m distinct nodes.

**Step 2 (the probes).** From now on assume n ≥ 4t+2 (so that ring distances up to s are meaningful).
Let W := {v : d_ring(v,0) ≥ s}, |W| ≥ n − 2s, and let u_1, …, u_L be i.i.d. uniform on W. Say that u is
*separated* if the u_i are pairwise at distance ≥ s. On a separated u, Lemma 1 applies to every
probe.

Put z_i := u_i + d. For i < j let R_i := I(u) \ {c_i} and R_ij := I(u) \ {c_i, c_j}; these are legal
instances (m + L − 1 and m + L − 2 agents). Write S(R) for the final occupied set of R.

Define the events

  D_i := { c_i terminates by round t with displacement d **and** z_i ∈ S(R_i) },
  D_i ∧ D_j ⊆ { c_i and c_j both terminate by round t with displacement d
                 **and** z_i, z_j ∈ S(R_ij) }.                                 (2.3)

**Why (2.3).** On E_i ∧ E_j (u separated) Lemma 1 gives S(R_i) = S(R_ij) ∪ {z_j} and
S(R_j) = S(R_ij) ∪ {z_i}. Hence D_i (which asks z_i ∈ S(R_i) = S(R_ij) ∪ {z_j}) forces
z_i ∈ S(R_ij) (as z_i ≠ z_j, the separation giving |z_i − z_j| ≥ s > 0), and D_j forces
z_j ∈ S(R_ij). ∎

**Step 3 (the first moment).** D_i implies failure: on E_i the final configuration is
S(R_i) ∪ {z_i}, and z_i ∈ S(R_i) gives two agents on z_i. Since E_i depends only on c_i's coins,

  P(D_i) = p · P(z_i ∈ S(R_i)).                                                (2.4)

Averaging over u_i (which does not influence R_i) and using |S(R_i)| = m + L − 1 on the event that R_i
succeeds (probability ≥ σ), we get

  E_{u} P(z_i ∈ S(R_i))  =  E |S(R_i) ∩ (W+d)| / |W|  ≥  σ (m + L − 1 − 2s) / |W|.  (2.5)

**Step 4 (the pair term).** By (2.3) and the independence of the coins of c_i, c_j from those of R_ij,

  P(D_i ∧ D_j)  ≤  p² · P(z_i, z_j ∈ S(R_ij)),                                  (2.6)

and averaging over u_i, u_j (which do not influence R_ij) gives
E_u P(z_i, z_j ∈ S(R_ij)) ≤ |S(R_ij)|²/|W|² ≤ (m + L − 2)²/|W|².

**Step 5 (Bonferroni and the separation correction).** For separated u,
P(fails) ≥ Σ_i P(D_i) − Σ_{i<j} P(D_i ∧ D_j); for non-separated u the right-hand side is replaced by
0 (trivially true). To average, decompose 1[sep] = 1[sep(u_{−i})]·1[u_i far from the others]. For
fixed u_{−i}, the loss from the second factor is at most p·P(u_i not far) ≤ p(L−1)(2s−1)/|W| (because
Q_i ≤ p and u_i is uniform on W); and P(u_{−i} not separated) ≤ C(L−1,2)(2s−1)/|W| ≤ L²s/|W|. Hence

  E_u P(fails)  ≥  (1 − L²s/|W|) · L · p · [σ(m+L−1−2s) − (L−1)(2s−1)] / |W|
                    − C(L,2) p² (m+L−2)² / |W|² .                                 (2.7)

With the parameters of Step 6 we have L²s/|W| ≤ 1/2, the bracket is ≥ σm/4 (see below), and
C(L,2)(m+L−2)² ≤ 2L²m², so with y := Lm/|W|

  E_u P(fails)  ≥  (pσ/8)·y  −  2 p² y².                                          (2.8)

**Step 6 (parameters).** Put λ := σ/(4s) ≤ 1/4 and choose

  m := min( ⌊F/2⌋ ,  ⌊√(|W|/(2s))/λ⌋ ,  ⌊√(σ|W|/(32 p λ))⌋ ),      L := ⌊λ m⌋.

Then: L ≤ λm, so L ≤ m; L² ≤ |W|/(2s), so L²s/|W| ≤ 1/2; and y = Lm/|W| ≤ λm²/|W| ≤ σ/(32p).

We also need L ≥ 2 and the bracket of (2.7) to be ≥ σm/4. The latter holds as soon as m ≥ 8s:
indeed [σ(m+L−1−2s) − (L−1)(2s−1)] ≥ σ(m−2s) − 2sL ≥ 3σm/4 − σm/2 = σm/4, using
2σs ≤ σm/4 and 2sL ≤ 2sλm = σm/2. And L = ⌊λm⌋ ≥ 2 holds as soon as λm ≥ 3, i.e. m ≥ 12s/σ.
For n large enough the two capping terms in the definition of m (both of order √(ns)) exceed 8s, so
it suffices to take

  K_A := ⌈12s/σ⌉ + ⌈8s⌉ + 2,

so that m ≥ 8s and L ≥ 2. With these parameters (2.8) and y ≤ σ/(32p) give

  E_u P(fails)  ≥  (pσ/8)·y − (pσ/16)·y  =  (pσ/16)·y.                           (2.9)

**Step 7 (the size of y).** If m = ⌊F/2⌋ (the first term is the minimum) then y ≥ λm²/(2|W|) ≥
λF²/(8n) for F ≥ 4. If the minimum is attained by the second term, then λm² ≈ |W|/(2s), so
y ≈ 1/(2s), and the fact that this term is the minimum implies F²/n ≥ 32s/σ². If it is attained by
the third term, then λm² ≈ σ|W|/(32p), so y ≈ σ/(32p), and the minimality implies F²/n ≥ s/(2p).
In all three cases

  y  ≥  c · min(F²/n, 1)  for a constant c = c(A, σ) > 0.                        (2.10)

Combining (2.9) and (2.10): some u has P(fails) ≥ c_A·min(1, f(n)²/n), with
c_A = c(A,σ)·pσ/16. The instance has m + L ≤ F agents and is legal. ∎

**Remark 4.1.1 (where the constant comes from).** c_A = Θ(σ² p / s) up to the constants of (2.9) and
(2.10), with p = P(solo agent terminates by round t with one fixed displacement) and s = 2t+1 the
separation radius forced by t. Two consequences:

* An algorithm that wants to *lower* the obstruction must (i) make the solo displacement law diffuse,
  so that no single displacement has a large point mass — but the solo agent's displacement is bounded
  by its termination time, so this means terminating *late* with a spread-out law; or (ii) make the
  solo agent never terminate at all (τ = 0), which is impossible under the promise k ≤ f(n) with
  f(n) ≥ 1, because then the k = 1 instance fails with probability 1.
* Conversely, terminating the solo agent *late* is not free: the solo law is only useful to the
  adversary up to the round t at which the probe is still isolated from the group, and a late
  termination enlarges s = 2t+1 and hence lowers c_A like 1/t. There is a genuine trade-off here, and
  Example 7 shows that the other end of it (terminate the solo agent immediately) is fatal for
  entirely different reasons.

### 4.2 Two extra promises

**Theorem 3.** Let A be uniform and suppose that A succeeds with probability ≥ σ > 0 on every legal
instance of the promise in question (n ≥ n_0).

(a) **Promise "2 ≤ k ≤ f(n)" (excluding only the lone instance).** If the solo agent terminates with
positive probability, then for all large n there is an instance with **3 ≤ k ≤ f(n)** on which the
failure probability is ≥ c_A·min(1, f(n)²/n).

(b) **Promise "n − k ≤ h" for a known constant h ≥ 0.** If the solo agent terminates with positive
probability, then for every ε > 0 and all large n there is a legal instance on which the failure
probability is ≥ 1 − ε. In particular the worst-case success probability still tends to 0.

*Proof of (a).* The instances of Theorem 1 have m + L agents with m ≥ 1 and L ≥ 2, hence k ≥ 3; and
they satisfy k ≤ f(n). Nothing in the proof of Theorem 1 used the k = 1 instance except Step 0, which
only needs τ > 0 (which we now assume). ∎

*Proof of (b).* The instances of Theorem B of `dispersion-promise.md` are legal under this promise:
they consist of a group of n − L agents on node 0 and L lone probes, i.e. **k = n** agents, so
n − k = 0 ≤ h. Their proof only needs the solo law (T, D) and the fact that the solo agent
terminates with probability τ > 0; the k = 1 instance is used there only to deduce τ ≥ σ, which we
now assume. For completeness, the argument: fix t with τ_t ≥ τ/2, let s = 2t+1, and let U_1, …, U_L
be L blocks of b ≈ n/L nodes each, pairwise at distance ≥ s and at distance ≥ s from node 0; put
L = L(τ, ε) so that (1 − τ/2)^L ≤ ε/2 and then n so large that L²τ_t/(n − O(Lt)) ≤ ε/2. Averaging
the position of the probes over the blocks gives an instance whose success probability is at most
(1 − τ_t)^L + L²τ_t/(n − O(Lt)) ≤ ε. ∎

**Remark 4.2.1 (the case τ = 0).** If the solo agent never terminates, then (a) and (b) do not apply.
That case is not vacuous: Fenced-Settle (`dispersion-promise.md`, Thm A) has τ = 0 (a lone agent
never terminates) and succeeds with probability 1 under the promise k = n. For the promise n − k ≤ h
with h = 0 (i.e. k = n) the question is therefore settled positively; for h ≥ 1 it is open (see §7,
"What remains open", item 4).

**Remark 4.2.2 (what the promise k ≤ f(n) with f(n) ≥ 1 already forces).** Under the promise
k ≤ f(n) the instance with k = 1 is legal, so τ ≥ σ is *forced*, and the obstruction of Theorem 1
applies to every uniform algorithm. In particular, the suggestion that "with k ≥ 2 agents on the ring
the lone-agent obstruction disappears" is **not** correct for an upper-bound promise: the lone
instance is legal and is what forces the solo agent to terminate at all.

### 4.3 Two-sided promises: a dichotomy

**Proposition 4.** Let A be uniform, let √n ≤ k ≤ αn (0 < α < 1) be the promise, and assume A
succeeds with probability ≥ σ > 0 on every legal instance. Then exactly one of the following holds.

(i) The solo agent terminates with positive probability, τ > 0. Then for all large n there is a legal
instance (with √n ≤ k ≤ αn) on which the failure probability is ≥ c_A, where c_A > 0 is the
constant of Theorem 1 (with f(n) = αn). In particular the worst-case success probability is bounded
away from 1.

(ii) The solo agent never terminates, τ = 0. Then in any run in which no two agents ever meet, no
agent ever terminates, and the run fails with probability 1.

*Proof.* (i) is Theorem 1 with f(n) = αn. The construction of Theorem 1 has m + L agents, with
m := min(⌊αn/2⌋, ⌊√(|W|/(2s))/λ⌋, ⌊√(σ|W|/(32pλ))⌋) and L := ⌊λm⌋; for all large n the two
capping terms are ≫ √n (both are of order √(ns)/σ ≥ √n), so by taking the smaller of the two
capping values and, if necessary, enlarging the group until m + L ≥ √n, the instance can be made
legal, and the bound c_A·min(1, f²/n) = c_A applies.

(ii) If no two agents ever meet, each agent runs its solo trajectory forever; by τ = 0 none of them
terminates, so "all agents terminate" fails. ∎

**Remark 4.3.1.** So the only possible escape from the obstruction under a two-sided promise is an
algorithm whose solo agent never terminates. Such an algorithm must rely on agents *meeting* each
other before they can terminate — a rendezvous-based design. Whether such a design can then
disperse and terminate with a constant success probability under √n ≤ k ≤ αn is a genuinely open
question, and the natural route (rendezvous, then disperse, then stop together) runs straight into
the next theorem.

### 4.4 The obvious constructions fail: the "targeting" theorem

The most natural candidate for a positive answer is: *let everybody walk around the ring and let
everybody stop at the same time.* It is worth spelling out why this fails, because the failure is
not a matter of constants.

**Design MF-c (common deadline).** Each agent, in round 0, picks a uniformly random port and moves
through it; in every later round it moves through the port it did not enter (so it traverses the ring
monotonically, by (P1)). All agents terminate at a fixed round T (T is a constant of the algorithm;
an agent recognises it with O(1) bits by keeping the round number modulo a constant). The design has
no communication: agents never exchange messages and ignore each other even when co-located.

**Design MF-δ (independent deadlines).** As MF-c, but each agent draws its own deadline uniformly
from {1, …, M} (M = 2^b − 1 for b bits of memory) and terminates at that round.

**Theorem 5.** Fix b ≥ 1 and M := 2^b − 1.

(a) For every T ≥ 1 with 4T < n and every m ≥ 1 there is an instance with 2m agents on C_n on which
MF-c fails with probability ≥ 1 − (3/4)^m.

(b) For every M ≥ 2 with 2M < n and every m ≥ 1 there is an instance with 2m agents on C_n on which
MF-δ fails with probability ≥ 1 − (1 − 1/(4M))^m.

In both parts the instance is: m pairs of agents, the two members of a pair at distance s (s = 2T
resp. s = M+1), the pairs placed far apart from one another.

**Corollary 5.1.** The worst-case success probability of MF-c over legal instances with k ≤ f(n) is at
most (3/4)^{⌊f(n)/2⌋}, and the worst-case success probability of MF-δ is at most
(1 − 1/(4M))^{⌊f(n)/2⌋} ≤ exp(−f(n)/(8M)). **Hence with O(1) bits (M constant) and unbounded f(n),
both designs have worst-case success probability tending to 0**: the "walk around and stop together"
idea does not answer the survey's question.

*Proof of (a).* Put the pairs at (a_j, a_j + 2T), the a_j pairwise far apart (say distance ≥ 4T+4),
and n > 4T. Consider one pair (u at a, w at b = a + 2T). By (P1) an agent that leaves its start node
clockwise is at a + T at round T, and an agent that leaves counter-clockwise is at b − T = a + T.
Thus the pair collides at round T iff the agent at a moves clockwise and the agent at b moves
counter-clockwise. The direction of an agent is determined by the port it picks in round 0, and the
two ports of a node lead to its two neighbours, so the two directions are equally likely and
independent; the two events are independent, so P(this pair collides) = 1/4. The other three
combinations of directions do not collide: they would require 2T ≡ 0 or 4T ≡ 0 (mod n), impossible
since n > 4T. The m pairs use disjoint sets of coins, so P(at least one pair collides) =
1 − (3/4)^m, and a collision at round T means the final configuration is not dispersed. ∎

*Proof of (b).* Put the pairs at (a_j, a_j + M + 1). For one pair (u at a, w at b = a + M + 1) with
deadlines T_u, T_w ~ Unif{1,…,M}: the final positions are a ± T_u and b ± T_w. Since
2 ≤ T_u + T_w ≤ 2M < n, the only way they coincide is a + T_u = b − T_w, i.e. T_u + T_w = M + 1,
which has probability M/M² = 1/M, together with the (clockwise, counter-clockwise) choice of
directions, of probability 1/4. So P(this pair collides) = 1/(4M); the m pairs are independent, so
P(at least one pair collides) = 1 − (1 − 1/(4M))^m. ∎

**Remark 4.4.1 (the moral).** The adversary *targets* the algorithm: it chooses the separations so
that the agents meet exactly at the deadline. This is a much more efficient attack than the
"lone agent + group" obstruction of Theorem 1, because it uses **all** k(k−1)/2 pairs of agents rather
than O(k) probes, and because it does not need the algorithm to have a "solo termination
displacement". It applies to every port labelling, and it applies to any design in which an agent's
trajectory is determined by its starting point and its own coins.

The way out is to make the trajectories *random enough* that they cannot be targeted, e.g. by using
simple random walks. That is the subject of the next proposition.

### 4.5 The bit cost of the random-walk variant

**Design RW-c.** Each agent performs a simple random walk (in every round it moves through a uniformly
random port) and all agents terminate at a common round T. There is no communication.

**Proposition 6.** On every instance with k agents, RW-c fails with probability at least

  1 − ( 1 − q_T )^{k(k−1)/2},     q_T := P(two independent simple random walks on C_n coincide at
  round T),

and q_T = Θ(T^{−1/2}) for T ≪ n²; more precisely q_T ≥ (1/2)·(1/√(πT)) − o(1) as T → ∞ with
T = o(n²). Consequently, if the failure probability is to be at most ε, one needs
T ≥ k⁴/(4πε²) rounds. A *common* deadline of that length has to be recognised by every agent, and a
b-bit agent can only tell 2^b rounds apart (it keeps the round number modulo a constant), so this
design needs ⌈log₂ T⌉ = Ω(log k) bits; with b bits (T ≤ 2^b − 1) it handles only
k = O(2^{b/4}) agents. (An agent with a *randomised* stopping rule can have an unbounded deadline
distribution, but then the deadline is no longer a common, predictable event, and the analysis of
Theorem 5 does not apply to it either.)

*Proof.* The difference of two independent simple random walks is a lazy symmetric random walk with
steps in {0, +2, −2} (probability 1/2, 1/4, 1/4 each), i.e. a simple random walk with steps in
{0, +1, −1} rescaled by 2, whose variance per step is 1/2. The local central limit theorem gives
P(the difference is 0 at time T) = Θ((1/2·T)^{−1/2}) = Θ(T^{−1/2}); the pairs are independent, so
P(no pair coincides) = (1 − q_T)^{k(k−1)/2}. Finally, in this design every agent must recognise the
round T; it keeps the round number modulo 2^b, so it can do so only for T < 2^b. ∎

**Remark 4.5.1.** The three designs compared:

| design | trajectory | deadline | worst-case failure with k agents | bits needed |
|---|---|---|---|---|
| MF-c | monotone, random direction | common round T | ≥ 1 − (3/4)^{k/2} → 1 | O(1) |
| MF-δ | monotone, random direction | independent, uniform in [1, M] | ≈ k/(8M) | b = ⌈log₂ M⌉ |
| RW-c | simple random walk | common round T | ≈ k²/(2√(πT)) | b ≈ 2 log₂ k |

MF-δ is the best of the three, and it needs b = Ω(log k) bits to handle k agents; with O(1) bits it
handles only a bounded number of agents. This is a concrete reason why the survey's O(1)-bit question
is not settled by the obvious ideas, and it isolates a genuine open question: **is there a design
whose worst-case failure is O(1) for k = √n … αn using O(1) bits?**

### 4.6 Why "settle and die" fails: the chain

The obstruction of Theorem 1 is not the only way to fail; here is a second one, which is the reason
the *other* natural design ("disperse by settling, then die after a while") does not work either.

**Example 7.** Consider the design "an agent traverses the ring monotonically (first move through
port 0, later moves through the port it did not enter, as in Molla–Moses's Rooted-Ring); at every node
where there is no *active settled* agent, the agents present run LLE and one of them settles there and
stays; a settled agent stays active for D rounds and then terminates", with D a constant. On the ring
C_n (n large) with the oriented labelling (port 0 = clockwise everywhere), so that every agent walks
clockwise deterministically, consider the instance: node v_0 carries 2 agents, and the consecutive
nodes v_1, …, v_m (v_i = v_0 + i) carry one agent each. Then:

* in round 0 each agent at v_i (i ≥ 1) is alone, so it settles at v_i; the two agents at v_0 run one
  LLE, one settles at v_0 and the other becomes a walker;
* the walker from v_0 reaches v_j in round j (it skips every node that has an active settled agent and
  moves on), and the settled agent at v_j is still active iff j ≤ D;
* hence the walker settles at v_{D+1}, where the settled agent died at the end of round D. The final
  configuration has two agents on v_{D+1}: the instance fails, deterministically.

So any design in which a settled agent dies after a bounded number of rounds fails on a legal
instance with D + 2 agents. The failure mode is the "reservation" of Lemma 2: the node of a dead
agent is re-used by a later arrival, because the dead agent is invisible.

*Remark 4.6.1.* This is why `dispersion-promise.md`'s Fenced-Settle uses *fences* (a terminated node
is always adjacent to an active or terminated node that broadcasts), and why its liveness argument
needs the promise k = n: under k < n there is a permanent hole, the owner next to the hole can never
commit, and hence never terminates. Any terminating design for k < n must produce a **global
certificate** that no agent will come back — and no purely local, time-based rule can do that
(Example 7).

### 4.7 The positive results that are known (restated, for completeness)

* **Promise k ≤ K for a known constant K** (`dispersion-promise.md`, Thm C(i)): the "Counter-Settle"
  algorithm — explorers walk straight, at a node with no *active settled* agent they run LLE and the
  leader settles but stays active, everybody terminates at round K — succeeds with probability 1 using
  ⌈log₂(K+1)⌉ + O(1) bits.
* **Promise k = n** (`dispersion-promise.md`, Thm A): "Fenced-Settle" uses O(1) bits and succeeds with
  probability 1, in 3(n−1) + O(log n) rounds w.h.p.
* **Promise n − k ≤ h, h = 0** is the same as k = n.
* **Promise k ≥ 2** (no upper bound): by Theorem 3(a) the obstruction survives, so no uniform
  algorithm can be expected to do well; nothing positive is known.

## 5. Status of the survey's question

The survey entry (`data/problems/dispersion.json`, variants *ring* and *anonymous-randomized*) asks:
"Anonymous randomized agents disperse from a rooted ring configuration with O(1) bits in O(n) rounds
[Molla2019Randomness]. From an arbitrary configuration the known algorithm never terminates; is
O(1)-bit dispersion with termination possible on rings?" With the promise k ≤ f(n) added, the
situation is:

1. **f(n) bounded** (f(n) ≤ K, K known): **yes**, probability 1, O(1) bits (Counter-Settle).
2. **f(n) = n** (or n − k ≤ 0): **yes**, probability 1, O(1) bits (Fenced-Settle).
3. **f(n) unbounded, f(n) = o(√n)**: **open.** The obstruction is c_A f(n)²/n = o(1), so it does not
   rule out success 1 − o(1); but no construction is known. The two obvious constructions fail
   (Theorem 5, Corollary 5.1); the random-walk variant needs Ω(log k) bits (Proposition 6).
4. **√n ≲ f(n) ≤ αn**: **open.** The obstruction gives a constant failure (success ≤ 1 − c_A); the
   obvious constructions have success → 0. A positive answer (say success ≥ 1/2 for some algorithm)
   is not known, and the analysis above suggests what such an algorithm would have to look like: it
   must avoid *targetable* trajectories (Theorem 5) and it must produce a global "no one will come
   back" certificate rather than a time-based one (Example 7).
5. **f(n) = αn** (α < 1): covered by item 4. Note that the instances of Theorem B (which have k = n)
   are *not* legal here, so the stronger Theorem-B obstruction does not apply; only the instances of
   Theorem 1 do, giving a failure of at least c_A — i.e. the worst-case success probability is at most
   1 − c_A.

Nothing in this report changes the verdict of `dispersion-promise.md`; it sharpens the obstruction
(Proposition 2, Remark 4.1.1), settles two of the sub-promises listed as open in its §7 (Theorem 3),
gives a dichotomy for two-sided promises (Proposition 4), and rules out the two most obvious
constructions (Theorem 5, Proposition 6, Example 7).

## 6. Computer checks

Only tiny simulations were used, to validate three hand-derived estimates; no search was used as (or
as part of) any proof. Code was written **outside** the repository (in a temporary directory) and is
not part of the deliverable; the total CPU time was about 6 s on one core.

* **Theorem 5(a)** (MF-c, common deadline): for (n, T, m) = (101, 7, 4), (201, 5, 6), (401, 3, 10),
  (1009, 11, 8) the observed failure probabilities were 0.679, 0.816, 0.942, 0.898 against the
  predicted 1 − (3/4)^m = 0.684, 0.822, 0.944, 0.900 (4 000 trials each).
* **Theorem 5(b)** (MF-δ, independent deadlines): for (n, M, m) = (1000, 8, 6), (2000, 16, 8),
  (3000, 32, 10) the observed failure probabilities were 0.176, 0.117, 0.078 against the predicted
  1 − (1 − 1/(4M))^m = 0.173, 0.118, 0.075.
* **Proposition 6** (random walks): P(two independent simple random walks coincide at round T) on
  C_1001 was measured as 0.174, 0.056, 0.017 for T = 10, 100, 1000 against the predicted
  1/√(πT) = 0.178, 0.056, 0.018 (20 000 trials each). (The difference process is a lazy walk with
  variance T/2 per coordinate, hence the factor 1/√(πT) rather than 1/(2√(πT)).)

The simulations confirmed the three estimates; they are not evidence for the theorems.

## 7. Caveats, what remains open, and confidence

**Caveats.**

* *Model points.* Everything uses M_inv (terminated agents invisible and silent), free local
  communication within a round with 0/1/many collision detection, the knowledge of the entry port,
  the adversary's freedom to choose the port labelling per instance, and uniformity (the rule and the
  memory size do not depend on n or k). If terminated agents were detectable, all of the above is
  moot (Straight-Settle solves the problem with probability 1 in O(k) rounds).
* *The solo law is n-independent only because A is uniform.* With memory growing with n (a counter
  whose overflow encodes a bound on n) the whole obstruction disappears (Counter-Settle).
* *Theorem 1 re-derives `dispersion-promise.md` Thm C.* I re-checked every constant. There is one
  small gap in the refereed version: its Step 7 needs L = ⌊λm⌋ ≈ λm (and not merely L ≥ 1) in order to
  conclude y ≥ c·min(f²/n, 1); my version therefore requires λm ≥ 3 and m ≥ 8s, i.e.
  K_A = ⌈12s/σ⌉ + ⌈8s⌉ + 2, which changes K_A by a constant factor and is irrelevant
  asymptotically. The pair-term step (2.3) is the delicate one: it is valid because D_j is defined
  through R_j, not through R_i; I state it explicitly because a slightly different definition makes
  the bound invalid.
* *Proposition 2 is a lower bound on the failure probability of a specific instance family; it is not
  a statement about all instances.* In particular it does not say that the group's occupied set is
  "random" — the factor max_u P(u + d ∈ S(G_m)) is algorithm-dependent and can be 1.
* *The designs of §4.4–§4.6 are illustrations, not proposals.* They are communication-free or
  LLE-only, they are not competitive in running time (Ω(n) is necessary anyway), and they were
  introduced only to exhibit rigorous obstructions.
* *Theorem 5 assumes the algorithm's deadline is a constant it can recognise with O(1) bits.* An
  algorithm with a randomised stopping rule (e.g. "stop at the first run of b heads") has an unbounded
  deadline distribution; the analysis of Theorem 5 does not apply to it, but neither does the
  analysis of Corollary 5.1 (which is what makes the statement "MF-δ needs b = Ω(log k) bits" a
  statement about *explicit* deadlines).
* Not formalised in Lean.

**What remains open.**

1. The central question: for √n ≲ f(n) ≤ αn, is there an O(1)-bit algorithm with success
   probability bounded below by a positive constant? Theorem 5 and Example 7 rule out the two most
   obvious families; a positive answer needs (i) trajectories that cannot be targeted by the
   adversary and (ii) a global certificate that no agent returns to a node whose agent has died.
2. For f(n) = o(√n): is success 1 − o(1) achievable, and with which dependence on f? The obstruction
   (Theorem 1) is compatible with it, but no construction is known; the bit cost of the best known
   candidate is Ω(log k) (Proposition 6).
3. The escape route identified in Proposition 4(ii): an algorithm whose solo agent never terminates
   and which relies on rendezvous. Does such an algorithm disperse and terminate with constant
   success under √n ≤ k ≤ αn?
4. The promise n − k ≤ h for h ≥ 1: Theorem 3(b) shows it is no better than no promise for
   algorithms with τ > 0, but Fenced-Settle-type algorithms have τ = 0 and might do better; nothing
   is known.
5. Whether the *sharp form* (Proposition 2) can be turned into a matching upper bound for some
   natural algorithm family, i.e. whether the obstruction of Theorem 1 is tight up to constants.

**Confidence.** High for the statements that are negative (Theorem 3, Theorem 5, Corollary 5.1,
Proposition 6, Example 7): they are short counting arguments on explicit instance families, and the
simulations agree with the hand-derived estimates. High for the re-derivation of Theorem 1 (every
constant was re-checked; it agrees with the refereed version of `dispersion-promise.md` up to the
minor K_A correction noted above). Medium-high for Proposition 2 and Proposition 4: they are
straightforward but their *usefulness* depends on how the algorithms in question behave. The
constructive directions (items 1–3 above) are genuinely open; I make no claim about them.
