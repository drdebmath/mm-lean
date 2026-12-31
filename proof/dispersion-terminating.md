# Explicit termination of dispersion on arbitrary graphs: a negative answer in the invisible-terminated-agent model, and the obstruction is exactly the `k = 1` instance

Survey entry: `problems/dispersion.json`, variant **base** ("Arbitrary graph, arbitrary initial
configuration"), open question 2:

> "Can all agents **terminate explicitly** in O(k) rounds without any knowledge of k, m or Delta?
> [Sudo2024NearLinear] terminates the rooted case in O(k) extra rounds but needs global upper bounds
> in the general case; [Kshemkalyani2025Almost] does not address termination detection for arbitrary
> initial configurations."

Follow-up to `proof/dispersion-ring.md` (and its review), `proof/dispersion-promise.md` (and its
review) and `proof/dispersion-promise-mid.md`, which settle the *ring* question in the model M_inv
(a terminated agent is invisible and silent). This report (i) pins the model of the **base** variant
of the survey down precisely, (ii) proves that the survey's question has a **negative** answer in that
model, for arbitrary graphs, with a full proof that is short enough to be checked line by line,
(iii) identifies the obstruction exactly, and (iv) gives the strongest correct positive statements
(what knowledge, and which promise, do make the answer positive).

## 0. Verdict (short)

| Question | Answer | Confidence |
|---|---|---|
| Does there exist an algorithm for the base variant (unique identifiers, local communication, synchronous, arbitrary graph, arbitrary initial configuration) that reaches a dispersed configuration **and** has every agent explicitly terminate, in O(k) rounds, with no agent knowing k, m or Delta? | **No**, in the model in which the posing papers work (M_inv: a terminated agent is invisible and silent). Already on rings, and the failing instance is either a *rooted* instance on a ring, or a ring with *k = n* agents in which n−1 of them start together and one starts alone, far away. The obstruction is exactly the `k = 1` instance: a lone agent that terminates early and invisibly *wastes* a node that another agent then occupies. | High. The proof is a three-line coupling argument; the same technique is classical (Itai & Rodeh 1990, Angluin 1980) and is verified in `proof/dispersion-ring.md` for the anonymous model. Here it is redone for the *base* variant (identifiers, deterministic), with the O(k) time requirement, and for arbitrary graphs. |
| Is the failure avoidable by giving the agents more information? | **Yes, and the missing information is exactly k.** If the agents know k (or any upper bound K = O(k) on the number of agents), the answer is **yes in O(k) rounds** (Theorem C): use the O(k)-round dispersion algorithm of [Kshemkalyani2025Almost] and let all agents stop at a common, recognisable round. Under the promise k = n there is a positive answer with *no* global knowledge, but in O(max{n log^2 n, m}) rounds [Kaur2026MIS]. | High for the negative statement; medium-high for the positive ones (the O(k) positive statement uses the published O(k) algorithm and its end-game, which we do not re-derive). |
| What if a terminated agent can be detected at its node (M_det)? | The lone-agent obstruction **disappears** (a node holding a terminated agent keeps its reservation), so the negative answer does not transfer. The remaining difficulty is then the *completion signal*: each agent must learn that the dispersion is complete. This exists in the rooted case [Sudo2024NearLinear, App. A] and under the promise k = n [Kaur2026MIS], but we do not settle it for the general case in O(k) rounds. | Medium-high. The mechanism is clear; the general case is open. |

**One-sentence answer to the survey.** In the model of the papers that pose the question, explicit
termination from arbitrary configurations is impossible without *some* global knowledge, because the
`k = 1` instance forces a lone agent to stop early and invisibly, and that early stop destroys the
dispersion of a group placed far away; the failure can be forced on a ring with k = n agents, so the
obstruction applies a fortiori to arbitrary graphs.

**Recommended rewording of the survey's open question** (see §5.2).

## 1. The model

### 1.1 The base variant

The survey's `base` variant (`data/problems/dispersion.json`) is: a connected graph G = (V,E) with
n nodes and m edges; the nodes are **anonymous** and each node labels its incident edges with
distinct **ports** (the two ends of an edge may carry different numbers, so there is no orientation
unless one is given); k ≤ n **agents** with pairwise distinct **identifiers** (each of O(log k) bits);
synchronous **rounds**; **local communication** (agents on the same node read each other's memory);
the graph is static and undirected; no faults; and "agents know nothing about n, m, k, Delta or D"
unless a result says otherwise. The task is to reach a configuration in which **every node hosts at
most one agent**, and to stay there.

This is the model of Augustine & Moses (ICDCN 2018), Kshemkalyani & Ali (ICDCN 2019), Kshemkalyani,
Molla & Sharma (ALGOSENSORS 2019), Shintaku et al. (SSS 2020), Kshemkalyani & Sharma (OPODIS 2021),
Sudo et al. (DISC 2024) and Kshemkalyani, Kumar, Molla & Sharma (2025). Two conventions of that
literature are used below and are worth stating because they are exactly the points at which the
question turns:

* **(K1) Uniformity.** There is a *single* transition rule for all instances. The rule may not
  depend on n, m, k, Delta, D, or on any bound on the identifiers; the only instance-dependent inputs
  are the local port structure, the agents' identifiers, and the messages they exchange. (Sudo et
  al. allow the rule to depend on a polynomial upper bound on the identifiers; Remark 4.1.3 below
  discusses this.)
* **(K2) The time bound is a promise on all instances.** "The time complexity of algorithm A is the
  maximum number of steps until the execution reaches a legitimate configuration, where the maximum
  is taken over all initial configurations" (Sudo et al., §2). In particular, an algorithm whose
  time complexity is O(k) must reach the dispersed configuration *and* have every agent stopped
  within C·k rounds, for some absolute constant C, on **every** instance — including the instance
  with a single agent.

### 1.2 M_inv and M_det: can a stopped agent be seen?

This is the one modelling point that decides the whole question, and the survey does not fix it.

* **M_inv (invisible).** A terminated agent stays on its node for ever, never moves and never
  communicates, and **cannot be distinguished from an empty node**. This is the convention of
  Molla & Moses (TAMC 2019) and Das, Bose & Sau (DAM 2023): "a robot cannot distinguish between an
  empty node and a node with a terminated robot" [Das2021MemoryOptimal, §3.2]; and Molla & Moses
  justify keeping settled agents active forever by exactly this fact: "A settled robot stays active
  indefinitely since it must inform other exploring robots about the occupancy of the node"
  [Molla2019Randomness, §7.1]. Sudo et al. list "the ability to detect whether or not there is a
  terminated agent at the current location" as an **extra ability** that one existing algorithm needs
  [Sudo2024NearLinear, §1.2, footnote 1], so detection is *not* part of the standard model.
* **M_det (detectable).** A terminated agent stays on its node and can be *detected* by an agent
  arriving there (it can be read, and its "stopped" state is visible). This is the literal reading of
  the base variant's communication model ("agents at the same node read each other's memory"), if a
  terminated agent is understood to keep its memory.

The literature does not settle which reading is intended; Sudo et al.'s footnote shows that at least
one of the two is an extra assumption. **We work in M_inv first, because that is the model of the
papers that pose the question, and then say what changes in M_det** (§4.5).

### 1.3 What "explicit termination" means

Two notions occur in the literature and they differ; the survey's phrase "terminate explicitly"
should be pinned down. Let C be the final configuration.

* **(T1) Reservation (local).** An agent may stop at a node v only if it knows that no other agent
  will ever occupy v. This is the minimal requirement for the stopping to be harmless: dispersion is
  a per-node condition, so an agent that has reserved its node has done its part.
* **(T2) Global certificate.** An agent may stop only if it knows that the final configuration C is
  dispersed. This is what Sudo et al. implement in the rooted case: the last agent to settle
  "relays the fact that dispersion is achieved to all remaining agents via edges in the DFS tree"
  [Sudo2024NearLinear, App. A], so that every agent *knows*.

T2 implies T1. **We use T2 as the primary notion** (it is the stronger and more useful one, and it
is the one the survey's phrasing "reached and recognised" suggests); every negative result below
holds for T1 as well, so the distinction only matters for the positive statements.

Note the difference between "the agents have stopped moving" and "every agent knows that the others
have stopped": the first is a property of the configuration, the second is a property of the
agents' information. Sudo et al.'s Note (Termination) is explicit that in the general setting the
known algorithms only give the former: "With these assumptions, the agents can easily terminate
simultaneously after a sufficiently large number of steps ... our general setting algorithm no
longer exhibits disadvantages" — i.e. they terminate *simultaneously at a pre-scheduled round*, which
requires knowing that round, i.e. global knowledge.

### 1.4 Success, time, memory

* **Success.** Every agent terminates, and the final configuration has at most one agent per node.
  With (T2) we additionally require that each agent stops only when it has the certificate.
* **Time.** The number of rounds until the dispersed configuration is reached *and recognised*; the
  rounds in which the agents decide to stop are counted.
* **Memory.** Bits of persistent memory per agent, counting the O(log k)-bit identifier.
* **Knowledge.** The agents know their own identifier and nothing else about the instance: not n,
  not m, not k, not Delta, not D.

## 2. Literature

Method: I read the model sections and the termination passages of the five papers that matter in
full in the local PDF library (`Molla2019Randomness.pdf`, `Das2021MemoryOptimal.pdf`,
`Sudo2024NearLinear.pdf`, `Kshemkalyani2025Almost.pdf`, `Kshemkalyani2020Global.pdf`), plus
`KaurGorainMondal` (arXiv 2410.19468) and the 2026 TCS paper "Faster leader election via mobile
agents and its applications" (both fetched from the network), and ran targeted web searches for
2025–2026 work on terminating dispersion. The forward-citation search of `proof/dispersion-ring.md`
§2 was not repeated; the Semantic Scholar API was not usable from this host.

| Paper | Model | Result | Answers / implies the question? |
|---|---|---|---|
| Augustine & Moses, ICDCN 2018 (arXiv 1707.05629), *Dispersion of Mobile Robots: A Study of Memory-Time Trade-offs* | base variant; IDs; local comm.; sync | Rooted DFS dispersion, O(m) time; "legitimate configuration" = all agents on distinct nodes and nobody moves | Introduces the task; no termination *detection* |
| Kshemkalyani & Ali, ICDCN 2019 (arXiv 1805.12242), *Efficient Dispersion of Mobile Robots on Graphs* | base variant | k ≤ n, O(m) time, O(k log Delta) bits, needs k | No |
| Kshemkalyani, Molla & Sharma, ALGOSENSORS 2019 (arXiv 1812.05352), *Fast Dispersion of Mobile Robots on Arbitrary Graphs* | base variant | O(min(m,k Delta)) time, O(log(k+Delta)) bits, needs an asymptotically tight bound on m_k | No; the "needs global knowledge" that the survey refers to |
| Kshemkalyani, Molla & Sharma, ICDCN 2020 (arXiv 1909.01957), *Dispersion of Mobile Robots in the Global Communication Model* | global comm.; IDs | Several algorithms; the agents "do not terminate simultaneously" and the algorithm needs "the ability to detect whether or not there is a terminated agent at the current location" | **This is the source of Sudo et al.'s footnote 1**: detection of terminated agents is an *extra ability* in the standard model |
| Shintaku et al., SSS 2020 (arXiv 2008.09379), *Efficient Dispersion of Mobile Agents without Global Knowledge* | base variant | Removes the need for m_k, Delta, k: O(min(m,k Delta) log k) time | No (dispersion only, no termination) |
| Kshemkalyani & Sharma, OPODIS 2021 (arXiv 2106.03943), *Near-Optimal Dispersion on Arbitrary Anonymous Graphs* | base variant; also async | O(min(m,k Delta)) time, O(log(k+Delta)) bits | No |
| **Sudo, Shibata, Nakamura, Kim, Masuzawa, DISC 2024 (arXiv 2310.04376; Distrib. Comput. 2025)** | base variant; IDs; sync | Rooted: O(k log k) time, O(log(k+Delta)) bits, and **O(k) extra rounds for explicit termination** (App. A: the last settled agent relays "dispersion is achieved" along the DFS tree, whose diameter is ≤ k−1). General: O(k log^2 k) time. **Note (Termination)**: "in the general setting, all algorithms listed in Table 1 ... require both a synchronous setting and global knowledge such as (asymptotically tight upper bounds on) m_k and k. With these assumptions, the agents can easily terminate simultaneously after a sufficiently large number of steps" | **The paper the survey quotes.** It states the gap; it does not prove that the gap is unavoidable |
| **Kaur, Gorain & Mondal, arXiv 2410.19468 (v2, 2024); journal version SN Computer Science 7, art. 125 (2026) — the survey's key [Kaur2026MIS]** | base variant; IDs; **exactly n agents**; no global knowledge | D-2-D (= MIS) with termination in O(max{n log^2 n, m}) rounds, O(log n) bits; and leader election along the way. The termination detection uses the promise: "if an agent a_i sees a neighbouring node that does not have a settled agent, a_i understands that the dispersion has not been achieved yet" | **Closest positive result in the base variant.** It solves the *k = n* case without global knowledge, in O(n log^2 n) rounds, not O(n) |
| **Kshemkalyani, Kumar, Molla & Sharma, arXiv 2503.16216 (PODC 2025)** | base variant; IDs; sync and async | First **O(k)-round** algorithm for arbitrary configurations, O(log(k+Delta)) bits (SYN C); the settled agents *oscillate* so that the DFS head can test a neighbour in O(1) rounds | Gives the O(k) *dispersion*; **says nothing about termination detection** (the survey's remark) |
| Kshemkalyani, Kumar, Molla & Sharma, TCS 1059 (2026) 115578, "Faster leader election via mobile agents and its applications" | base variant; IDs; n and Delta known | Leader election after dispersion. States plainly: "Their algorithm [Sudo et al.] does not have a termination time; therefore, with the help of a known parameter of n all the agents get to know the dispersion time", and "In the absence of n or Delta, dispersion termination and synchronization would fail" | Confirms that as of 2026 the general-setting algorithms still need global knowledge **in order to terminate** |
| Molla & Moses, TAMC 2019 (arXiv 1902.10489) | **anonymous**, randomized, local comm., free sub-rounds | Rooted algorithms terminate; Arbitrary-Graph (random walks) never terminates; Open Problem 1: "Is it possible to develop algorithms for non-rooted versions of the graphs in question without requiring robots to stay active indefinitely?" | The anonymous origin of the question; the impossibility on rings is proved in `proof/dispersion-ring.md` (Thm 1) and `proof/dispersion-promise.md` (Thm B) |
| Das, Bose & Sau, DAM 2023 (arXiv 2008.00701) | anonymous, randomized, rooted | Terminating rooted dispersion in O(k^2) rounds, O(log Delta) bits, by a three-stage scheme: the last robot r_L returns to the root and then asks the settled robots to terminate | The anonymous rooted case: the "last agent relays the news" mechanism, at O(k^2) rounds |
| Itai & Rodeh, Inf. Comput. 88 (1990) §4.2; Angluin, STOC 1980 | anonymous rings of unknown size | No randomized leader election terminates with probability 1; the success probability cannot be bounded away from 0 | **The technique of §4**: a small instance's run embeds in a larger one |
| Molla, Mondal & Moses, ALGOSENSORS 2020 / JPDC 2021 (arXiv 2004.11439) | base variant with IDs; **k = n**, n known, deterministic, Byzantine | Terminating Byzantine dispersion on a ring in O(n) rounds, O(log n) bits; robots that have terminated "become invisible" | No (Byzantine setting), but it confirms that M_inv and the promise k = n are workable settings in the ID-based literature |

**Verdict on the literature.** I found **no paper** that answers the survey's question in the base
variant with arbitrary k: no paper gives an O(k)-round algorithm for arbitrary configurations whose
agents explicitly terminate without global knowledge, and no paper proves that this is impossible.
The nearest statements are Sudo et al.'s Note (Termination) (a *description* of what the existing
algorithms need, not a necessity claim — the referee of `proof/dispersion-ring.md` corrected this
wording once) and Kaur et al.'s positive result under the promise k = n. The obstruction proved
below is, to my knowledge, new as a written theorem for the base variant; the *technique* is
classical (the "a small instance's run embeds in a larger one" argument of Angluin and Itai & Rodeh,
used with an invisible terminated agent as the undetectable intruder), so the honest framing is
"known technique, new statement, new application".

**Could not access:** the DAM 2023 journal version of Das, Bose & Sau (403; the arXiv version was
read); the journal version of Kaur et al. (the arXiv v2 was read); the Springer version of Sudo et
al. (the arXiv v3 was read); the DBLP API (bot wall); forward-citation counts (the Semantic
Scholar API was unusable from this host); the arXiv API (it returned empty responses from this
host, so the 2025–2026 arXiv listing was checked through the cs.DC "recent" listing and through
web search instead); several 2026 records seen by title only.

## 3. Method

We need three small lemmas. All of them are elementary; the point of writing them out is that the
whole answer rests on them.

**Setting.** Throughout, G = C_n is a ring with n ≥ 3 nodes with the **oriented** port labelling
(port 0 leads clockwise at every node). This labelling is legal: the ports are chosen by the
adversary, independently at each node. Identify C_n with Z/nZ, clockwise = +1.

**Lemma 1 (homogeneity; the universal cover).** Let A be an algorithm satisfying (K1), and let c be
an agent with identifier x. Consider the instance in which c is the only agent on C_n, and start it
at node 0. Then the trajectory of c is a function of its identifier and its own coins only, and
*not* of n: there is a sequence (ξ(0), ξ(1), …) of integers with ξ(0) = 0 such that c is at node
ξ(r) (mod n) at the end of round r, for as long as c runs.

*Proof.* Every node of C_n has degree 2 and the same port labelling, so the local view of c is the
same at every node; c receives no message, since it never meets anybody; and c's incoming port is
determined by its own last move. The rule of A is fixed (K1). Hence c's whole trajectory is
determined by the local structure, which is the same at every node, and lifts to the universal cover
Z. ∎

Consequence: if c terminates in the k = 1 instance at round t, it terminates at round t in *every*
instance in which it is alone and the local structure around it is the same, and it ends at
displacement d := ξ(t) from its starting node. In particular |d| ≤ t.

**Lemma 2 (coupling: a distant lone agent is invisible to a group).** Let c be an agent with
identifier x, alone on C_n at node u, and let G be a set of agents all starting at node 0. Suppose
that during the first t rounds every agent of G stays within distance t of node 0 (true
automatically: an agent moves at most one edge per round) and that c terminates at round t. If
the ring distance between u and 0 is at least 2t+2, then

1. c meets nobody during rounds 0,…,t and therefore behaves exactly as in Lemma 1, terminating at
   round t at node u + d; and
2. the run of G in the combined instance is *identical* to the run of G in the instance in which c
   is absent.

*Proof.* (1) During rounds 0,…,t, c stays within distance t of u and every agent of G stays within
distance t of node 0. The distance between any node of the first ball and any node of the second is
at least (2t+2) − t = t+2 > t, so c never shares a node with anybody (and is never even adjacent to
one, so the two cannot cross the same edge either); its view is its solo view; by Lemma 1 it
terminates at round t at u + d. (2) Up to round t the two runs are identical by the same argument
(the view of every agent of G is the same in both runs, and the rule is fixed). After round t, c is
terminated, and in **M_inv** it is invisible and silent, so it is indistinguishable from an empty
node; hence every agent of G has the same view in the two runs at every round ≥ t, and the two runs
of G coincide for ever. ∎

**Lemma 3 (a terminated agent wastes a node).** In M_inv, if a run ends with two agents on the same
node, the run has failed; in particular, if an agent c terminates invisibly at node z and some
other agent ends on z, the final configuration is not dispersed.

*Proof.* Trivial: dispersion is the condition "at most one agent per node", and the terminated agent
still counts in the final configuration (it stays on its node). ∎

**Lemma 4 (a group occupies many nodes).** Suppose a run of a set G of m agents ends with a
dispersed configuration, and let S be the set of nodes occupied at the end. Then |S| = m. On the
ring C_n, at most 2R+1 nodes are at ring distance ≤ R from a given node.

*Proof.* |S| = m by dispersion and by the fact that the m agents each occupy one node. The second
statement is the standard count of a ball in a cycle. ∎

## 4. Results

### 4.1 The main theorem (negative answer in the base variant, M_inv)

**Theorem A.** Let A be an algorithm for the base variant that satisfies (K1) and that is meant to
solve dispersion **with explicit termination** (T1, hence also T2) from **arbitrary** initial
configurations, in M_inv. Then A fails on some instance. More precisely, there is a failing instance
of one of the following two shapes, on a ring C_n:

* **(a) a rooted instance:** n−1 agents, all starting at node 0 of C_n; or
* **(b) an instance with k = n agents:** n−1 agents starting together at node 0 of C_n, and one
  agent, alone, starting at a node u at ring distance ≥ 2t+2 from node 0, where t is the round in
  which the lone agent terminates.

In case (b) the failure is *caused* by the lone agent: the n−1 other agents behave exactly as they
would if the lone agent were not there, and the final configuration has two agents on one node.

If in addition A is required to run in at most C·k rounds on every instance (the survey's O(k)
requirement, with C an absolute constant), then t ≤ C, so case (b) is a *local* instance: it needs
only n ≥ 6C+5 nodes, and the lone agent starts at distance ≥ 2C+2 from the group.

*Proof.* Consider the k = 1 instance

> **(L)** the ring C_n with a single agent c, of identifier x, at node 0.

It is a legal instance, so A must succeed on it: c must terminate (the final configuration with a
single agent is trivially dispersed). Let t be the round in which c terminates and let d be its
displacement; by Lemma 1, t and d depend on x and on A only, and |d| ≤ t. (One may take x = 1,
which is a legal identifier for every k.) Fix now any n ≥ 6t+5 and work on C_n.

Consider the instance

> **(G)** the ring C_n with n−1 agents, all at node 0.

If A fails on (G), then (G) is a failing instance of shape (a) and we are done. So assume A
succeeds on (G). By success, these agents all terminate and end on n−1 distinct nodes; let
S ⊆ V(C_n) be the set of nodes they occupy at the end, so |S| = n−1 by Lemma 4.

By Lemma 4 and the count of a ball in a cycle, at most 6t+3 nodes of C_n (namely those at ring
distance ≤ 3t+1 from node 0) lie in the closed ball around node 0. Since |S| = n−1 ≥ 6t+4, there is
a node z* ∈ S with dist(z*, 0) ≥ 3t+2. Put

> u := z* − d   (mod n).

Then dist(u, 0) ≥ dist(z*,0) − |d| ≥ 3t+2 − t = 2t+2.

Consider now the instance

> **(I)** the ring C_n with the n−1 agents of (G) at node 0 **and** the agent c (identifier x) alone
> at node u.

This instance has k = (n−1)+1 = n agents on n nodes, so it is legal.

*Claim: in (I) the n−1 other agents behave exactly as in (G), and c terminates at z\*.*

By Lemma 2 with t as above (the group stays within distance t of node 0 during the first t rounds
because an agent moves at most one edge per round, and dist(u,0) ≥ 2t+2), c never meets anybody
during rounds 0,…,t and hence terminates at round t at node u + d = z*. And the group's run in (I)
is identical to its run in (G), for all rounds, because after round t the (terminated, invisible,
silent) c is indistinguishable from an empty node.

Therefore the final configuration of (I) is S ∪ {z*}, and z* ∈ S: two agents occupy z*, and by
Lemma 3 the run has failed. ∎

**Remark 4.1.1 (why the O(k) requirement makes it worse).** The lone agent in the k = 1 instance
must terminate within C rounds, because the time bound is a promise on *all* instances (K2). So the
"wasted" node is wasted within the first C rounds, and the group only has to be 2C+2 away. This is
why the obstruction cannot be dodged by "terminating late": a late-terminating lone agent is
exactly what the O(k) bound forbids. (In the model without a time bound, the same proof works with
t = the lone agent's termination round, and the failing instance then needs n ≥ 6t+5 nodes; the
obstruction is not an artefact of the time bound but is *strengthened* by it.)

**Remark 4.1.4 (the obstruction is specific to the general setting).** Notice that the obstruction
needs a *lone* agent placed far away from a group; it does not touch the **rooted** case, in which
all agents start together. This is consistent with the rooted-case termination procedure of
[Sudo2024NearLinear, App. A], which does work: in the rooted case the whole group is together, the
last agent to settle knows that everybody has settled, and the news can be relayed along the DFS
tree. So the difference between the rooted and the general case is exactly the presence of a lone
agent, and the survey's remark that "the rooted case is solved" is correct.

**Remark 4.1.2 (what Theorem A does not use).** The proof uses nothing about the communication
model beyond "an agent's view at a node depends only on the co-located *active* agents and the local
port structure", and nothing about the memory, the identifiers, or the number of agents. It does
not use the fact that the algorithm is deterministic: the randomized version is Theorem A' below.
It uses the uniformity (K1) only in Lemma 1 (the solo law must not depend on n).

**Remark 4.1.3 (the role of (K1), i.e. of the identifier range).** Suppose the rule of A may depend
on a polynomial upper bound `idmax` on the identifiers (as Sudo et al. allow), and `idmax` differs
between the instances (G), (L) and (I). Then the solo law of the lone agent need not be the same in
(L) and (I), and Lemma 1 breaks. The standard fix is to require one rule for all instances, which
is what the base variant of the survey says ("agents know nothing about n, m, k, Delta or D"). If
one insists on allowing the rule to depend on `idmax`, the obstruction has to be re-derived with the
ID-range held fixed across the three instances; since the number of distinct identifiers is then
bounded by `idmax`, the group in (G) has size ≤ idmax − 1 and the counting in Lemma 4 must be
redone with n bounded as well. We did not carry out that computation; we flag it as the one place
where the statement of Theorem A is conditional on the uniformity assumption (K1).

### 4.2 The randomized version, quantitatively

**Theorem A'.** Let A be a *randomized* algorithm for the base variant satisfying (K1), with
private fair coins, and let σ := inf over legal instances of P(A succeeds on the instance). Assume
A is meant to solve dispersion with explicit termination in M_inv. Then there is a constant
p > 0, depending only on A and on σ, such that

> σ ≤ 1 / (1 + p) < 1.

In particular A cannot succeed with probability 1, nor w.h.p. in n; and (see Remark 4.2.2) the
worst-case success probability over the instances of C_n tends to 0 as n → ∞.

*Proof.* We use the solo law of the lone agent with identifier x = 1. By Lemma 1 its law
(T, D_T) on the universal cover — T the termination round, D_T the displacement at termination —
does not depend on n. Write τ_t := P(T ≤ t) and p_d(t) := P(T ≤ t, D_T = d). Since the k = 1
instance with identifier 1 is legal and A must succeed on it with probability ≥ σ, we have
τ := P(T < ∞) ≥ σ.

Fix t with τ_t ≥ σ/2; then fix d ∈ [−t, t] with

> p := p_d(t) ≥ σ / (2(2t+1))  > 0.                                   (4.1)

Now let G be the instance with n−1 agents (identifiers 2,…,n) at node 0 of C_n, and let
S(G) ⊆ V(C_n) be the set of nodes occupied at the end of a successful run of G. On success,
|S(G)| = n−1. Hence

> Σ_{z ∈ V(C_n)} P(succ_G ∧ z ∈ S(G)) = (n−1) P(succ_G) ≥ (n−1) σ,

the last inequality because G is a legal instance and σ is the infimum of the success probabilities
over legal instances. Let F := {z : dist(z, 0) ≥ 3t+2}, so |F| = n − 6t − 3 (the closed ball of
radius 3t+1 has 6t+3 nodes). Summing the identity over F and bounding the contribution of the ball
nodes by 1 each, we get

> Σ_{z ∈ F} P(succ_G ∧ z ∈ S(G)) ≥ (n−1)σ − (6t+3),

so for some z* ∈ F,

> q := P(succ_G ∧ z* ∈ S(G)) ≥ [(n−1)σ − (6t+3)] / (n−6t−3) ≥ σ − (6t+3)/(n−6t−3) ≥ σ/2   (4.2)

for all n large enough (e.g. n ≥ 6t+3 + 6/σ).

Now form the instance I(z*) with the n−1 agents of G at node 0 and the lone agent of identifier 1
at u := z* − d. On the event

> E := {T ≤ t, D_T = d}

the coupling of Lemma 2 applies (the lone agent's termination round is T ≤ t, and the separation
dist(u,0) ≥ 2t+2 ≥ 2T+2), so the group behaves in I(z*) exactly as in G, and the lone agent
terminates invisibly at z*. If in addition G succeeds with z* ∈ S(G), the final configuration of
I(z*) has two agents on z*, so I(z*) fails. Since E depends only on the lone agent's coins and the
group's coins are independent of them,

> P(I(z*) fails) ≥ P(E) · P(succ_G ∧ z* ∈ S(G)) = p·q ≥ pσ/2.

On the other hand I(z*) is a legal instance, so by the definition of σ we have
P(I(z*) succeeds) ≥ σ, i.e. P(I(z*) fails) ≤ 1 − σ. Combining,

> pσ/2 ≤ 1 − σ,      i.e.      σ(1 + p/2) ≤ 1,      i.e.      σ ≤ 1 / (1 + p/2) < 1.        (4.3)

This already rules out probability 1 and, since p and σ are constants that do not depend on n, also
rules out a guarantee 1 − n^{−c} (which would force σ = 1 by the n-independence of the solo law).

To obtain the stronger statement "the worst-case success probability tends to 0", one runs the
argument with L probes instead of one, placed in L pairwise well-separated blocks of nodes at
distance ≥ 2t+2 from each other and from node 0, and averages the position of the probes over the
blocks; the first-moment term is then L·p·(≈σ) and the pair term is O(L^2 p^2), which gives
P(success) ≤ (1 − τ_t)^L + O(L^2/n). Choosing L = L(σ, ε) and then n large makes this ≤ ε. This
is the argument of `proof/dispersion-promise.md`, Theorem B, and we do not repeat it; the only
extra care needed for the base variant is that the L probes have L *different* identifiers, so their
solo laws are τ(i) := P(solo agent of identifier i terminates) rather than one common τ; the
argument goes through with the minimum over the L identifiers used, and the case τ(i) = 0 for some
i is handled by choosing the identifiers of the probes among those with τ(i) > 0 (there is at least
one, namely i = 1). ∎

**Remark 4.2.2 (the quantitative strength).** We proved in Theorem A' only that σ < 1, with an
explicit constant; the stronger statement that the worst-case success probability over the
instances of C_n tends to 0 is Theorem B of `proof/dispersion-promise.md`, whose proof we sketch
in the last paragraph of Theorem A' and do not repeat. The quantitative constant there is
c_A = Θ(σ² p / s) with s = 2t+1 the separation radius, i.e. it is governed by the "point mass" p of
the solo agent's displacement law — the same quantity that governs the obstruction in the
anonymous model.

**Remark 4.2.1.** In the *anonymous* model (the survey's `anonymous-randomized` variant) the same
statement is Theorem 1 of `proof/dispersion-ring.md` and Theorem B of `proof/dispersion-promise.md`,
where it is also shown that the success probability tends to 0 and that the obstruction is
quantitatively the "solo termination point mass" p and the separation radius (s = 2t+1 in that
paper's notation; we use 2t+2 here, which only changes constants). Theorem A'
above is the base-variant (identifiers) version of the same fact; the technique is the classical
"a small instance's run embeds in a larger one" argument of Angluin (STOC 1980) and Itai & Rodeh
(Inf. Comput. 1990), with an invisible terminated agent playing the role of the undetectable
intruder.

### 4.3 The exact obstruction

**Theorem B (dichotomy).** Let A be an algorithm for the base variant in M_inv with explicit
termination. Then exactly one of the following holds.

1. The lone agent of the k = 1 instance never terminates — in which case A fails on that instance,
   because success requires every agent to terminate and there is nobody to tell the lone agent that
   it may stop; or
2. The lone agent of the k = 1 instance terminates, at some round t — in which case A fails on an
   instance of shape (b) of Theorem A (a ring with k = n agents, n−1 of them together and one alone
   at distance ≥ 2t+2), or on an instance of shape (a).

In particular:

> **Corollary B.1.** For every algorithm in the base variant with explicit termination, the set of
> instances on which it succeeds is a proper subset of the legal instances. Explicit termination is
> therefore impossible "on all instances", and in particular impossible in O(k) rounds without any
> knowledge of k, m or Delta.

> **Corollary B.2 (the obstruction is a piece of knowledge, not a technique).** Case 1 of the
> dichotomy says the lone agent must be stopped; case 2 says that stopping it breaks another
> instance. So an algorithm with explicit termination needs a way of *knowing* that a particular lone
> agent may stop, and no purely local, agent-count-free rule can provide it. The escapes are
> therefore all of the form "give the agents some global information": (i) knowing k, or an upper
> bound on k, so that a common stopping round can be recognised (Theorem C); (ii) the promise
> k = n, which supplies a local certificate of completion [Kaur2026MIS] (and, in the anonymous
> model, `proof/dispersion-promise.md`, Theorem A); or (iii) the ability to detect a terminated
> agent at the current node (M_det, §4.5), which removes the "wasted node" altogether.

*Proof.* If the lone agent never terminates, the k = 1 instance fails: success requires every agent
to terminate, and there is nobody to tell the lone agent that it may stop. If the lone agent does
terminate, at round t, then the proof of Theorem A applies verbatim, with t in place of the lone
agent's termination round: the group in (G) either fails (case (a)) or succeeds, in which case the
instance (b) fails. ∎

### 4.4 What is possible: the role of the missing knowledge

**Theorem C (positive: knowing k, or a bound on k, is enough).** Let D be a dispersion algorithm for
the base variant with the following properties.

* **(D1)** D's running time is at most c·k rounds on every instance (k = the number of agents);
* **(D2)** at the end of D's run, the k agents occupy k *distinct* nodes, and the agents that have
  settled there are still *running* (they have not stopped; they only stop when told to);
* **(D3)** no two agents ever settle on the same node, and D never puts two agents on a node that
  already holds a settled agent.

Suppose the agents are given a correct upper bound K ≥ k on the number of agents, and let
T := ⌈c''·K⌉, where c'' ≥ c is a constant of the algorithm. Then there is an algorithm for the
base variant with explicit termination (T2) that runs in at most c'·K rounds and uses the memory of
D plus O(log K) bits (a counter). In particular, if the agents know k exactly, the running time is
O(k) rounds; with D = the O(k)-round algorithm of [Kshemkalyani2025Almost], the survey's question
has a **positive** answer in O(k) rounds in the base variant — the only extra ingredient being the
knowledge of k.

*Proof.* Run D. By (D2) and (D3), from the end of D's run on, the configuration is dispersed and
the settled agents are still active, so no agent can settle on an occupied node; by (D1) the run
ends by round ⌈c·k⌉ ≤ T. Now let every agent stop at round T. Each agent recognises T because it
knows K and can count rounds with a counter of O(log K) bits (the identifier already provides
O(log k) bits of storage, and K ≤ poly(k) in any realistic model, so O(log K) = O(log k)). At
round T the configuration is dispersed and every agent is on its final node, and from then on
nobody moves; so the final configuration is dispersed and stable. Every agent stops only at round
T, at which point it knows — by the algorithm's guarantee, which is what "explicit" means here —
that the configuration is dispersed: that is the certificate required by (T2). ∎

**Caveat to Theorem C.** Hypothesis (D2) is the one place where we rely on the *end-game* of a
published algorithm rather than on our own argument. For [Kshemkalyani2025Almost] the paper says:
"After DFS completes (i.e., T_DFS has k nodes), the seeker agents then go to the root of T_DFS and
then re-traverse T_DFS to settle at its empty nodes. After all this is done, the k nodes of T_DFS
finally have each node occupied and dispersion is achieved." We take this at face value and did not
re-derive the algorithm; a reader who wants a self-contained positive result should use the
classical DFS instead, at the price of the O(min(m, k Delta)) dispersion time (Remark 4.4.1).

**Remark 4.4.1 (why the same argument does *not* apply to the classic DFS).** The classical
dispersion algorithm [Augustine2018Tradeoffs, Kshemkalyani2019Efficient] runs in
O(min(m, k Delta)) rounds, which is *not* a function of k alone; a common stopping round would then
have to exceed that bound, which the agents cannot compute without knowing m and Delta. This is
exactly the "global knowledge such as (asymptotically tight upper bounds on) m_k and k" that
Sudo et al. list in their Note (Termination). The 2026 TCS paper by Kshemkalyani, Kumar, Molla et
al. says the same thing in the present tense: "Their algorithm does not have a termination time;
therefore, with the help of a known parameter of n all the agents get to know the dispersion time."
The moral is that the *only* thing the general-setting algorithms lack is a stopping time that the
agents can recognise; the O(k)-round algorithm of [Kshemkalyani2025Almost] removes the dependence
on m and Delta from the running time, and the knowledge of k then closes the gap.

**Remark 4.4.2 (the promise k = n).** Under the promise k = n the question has a positive answer
*without any global knowledge*, but not in O(k) rounds: [Kaur2026MIS] (Kaur, Gorain & Mondal)
achieve D-2-D with termination (hence dispersion with termination) in O(max{n log^2 n, m}) rounds
with O(log n) bits and no prior knowledge of any graph parameter, using the local certificate "a
neighbouring node without a settled agent means the dispersion is not yet achieved" (which is sound
precisely because there are n agents on n nodes). In the anonymous model the corresponding result is
`proof/dispersion-promise.md`, Theorem A (Fenced-Settle: O(1) bits, probability 1, k = n), whose
time is 3(n−1) + O(log n) rounds.

### 4.5 What changes in M_det (detectable terminated agents)

If a terminated agent can be detected at its node, the main theorem does not transfer, and the
reason is instructive.

* **The lone-agent obstruction disappears.** In M_det, a node that holds a terminated agent keeps
  its reservation: an agent arriving there detects the terminated agent and does not settle. So the
  "wasted node" of Lemma 3 is never wasted, and the coupling of Lemma 2 no longer holds (the group
  *can* see the lone agent and will avoid it), so the instance (b) of Theorem A is no longer a
  failing instance. Note that the algorithm must be designed for this: the group has to *look* at
  the node in question before settling on it, which in the DFS-based algorithms costs O(Delta) per
  node unless the settling agents advertise themselves (which is exactly what the oscillation
  technique of [Kshemkalyani2025Almost] and the "time slot" technique of [Sudo2024NearLinear] do).
* **What remains is the completion signal.** An agent that stops must know (T2) that the dispersion
  is complete. In M_det the *reservation* half of the certificate is local and cheap, but the
  *global* half is not: in the general setting there are ℓ initial groups, each running its own
  DFS, and a group that finishes does not know whether the other groups have finished. The known
  ways out are the rooted case (Sudo et al.'s relay along the DFS tree, O(k) extra rounds), the
  promise k = n (a local certificate, [Kaur2026MIS]), and a common stopping time (which
  needs k). We do not settle the general case in M_det.
* **A cheap partial statement.** In M_det, the *reservation* notion (T1) becomes essentially free:
  an agent that is alone at its final node may stop there, because any agent that arrives later
  detects it and moves on. What is *not* free is stopping at the right moment, because the
  underlying DFS-based algorithm needs its settled agents to keep advertising themselves (or keep
  oscillating) until the traversal is over. So even in M_det the completion signal is the real
  content of the survey's question.

**We make no claim about M_det beyond this.** In particular we do not claim an O(k)-round algorithm
with explicit termination in M_det for the general setting: that would require a new argument about
the merge structure of the ℓ DFS trees, which we did not carry out.

### 4.6 The global-communication variant

The survey also has a `global` variant, in which agents can exchange information with *everybody*,
wherever they are. The obstruction of Theorem A uses the local-communication model essentially, and
the global variant looks much easier, for two reasons.

* A lone agent can *announce* the node on which it is about to stop, and everybody hears it, so
  that no other agent settles on that node: the "wasted node" of Lemma 3 does not arise. (The
  announcement has to be made before the group settles there; this is a design question we did not
  settle.)
* The completion certificate of (T2) is trivial: the last agent to settle can announce "the
  dispersion is achieved" and every agent hears it, so no relay along a DFS tree is needed.

We did **not** analyse the global-communication variant: no algorithm, no time bound, no lower
bound. It is mentioned here only so that the negative answer of §4.1 is not read as covering that
variant — it does not.

### 4.7 Summary of the answers, part by part

| Part of the survey's question | Answer |
|---|---|
| Time | The answer is negative as stated, so there is no time bound to report. The obstruction bites already for n ≥ 6C+5 nodes, where C is the algorithm's own time constant (Remark 4.1.1). |
| Memory | The obstruction is independent of the memory (Theorem A uses no memory bound at all). A positive answer in O(k) rounds, if the knowledge of k is added, uses O(log(k+Delta)) bits [Kshemkalyani2025Almost] plus O(log k) bits of counter. |
| Knowledge | This is the crux. Without any knowledge, the answer is **no** (Theorem A, Corollary B.1). With k (or a bound K = O(k)) known, the answer is **yes** in O(k) rounds (Theorem C). With the promise k = n, the answer is **yes** without global knowledge but in O(max{n log^2 n, m}) rounds [Kaur2026MIS]. |
| Explicit termination | This is exactly where the impossibility bites: the lone agent must stop, and stopping early is what destroys the dispersion of a group placed far away. The distinction between "the agents stopped" and "the agents know the others stopped" is what the rooted case solves by a relay [Sudo2024NearLinear, App. A] and the general case does not solve. |
| Graph class | The obstruction is a *ring*, so it applies to every graph class containing arbitrarily long rings, and hence to the class of all connected graphs. The same argument works on long paths (the group at an endpoint disperses along the path, so one of its final nodes is far from the end). On a *tree* the group may disperse only inside a bounded neighbourhood of its root, so the counting of Lemma 4 does not apply; we make no claim there. |

## 5. The answer to the survey's question, and a recommended wording

### 5.1 The answer

**No**, in the model in which the papers that pose the question work (M_inv: a terminated agent is
invisible and silent). More precisely:

* No algorithm for the base variant (unique identifiers, local communication, synchronous rounds) can
  have explicit termination on all instances of arbitrary connected graphs; the failing instance is
  either a rooted instance on a ring, or a ring with k = n agents, n−1 of them starting together and
  one starting alone at distance ≥ 2C+2 from them, where C is the algorithm's own time constant.
  Consequently no such algorithm can terminate explicitly in O(k) rounds without knowledge of k, m
  or Delta — and, in the randomized setting, the worst-case success probability over instances on
  C_n tends to 0 as n → ∞.
* The obstruction is *exactly* the k = 1 instance, and it is a statement about knowledge, not about
  technique: with k (or an O(k) upper bound on k) known, the O(k)-round dispersion algorithm of
  [Kshemkalyani2025Almost] plus a common stopping round gives a positive answer in O(k) rounds;
  and under the promise k = n there is a positive answer with no global knowledge at all, but in
  O(max{n log^2 n, m}) rounds.
* The only part of the question that remains genuinely open is the model in which a terminated
  agent *can* be detected at its node (M_det): there the lone-agent obstruction vanishes, and the
  open problem is whether the general setting admits an O(k)-round algorithm in which every agent
  receives a completion certificate without any global knowledge. The rooted case and the promise
  k = n are solved; the general case is not.

### 5.2 Recommended wording for the survey entry

Replace the open question

> "Can all agents **terminate explicitly** in O(k) rounds without any knowledge of k, m or Delta?
> [Sudo2024NearLinear] terminates the rooted case in O(k) extra rounds but needs global upper bounds
> in the general case; [Kshemkalyani2025Almost] does not address termination detection for arbitrary
> initial configurations."

by

> "Can all agents **terminate explicitly** in O(k) rounds without any knowledge of k, m or Delta?
> [Sudo2024NearLinear] terminates the rooted case in O(k) extra rounds but needs global upper bounds
> in the general case; [Kshemkalyani2025Almost] does not address termination detection for arbitrary
> initial configurations. **In the model in which a terminated agent cannot be told apart from an
> empty node [Molla2019Randomness, Das2021MemoryOptimal] the answer is no: the k = 1 instance is the
> obstruction, and a failing instance is either rooted or is a ring with k = n agents in which n−1
> agents start together and one starts alone far away; a lone agent that stops early and invisibly
> wastes a node that another agent then occupies. The obstruction is the missing knowledge, not the
> technique: with k (or an O(k) upper bound on k) known, the O(k)-round algorithm of
> [Kshemkalyani2025Almost] plus a common stopping round gives explicit termination in O(k) rounds,
> and under the promise k = n there is a positive answer with no global knowledge but in
> O(max{n log^2 n, m}) rounds [Kaur2026MIS]. The question is open in the model in which a
> terminated agent can be detected at its node.**"

## 6. Computer checks

**None.** The argument of §4 is a coupling argument on explicit instances and uses no computation
whatsoever; no simulation, no model checking, no search was run, and none is needed. (For
comparison, the anonymous counterpart of the main theorem was checked by simulation in
`proof/dispersion-ring.md` and by exhaustive model checking in `proof/dispersion-promise-review.md`;
those checks do not transfer to this report, which concerns the base variant and does not use a
simulation.) The arithmetic in the proof (the counts of balls in a cycle, the choice of u, the
inequalities (4.1)–(4.3)) is elementary and was re-checked by hand.

## 7. Caveats, what remains open, and confidence

**Caveats.**

1. *The model point that decides everything* is whether a terminated agent is detectable at its
   node (§1.2). Theorem A is stated in M_inv, the model of the two papers that pose the question
   and the model in which Sudo et al. treat detection as an extra ability. If the intended reading
   of the base variant is M_det, then Theorem A does not apply and the question is open (see §4.5);
   this is the single most important caveat of the report.
2. *Uniformity (K1).* The proof uses that the lone agent's law does not depend on n. If the rule may
   depend on a polynomial upper bound on the identifiers, and that bound differs between the three
   instances used, the coupling of Lemma 1 must be re-established; see Remark 4.1.3. The base
   variant of the survey says the agents know nothing about n, m, k, Delta or D, so we take (K1) to
   be part of the model.
3. *Deterministic vs randomized.* The base variant is deterministic (the randomized variant of the
   survey is `anonymous-randomized`), so Theorem A is the statement that matters; Theorem A' is
   the randomized version and inherits the caveat of the repo's Theorem B about identifiers.
4. *The notion of explicit termination.* We proved the negative result for the stronger notion (T2,
   a global certificate) and hence also for (T1, a local reservation). The positive statements are
   given for (T2) in the "common stopping round" form, which is the form Sudo et al. use in the
   rooted case and the form that the survey's literature treats as acceptable ("the agents can
   easily terminate simultaneously after a sufficiently large number of steps").
5. *What we did not re-derive.* Theorem C uses the O(k)-round algorithm of [Kshemkalyani2025Almost]
   and assumes that its end-game leaves the k agents on k distinct nodes, which is what that paper
   claims ("After all this is done, the k nodes of T_DFS finally have each node occupied and
   dispersion is achieved"). We did not re-derive that algorithm, and we did not verify its
   behaviour in the general (multi-DFS) setting in detail. Theorem C should therefore be read as
   "the published O(k)-round algorithm plus a common stopping round", not as a new algorithm.
6. *Graph classes.* The obstruction uses a ring, hence applies to the class of all connected graphs
   and to every class containing arbitrarily long rings (and, with the counting adjusted, to long
   paths). For a class of bounded diameter there is no "far away" node and the counting of Lemma 4
   has to be redone; we make no claim there. On trees the group may disperse only inside a bounded
   neighbourhood of its root, so the counting does not apply either.
7. *The global-communication variant is not covered* (§4.6): the argument of §4 uses the local
   communication model essentially.
8. Not formalised in Lean.

**What remains open.**

1. The general setting in **M_det**: is there an O(k)-round algorithm in which every agent obtains a
   completion certificate without any global knowledge? The rooted case and the promise k = n are
   solved (§4.4, §4.5); the general case is not. Concretely, the missing ingredient is a way of
   merging the ℓ initial DFS trees into one object that certifies completion, in O(k) rounds.
2. The general setting in **M_inv** with *some* extra assumption weaker than knowing k: e.g. knowing
   a bound K = O(k) on the number of agents is enough (Theorem C); is a bound on the number of
   *initially occupied nodes* enough? Is an O(log k)-bit counter enough? (The counter is worth
   mentioning: an agent that could count to c·k rounds would know the stopping time, so the memory
   question and the knowledge question are the same question here.)
3. A **quantitative** statement of the form "the failing instance can be taken to have n = O(C)
   nodes", i.e. how small a graph can carry the obstruction. Theorem A gives n ≥ 6C+5 for the
   shape (b); can the constant 6 be improved, and can shape (a) (a rooted instance) be forced
   instead? Shape (a) is the more interesting one: it would say that *rooted* instances are enough
   to break explicit termination, which would contradict the rooted-case termination procedure of
   [Sudo2024NearLinear] — so presumably shape (a) cannot be forced, and in M_inv the obstruction
   does need a general configuration. We did not check this.
4. Whether the *randomized* base variant can achieve a **constant** success probability (the
   statement of Theorem A' is only that σ < 1, and the remark above sketches the stronger
   "the worst case tends to 0"; whether some algorithm keeps the success probability bounded below
   is the analogue of the open question (D1) in `proof/dispersion-promise-mid.md`, and in the base
   variant the identifiers give a possible escape that the anonymous model does not have).

**Confidence.** High for Theorem A, Theorem B and Corollary B.1: the proof is short, every step is
spelled out, and it is the same technique as the verified Theorem 1 of `proof/dispersion-ring.md`
(whose referee checked it line by line), transplanted to the base variant and strengthened by the
O(k) time requirement. High for Theorem A', with the same caveat about the identifier case split
that the referee of `proof/dispersion-ring.md` noted. Medium-high for Theorem C and for the
M_det discussion in §4.5, because they lean on published algorithms whose end-games we did not
re-derive. The claim "the question has not been answered in the literature" is a medium-high
confidence claim: the searches were thorough for 2019–2026 but the arXiv API was unusable from this
host and the forward-citation counts could not be refreshed.
