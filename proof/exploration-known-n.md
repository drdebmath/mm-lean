# Is Omega(log n) memory necessary for exploration with stop when n is known?

Survey entry: `problems/exploration.json`, variant `known-n`, open question:
"Is Omega(log n) bits necessary when n is known? The trap arguments [Fraigniaud2005Automaton]
are stated for agents that know nothing."

**Verdict.** Yes. The lower bound is Theta(log n) bits, and in fact at least n states.
The question is settled by short arguments that are already in, or follow at once from, the
literature. The survey entry currently records only omega((log n)^{1-eps})
(Disser et al., Cor. 25), which is weaker than what is known. Confidence: high (about 95%).
The remaining doubt is about what the survey counts as "known" or "folklore", not about the
mathematics. The two proofs below are elementary and self-contained, and a random test of
the construction in Theorem 2 passed (Section 4.4).

Two different facts answer the question:

1. **Stopping alone forces the agent to count.** A K-state agent that knows n, and even knows
   the whole port-labelled graph (an oriented n-cycle), cannot explore it with stop unless
   K >= n. So it needs at least ceil(log2 n) bits (Theorem 1). This is the counting
   phenomenon that Fraigniaud, Ilcinkas, Rajsbaum and Tixeuil note in passing for
   "terminating exploration" ([Fraigniaud2006Reduced], start of Section 5: "A robot cannot
   solve this task in graphs with more nodes than its number of states, by Lemma 1"). Their
   argument depends only on the size of the graph, so knowing n does not help.
2. **Traps work at every fixed size n.** Even for the weaker task of perpetual exploration
   (visit every node, no stop), knowing n does not help. Every K-state agent has a trap with
   at most K+1 nodes ([Fraigniaud2005Automaton] Thm 2; multigraphs) or at most K+2 nodes
   ([Fraigniaud2006Reduced] Thm 1; simple graphs). A trap can be padded to exactly n nodes
   for every larger n, because the agent never traverses some edge and never visits the
   padding. So an agent built for n-node graphs needs about n states (Theorem 2 and
   Corollary 3). Below I also give a self-contained construction of a simple planar trap with
   at most 2(d-1)K+2 nodes, which can be padded in the same way.

Disser, Hackfeld and Klimm (JACM 2019) state the conclusion outright in their abstract:
"for a single agent without pebbles Theta(log n) bits of memory are necessary and sufficient
to explore any graph with at most n vertices". Their agents may depend on n, and they cite
[Fraigniaud2005Automaton] for this.

---

## 1. Precise setting

- Graph: connected, undirected, anonymous, port-labelled. At a node of degree deg(v) the
  ports are 1..deg(v) (or 0..deg(v)-1), with no consistency between the two ends of an edge.
- Agent: one deterministic automaton A = (S, s0, lambda, delta, H). It has K = |S| states and
  a set H of halting states. The output lambda(s) is the exit port (Moore model, as in
  [Fraigniaud2005Automaton] and [Diks2004Tree]). After moving, the agent reads the input
  (entry port, degree) and updates its state by delta. It stops when it enters a state in H.
  Memory is ceil(log2 K) bits.
- Knowledge of n: the agent may be designed for n, so we have a family A_n with K(n) states.
  The hard-wired n is part of the automaton and is not counted separately. A lower bound on
  K(n) is therefore exactly what "Omega(log n) bits when n is known" asks for. A known upper
  bound N >= n is weaker knowledge than knowing n, so any lower bound for known n also holds
  for known N.
- Exploration with stop: from any start node, the agent visits every node and then enters a
  halting state. Perpetual exploration: it visits every node eventually.
  [Fraigniaud2005Automaton] uses "traverse every edge". The node version is harder for the
  adversary, and padding (below) turns an edge-trap into a node-trap.
- Upper bound: O(log n) bits, using Reingold's log-space universal exploration sequences
  together with a step counter ([Reingold2008Undirected], [Koucky2002Backtracking]; stated
  for agents in [Disser2019Pebbles]).

## 2. Lower bounds that existed before, and what each one assumes

| Result | Task | Knowledge assumed | Graph class | Bound |
|---|---|---|---|---|
| Rollik 1980 [Rollik1980Planar] | perpetual (teams of automata) | none, but the bound is stated by size: graphs with at most n nodes | cubic planar | traps of tower-type size. For one automaton the trap size gives Omega(log n) bits for graphs with <= n nodes (as read in Ilcinkas's thesis, p. 13) |
| Fraigniaud-Ilcinkas-Peer-Pelc-Peleg, TCS 2005 [Fraigniaud2005Automaton], Thm 2 / Cor 3 | perpetual, edge traversal | stated for "no knowledge", but the proof is a trap of at most K+1 nodes for every K-state robot, so it holds at every fixed size (see Section 4) | planar, max degree d >= 3; loops and multi-edges allowed (simple graphs: K+d+2 nodes, Remark after Thm 2, no proof given) | ceil(log2 n) bits for n-node planar graphs (Cor 3). Thm 4 / Cor 5: Omega(D log d) |
| Fraigniaud-Ilcinkas-Rajsbaum-Tixeuil 2006 [Fraigniaud2006Reduced] | Thm 1: perpetual, trap with at most |S|+2 nodes, simple. Thm 5 / Cor 5: terminating exploration with one pebble, trap of size O(K^3) | Thm 5 is stated for "graphs of at most n nodes" | max degree 3 | Omega(log n) bits, even with a pebble, for graphs with <= n nodes |
| Diks-Fraigniaud-Kranakis-Pelc 2004 [Diks2004Tree] | trees: stop needs Omega(log log log n) (Thm 3.2); return needs Omega(log n) even for one known tree (Thm 4.1) | stop: n unknown, and the proof compares two trees of different sizes. Return: knowledge does not matter | trees, max degree 3 | as stated |
| Beame-Borodin-Raghavan-Ruzzo-Tompa, Inf. Comput. 1996, Thm 17 | traversing all labelled n-cycles by a walking automaton (WAG) with Q states and P passive pebbles | non-uniform: the automaton is built for n | cycles | (P+4)Q >= n. Their WAG does not read the entry port, so it is weaker than the agent model. For agents, perpetual exploration of cycles needs O(1) states |
| Disser-Hackfeld-Klimm, JACM 2019 [Disser2019Pebbles] | visiting all nodes; Thm 23 builds traps of size O(s^{2^{5k}}) for k agents with s states | agents may depend on n ("every graph with at most n vertices") | general | Cor 25: an agent with O((log n)^{1-eps}) bits needs Omega(log log n) pebbles. The abstract states Theta(log n) bits without pebbles, citing FIPPP |

## 3. Literature check

Sources: the local PDFs (FIPPP 2005, FIRT 2006, Diks 2004, Disser 2019, Bojko 2022), plus
Ilcinkas's PhD thesis, Beame et al. 1996 and Edmonds's JAG paper, downloaded and read. I ran
web searches in standard and extended mode, and pulled the Semantic Scholar citation list of
FIPPP (TCS 2005), 100 citing papers from 2015-2026, and scanned the titles.

| Paper | Model | Result | Answers or implies the known-n question? | Why |
|---|---|---|---|---|
| Fraigniaud, Ilcinkas, Peer, Pelc, Peleg, *Graph exploration by a finite automaton*, TCS 345 (2005) [Fraigniaud2005Automaton] | Moore robot, perpetual edge exploration, no knowledge | trap with at most K+1 nodes (planar, max degree d); Cor 3: ceil(log n) bits for n-node planar graphs | **Implies (perpetual, so also stop)** | The trap depends only on the automaton. A robot A_n built for n is just another K-state robot. If K+1 <= n, subdividing an untraversed edge pads the trap to exactly n nodes. Cor 3 is even phrased per size n. |
| Fraigniaud, Ilcinkas, Rajsbaum, Tixeuil, *The reduced automata technique for graph exploration space lower bounds* (LNCS 3895, 2006; SIROCCO 2005) [Fraigniaud2006Reduced] | Thm 1: perpetual, simple traps. Section 5: terminating exploration with one pebble | Thm 1: simple trap with at most |S|+2 nodes. Section 5: "cannot solve [terminating exploration] in graphs with more nodes than its number of states". Thm 5 / Cor 5: Omega(log n) bits with a pebble, for graphs with at most n nodes | **Implies, and almost states it** | The Section 5 remark is the counting argument of Theorem 1 below. Thm 5 is phrased for "all graphs of at most n nodes". The proof of Thm 5 is only sketched in the conference text. |
| Disser, Hackfeld, Klimm, *Tight bounds for undirected graph exploration with pebbles and multiple agents*, JACM 2019 (SODA 2016) [Disser2019Pebbles] | agents may depend on n | abstract: "Theta(log n) bits ... necessary and sufficient to explore any graph with at most n vertices" | **Answers (as a statement, citing FIPPP)** | Explicitly the "at most n" (known bound) form. The survey cites only their weaker Cor 25. |
| Ilcinkas, PhD thesis *Complexité en espace de l'exploration de graphes* (Paris XI, 2006) | Part I: no knowledge | p. 13: the Omega(log n) bound "pour l'exploration des graphes d'au plus n sommets prouvée par Rollik" also holds with a pebble | Implies | Bounds stated by size class |
| Rollik, *Automaten in planaren Graphen*, Acta Inform. 1980 [Rollik1980Planar] | teams of automata, cubic planar | no finite team explores all such graphs; traps of tower size | Implies Omega(log n) for one automaton (as cited in FIRT and the Ilcinkas thesis) | trap argument by size (not read directly) |
| Budach 1978 [Budach1978Labyrinths] | labyrinths | no finite automaton explores all of them | No quantitative size bound used here | traps very large |
| Diks, Fraigniaud, Kranakis, Pelc, *Tree exploration with little memory*, SODA 2002 / J. Algorithms 2004 [Diks2004Tree] | trees | stop: Omega(log log log n), n unknown. Return: Omega(log n), even for one fixed known tree. Known bound N: O(log N) for stop | Return case: yes, trivially. Stop case: **not for known n** | The stop proof compares trees T and T' of different sizes (T' has up to K+1 copies of principal subtrees of T), so it does not carry over to known n. |
| Ambühl, Gasieniec, Pelc, Radzik, Zhang, *Tree exploration with logarithmic memory*, TALG 2011 [Ambuhl2011Tree] | trees | O(log n) for return | No (upper bound) | |
| Gasieniec, Radzik, *Memory efficient anonymous graph exploration*, WG 2008 (survey) | | survey of basic walk, rotor-router, etc. | No new lower bound, from the abstract | full text not accessed |
| Beame, Borodin, Raghavan, Ruzzo, Tompa, *Time-space tradeoffs for undirected graph traversal by graph automata*, Inf. Comput. 130 (1996), Thm 17 | non-uniform non-jumping JAG (WAG), cycles | Q states, P pebbles: (P+4)Q >= n to traverse all labelled n-cycles | Related, not directly | Non-uniform, so n is effectively known, but the WAG does not read entry ports. It is the same counting phenomenon in a weaker model. |
| Cook, Rackoff, SICOMP 1980 (JAGs) | jumping automata | PQ = omega(1) for undirected traversal; log^2 n / log log n space for directed | Related | non-uniform; not read directly (via Edmonds and Beame et al.) |
| Edmonds, *Time-space trade-offs for undirected st-connectivity on a JAG* (STOC 1993) | JAG | time-space tradeoffs | No | remarks that "with a sub-linear number of states the model goes into an infinite loop" |
| Fraigniaud, Ilcinkas, Pelc, *Impact of memory size on graph exploration capability*, DAM 2008 | regular graphs | polynomially more states strictly enlarge the explorable class | No | different question |
| Bojko et al., *Tree exploration in dual-memory model* (MFCS 2021 / arXiv 2112.13449) | trees | related-work summary only | No | |
| Martynova-Okhotin, Kunc-Okhotin (graph-walking automata, 2020-2023) | state complexity of halting/returning GWA | blow-up bounds for conversions | No | different question |
| Forward citations of FIPPP 2005 on Semantic Scholar (2015-2026; dispersion, dynamic rings, pebble automata, ...) | | | none found that revisit known-n memory lower bounds | title scan; nothing relevant |

**Not accessed:** Rollik 1980 (Acta Informatica, paywalled; read via FIPPP, FIRT and the
Ilcinkas thesis), Cook-Rackoff 1980 full text, the Gasieniec-Radzik WG 2008 survey full text,
Budach 1978, and the journal version of FIRT with a full proof of Thm 5. I did not query
Google Scholar or DBLP directly; I used WebSearch (standard and extended) and the Semantic
Scholar API instead.

## 4. Results with proofs

### 4.1 Theorem 1 (stop needs n states, even knowing the whole graph)

> Let n >= 3. Let A be a deterministic K-state agent (Moore model, with halting states) that
> explores with stop the oriented n-cycle C_n. Then K >= n. This holds even though A knows n,
> the graph and its port labelling. So exploration with stop of n-node graphs needs at least
> ceil(log2 n) bits, even when n is known and the graphs are restricted to cycles.

*Port labelling.* At every node, port 0 leads clockwise and port 1 counter-clockwise. Every
node then looks identical, and a node is entered by port 1 exactly when the agent left the
previous node by port 0 (and vice versa).

*Proof.* Let s_0 = s0 and s_{k+1} = delta(s_k, (1 - lambda(s_k), 2)) until a halting state is
reached. Because the input after a move depends only on the port just used, this state
sequence is the same for every start node and every n. Let h be the first time with
s_h in H (h is infinite if there is none).

- If s_i = s_j for some i < j <= h, the sequence is periodic from i on and reaches no halting
  state, so h is infinite and A never stops. This contradicts exploration with stop.
- Otherwise s_0, ..., s_h are distinct, so h <= K - 1. Before halting, the agent has made h
  moves and visited at most h + 1 <= K distinct nodes.

Since A must visit all n nodes before halting, n <= K. ∎

*Model variants (constant factors only).*

- Mealy agents choose the exit port from (state, input). The configuration is then
  (state, last entry port), with at most 2K + 1 values, and the same argument gives
  K >= (n - 1)/2.
- If the agent may wait in place, use (state, last input) as the configuration; the bound
  changes only by a constant factor.
- If the agent sees the degree before its first move, nothing changes: every degree is 2.

*Matching upper bound on cycles.* Leave by the port other than the entry port and count to
n - 1, which takes ceil(log2 n) + O(1) bits. So on cycles with known n the answer is
Theta(log n), with the constant 1 in front of log n.

### 4.2 Theorem 2 (fixed-size traps, so perpetual exploration with known n also needs Omega(log n))

> Let d >= 3. For every K-state agent (Moore model, halting states allowed) and every
> n >= 2(d-1)K + 2, there is a **simple planar** graph with exactly n nodes and maximum
> degree d, and a start node, from which the agent never visits some node. If loops and
> multi-edges are allowed, n >= K + 1 suffices (from [Fraigniaud2005Automaton] Thm 2 plus
> padding).

**Padding lemma.** Let (G, v0) be a graph in which the agent never traverses some edge e, in
either direction. For every m >= 0, subdivide e by m new nodes, keeping the port numbers at
both ends of e. The agent behaves the same in the new graph and never visits the new nodes.

*Proof.* Induction on time. The agent is always at an old node with the same degree; it
enters by the same port and leaves by a port of an edge it also traversed in G, so that edge
is not e. ∎

Subdividing preserves planarity and keeps the maximum degree, since the new nodes have
degree 2. It removes multiplicity on e. If the trap has a node of degree 1 that is never
visited, one can instead attach a path to it.

*Multigraph version.* [Fraigniaud2005Automaton] Thm 2 gives a trap with at most K+1 nodes in
which some added edge is never traversed. Subdivide it n - |G| >= 0 times. In the
halting-agent case, see the start of the next proof.

**Self-contained simple planar construction.** Let Gamma = <a_1, ..., a_d | a_i^2 = 1> and
let T be its Cayley graph: the infinite d-regular tree, where edge {y, y a_i} gets colour i
and port i at both ends. In any graph where each visited node has degree d and colour-equal
port labels, the input after leaving by port c is (c, d). So the state sequence is
s_{k+1} = F(s_k) with F(s) = delta(s, (lambda(s), d)), independent of the graph. Let
c_k = lambda(s_k). The position in T is y_k = c_0 c_1 ... c_{k-1}, read as a product of
generators.

*Halting case.* Suppose a halting state occurs at time h before any state repeats. Then
h <= K - 1, and the visited set V' = {y_0, ..., y_h} is a subtree with at most K nodes. Build
G from the induced subtree T[V'] by putting a fresh leaf on each tree edge that leaves V',
with the same colour at the V' end. The agent behaves the same in G and halts, but never
visits those leaves. There are (d-2)|V'| + 2 >= 1 such leaves.

*Non-halting case.* Let t < t' <= K be the first repetition, s_t = s_{t'}, and let
p = t' - t. Then s_{k+p} = s_k for all k >= t, and no halting state ever occurs. Let
w = c_t ... c_{t'-1} and g = y_t w y_t^{-1}. Then y_{k+p} = g y_k for every k >= t. (Write
y_{k+p} = y_t · w · (c_t ... c_{k-1}) and use y_k = y_t (c_t ... c_{k-1}).)

- **Case A: g^2 = 1.** Then y_{k+2p} = y_k for k >= t. The visited set is
  V' = {y_0, ..., y_{t+2p-1}}, with |V'| <= t + 2p <= 2K, a finite subtree. Build G from
  T[V'] plus fresh pendant leaves, as in the halting case.
- **Case B: g has infinite order.** Every element of Gamma of cyclically reduced length 0 or 1
  is trivial or conjugate to a generator, so it has order at most 2. Hence the translation
  length l of g in T is at least 2. Put m = 1 if l >= 3 and m = 2 if l = 2, and let
  N = <g^m>, acting on T by left multiplication. This action preserves colours. Every
  non-trivial element of N has translation length at least 3. Then:
  - N acts freely on vertices: h y = y forces h = 1.
  - There are no inversions or loops: h y = y a would force h = y a y^{-1}, an involution.
  - There are no double edges: y b = h y a with a != b would force h = y b a y^{-1}, which
    has translation length 2.

  So H = N \ T is a simple, d-regular, properly d-edge-coloured graph, and T -> H is a
  colour-preserving covering. H is infinite, because Gamma (d >= 3) contains a free group of
  rank 2, so N has infinite index. H is connected with fundamental group Z: one cycle with
  trees attached, which is planar. The agent's walk in H is the projection of (y_k), and it
  has period mp from time t on. So the visited set V' has
  |V'| <= t + mp <= t + 2p <= 2K. Build G from the induced subgraph H[V'] plus a fresh
  pendant leaf on each edge of H that leaves V'. There is at least one such leaf, since H is
  infinite and connected.

In all cases G is simple and planar, has maximum degree d, and has at most
|V'| + d|V'| - 2(|V'| - 1) = (d-1)|V'| + 2 <= 2(d-1)K + 2 nodes (H[V'] is connected, so it
has at least |V'| - 1 edges). Every visited node has degree d and colour-equal ports, so by
induction the agent behaves as in T (or H). It never visits the pendant leaves. Attaching a
path of n - |G| new nodes to an unvisited leaf gives exactly n nodes; the leaf's degree
becomes 2 <= d. ∎

### 4.3 Corollary 3 (the answer to the survey question)

Let A_n be agents that explore with stop all connected n-node graphs (or all graphs with at
most N nodes, with N known). Then:

- K(n) >= n, already on cycles (Theorem 1). Memory is at least ceil(log2 n) bits.
- Even perpetual exploration with n known needs K(n) >= (n-2)/(2(d-1)) states on simple
  planar graphs of maximum degree d, and K(n) >= n on planar multigraphs (Theorem 2).
- Together with the Reingold-based O(log n) upper bound, the memory complexity of
  exploration with stop when n (or a bound N) is known is **Theta(log n) bits**
  (Theta(log N)). The survey's "near" (a (log n)^eps gap) should read "tight".

### 4.4 Computational sanity check

A Python script (scratch only, not saved in the repository) ran 20,000 random agents
(K < 40, d in {3, 4, 5}, about 20% with a halting state). For each it:

- built the graph G of Section 4.2 explicitly, using reduced words in Gamma and N-orbit tests;
- checked that the port pairing is consistent, with no loops or multi-edges;
- checked |G| <= 2(d-1)K + 2;
- simulated the agent on G as a generic port-labelled graph and checked that it never
  reaches a pendant leaf.

All checks passed, covering Case A (10,130), Case B (8,561, including l = 2) and the halting
case (1,309). The bound |G| <= 2(d-1)K + 2 was attained in some instances. Planarity was
argued, not machine-checked (networkx was not available).

## 5. Side remark: trees with known n (variant `trees-stop`)

- Unbounded degree: in the Moore model the star K_{1,n-1} already forces n - 1 states
  ([Diks2004Tree] Prop 2.1, a model artifact).
- Bounded degree, n known: the upper bound is O(log n) (basic walk plus a step counter,
  [Diks2004Tree]). The Omega(log log log n) stop lower bound of [Diks2004Tree] does **not**
  obviously survive knowledge of n. Its proof plays a tree T against a larger T' that
  repeats principal subtrees of T up to K+1 times, so |T'| > |T|. Padding does not help,
  because on trees the agent's basic walk eventually reaches everything.
- So for bounded-degree trees with known n, I know of no lower bound beyond the trivial one.
  Knowledge of n might genuinely change the answer here; this is open and was not resolved.
  Theorem 1 does not apply because trees have leaves, which break homogeneity.

## 6. Caveats

- "Exploration" in [Fraigniaud2005Automaton] and [Fraigniaud2006Reduced] means traversing
  every edge. The results above are for visiting every node, which is stronger for the lower
  bound; padding converts an edge-trap into a node-trap.
- Theorem 1 uses only cycles and the Moore or Mealy model. Waiting moves or extra local
  sensing change constants only. Models with tokens or pebbles, or with node labels, are
  different. With one pebble the Omega(log n) bound still holds, by [Fraigniaud2006Reduced]
  Thm 5 (proof sketched).
- None of this is new mathematics. It is the observation that the existing arguments depend
  only on graph size (and, for stop, on the trivial counting lemma). Recommendation for the
  survey data, which I did not edit: in `known-n`, replace the omega((log n)^{1-eps}) lower
  bound by Omega(log n) (K(n) >= n). Cite [Fraigniaud2006Reduced] (Section 5 remark and
  Thm 5) and [Fraigniaud2005Automaton] (Thm 2 / Cor 3, with padding), and note that
  [Disser2019Pebbles] states Theta(log n) in its abstract. Change memory optimality to
  "tight" and close the open question.
