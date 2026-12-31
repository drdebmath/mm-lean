# Tree exploration with stop when n is known (variants `trees-stop`, `trees-return`, `known-n`)

**Question.** One deterministic robot explores an anonymous, port-labelled tree and must stop.
[Diks2004Tree] proved that Omega(log log log n) bits are necessary for robots that know nothing
about n. Their proof compares two trees of different sizes. What memory is needed if the robot
knows n, or an upper bound N on n? What about exploration with return?

**Answer in short.**

1. **Return: Theta(log n) bits, whatever the robot knows.** The lower bound of [Diks2004Tree]
   (Thm 4.1) holds for a robot built for one fixed, fully known tree. The upper bound is
   [Ambuhl2011Tree]. (Known.)
2. **Stop with a known upper bound N (the robot must explore every tree with at most N nodes),
   and also stop with nothing known: Omega(log log N) bits are necessary, already on trees of
   maximum degree 3.** More precisely, every robot with K states fails on some tree of maximum
   degree 3 with at most 2^{20K} nodes (Theorem 4). This improves the Omega(log log log n) bound
   of [Diks2004Tree] exponentially. The upper bound stays O(log N), so the gap for stop is now
   log log n versus log n. As far as the literature check shows, this result is new (Section 2).
3. **Stop with n known exactly** (a family of robots A_n, with A_n required to work only on
   n-node trees):
   - The number of states K(n) of A_n tends to infinity. For each K, only finitely many n admit
     a K-state robot (Theorem 5a).
   - Memory is at least (1 - o(1)) log log log n bits for infinitely many n. In fact, every
     window [a, a(2K+1)^{K^{8K}}] with a >= 3·2^{16K} contains an n with K(n) > K (Theorem 5b).
   - Whether Omega(log log n), or any explicit unbounded bound, holds for **every** large n is
     still open.
4. Knowing an upper bound N = O(n), meaning the robot must handle n in [N/c, N] for a constant
   c, gives nothing beyond item 3.

**Confidence.**
- Item 1: certain (it is in the literature).
- Items 2 and 3: high, about 90%. The proofs are self-contained and elementary but long, and a
  randomised computer check of the central construction passed (Section 5). The main risk is an
  overlooked geometric case in Lemma 3, so an independent check is advisable before the bound
  goes into the survey as new.

---

## 1. Model

This is the model of [Diks2004Tree].

**Trees and ports.**
- Trees are finite, unlabelled and undirected.
- At a node of degree d, the ports are 1..d (below 0..d-1). There is no relation between the two
  port numbers of an edge.

**Robot.** A robot with K states has:
- an initial state s0 and a set of final states;
- an output map lambda: the state determines the exit port. On a node of degree d it uses port
  lambda(s) mod d, and at the start node it uses port 0. Any other convention for invalid ports
  works equally well.
- a transition map: after moving, the robot reads (entry port, degree of the new node) and
  updates its state.

It stops when it enters a final state. Memory is ceil(log2 K) bits.

**Tasks.**
- *Exploration with stop:* from every start node, the robot visits every node (equivalently,
  traverses every edge of the tree) and then stops.
- *Exploration with return:* in addition, it stops at the start node.

**Knowledge.**
- (a) Nothing.
- (b) An upper bound N: the robot B_N must explore every tree with at most N nodes.
- (c) n exactly: A_n must explore every tree with exactly n nodes.
- (d) N = Theta(n): the robot must explore every tree whose size lies in [N/c, N].

Lower bounds for (c) imply lower bounds for (d). Lower bounds for (b) imply lower bounds for (a).
The hard-wired knowledge is part of the robot, so "memory" means log2 of its number of states.

**Graph class.** Unless stated otherwise, trees of maximum degree 3. For maximum degree Delta,
ceil(log2 Delta) bits are needed trivially ([Diks2004Tree] Prop. 2.1). On the star K_{1,n-1}
this already gives log2(n-1) bits even when n is known, which is a model artefact.

## 2. Literature

Sources:
- Local PDFs: Diks2004Tree, Fraigniaud2005Automaton, Fraigniaud2006Reduced, Disser2019Pebbles,
  Bojko2022Dual, Cohen2008Label, Ilcinkas2008Ports, Chand2025Trees.
- The Ilcinkas PhD thesis (2006) and HDR (2019).
- Fraigniaud-Ilcinkas-Pelc DAM 2008; Fraigniaud-Pelc TALG 2013; Kranakis's Encyclopedia of
  Algorithms entry (2008); Engelfriet-Hoogeboom LMCS 2007; Martynova-Okhotin 2020.
- All 186 OpenAlex forward citations of [Diks2004Tree] and of [Ambuhl2011Tree] (titles scanned,
  plausible abstracts read), the Semantic Scholar citation lists, and targeted arXiv and web
  searches for 2015-2026.

| Paper | Model | Result | Answers or implies the question? |
|---|---|---|---|
| Diks, Fraigniaud, Kranakis, Pelc, SODA 2002 / J. Algorithms 51 (2004) [Diks2004Tree] | as above | Stop: Omega(log log log n), trees of max degree 3, n unknown. A K-state robot fails on a tree of size 2^{(4K)^{4K}} (Thm 3.1, 3.2). Known bound N: O(log N). Return: Omega(log n) for a fixed known tree (Thm 4.1); O(log^2 n). Open (Sec. 5): can stop use less memory than return? | (b): implies Omega(log log log N), since the failing tree has bounded size. (c): no, because the failing tree T' is larger than the tree T on which the robot must succeed. Return: yes, for any knowledge. |
| Ambühl, Gasieniec, Pelc, Radzik, Zhang, SODA 2007 / TALG 7(2) 2011 [Ambuhl2011Tree] | as above | Return in O(log n) | Upper bound only (abstract read; body not accessible) |
| Fraigniaud, Ilcinkas, Peer, Pelc, Peleg, TCS 345 (2005) [Fraigniaud2005Automaton] | general graphs, perpetual | Traps with K+1 nodes. The proof uses the periodic state sequence on the edge-coloured regular tree and free reduction of the period word. | Same tool as our Lemma 2, used for graph traps, not for trees with stop |
| Fraigniaud, Ilcinkas, Rajsbaum, Tixeuil, SIROCCO 2005 / LNCS 2006 [Fraigniaud2006Reduced] | graphs | Traps of size O(qK); terminating exploration with a pebble needs Omega(log n) | No (graphs) |
| Ilcinkas, PhD thesis 2006, Sec. 1.3.4; HDR 2019 | survey | Restates Diks's bounds | No improvement |
| Fraigniaud, Ilcinkas, Pelc, DAM 2008; Cohen et al., TALG 2008; Kranakis, Encycl. Alg. 2008 | | Restate "stop: Omega(log log log n); n <= N: O(log N)" | Confirms the bound was current in 2008 |
| Disser, Hackfeld, Klimm, JACM 2019 [Disser2019Pebbles], Sec. 1.2 | | Restates "terminate: Omega(log log log n)" | Still open in 2019 |
| Bojko, Gotfryd, Kowalski, Pająk, arXiv 2112.13449 / MFCS 2022 [Bojko2022Dual] | dual memory (node memory) | Intro: stop "still a superconstant Omega(log log log n)" | Still open in 2022 |
| Fraigniaud, Pelc, SPAA 2010 / TALG 2013 | rendezvous in trees | Theta(log l + log log n) with simultaneous start | Related technique only |
| Engelfriet-Hoogeboom LMCS 2007; Muscholl-Samuelides-Segoufin IPL 2006; Kunc-Okhotin, Martynova-Okhotin 2020 (tree- and graph-walking automata) | rooted or ranked trees, or a marked initial node | Halting and searchable automata | No: rooted trees are trivially searchable; no state counts for unrooted trees |
| Gasieniec, Radzik, WG 2008 survey | | | Full text not accessed |

**Verdict.**
- No paper found improves Omega(log log log n) for stop, or treats trees with n known exactly.
  Confidence about 85% that Theorem 4 (Omega(log log n)) is new.
- The ingredients of the new proof are in print: symmetric 3-coloured trees and the
  "state at the end of an internal path depends only on the state at its start" property from
  [Diks2004Tree], and periodic state sequences and free reduction in Z2*Z2*Z2 from
  [Fraigniaud2005Automaton]. The new part is to use the escape structure (an axis of a
  hyperbolic element) instead of a pigeonhole over all (3K)^{3K} "distance functions" f_x. This
  turns the doubly exponential tree size of Diks et al. into 2^{O(K)}. It is combined with an
  unfolding into a tree that is finite in the relevant part.

**Not accessed:** the full text of [Ambuhl2011Tree] (only the abstract) and the Gasieniec-Radzik
WG 2008 survey. Google Scholar was not queried directly; OpenAlex and Semantic Scholar were used
for forward citations.

## 3. Method

The argument of [Diks2004Tree] has three steps:
1. On a "proper" tree (internal degree 3, symmetric port labels), the robot's behaviour between
   two visits to leaves depends only on its state and on distances.
2. Pumping lengths a < b with f_a = f_b are found by pigeonhole over the (3K)^{3K} possible
   functions f_x. This step costs a doubly exponential size.
3. A tree T' is built by unfolding the run on a tree T, giving every visit to a principal subtree
   a fresh copy.

We replace step 2 by an exact description of an internal walk.
- While the robot sees only degree-3 nodes, its state sequence is autonomous. It becomes
  periodic within K steps.
- So the walk is either confined to a ball of radius 2K, or it travels along the axis of a
  hyperbolic element G of Gamma = Z2*Z2*Z2. Its translation length l <= K divides
  Lambda_K = lcm(1..K).
- Inserting D/l periods (with D a multiple of Lambda_K) moves the end of every long walk by
  exactly D along its axis and changes nothing else. Since D = O(K + Lambda_K), the start tree T
  only needs depth H = 16K, so |T| = 2^{O(K)}.
- The unfolded tree is described inside Gamma. A small invariant shows that the copies never
  collide. The tree T'' on which the robot fails is just the visited set plus its neighbours,
  padded.

For (c), knowing n exactly, no single pair of trees of equal size is produced. Instead, every
K-state robot that is correct for one size n >= 3·2^{16K} is incorrect for all sizes
>= (2K+1)n. Counting the K-state robots then gives Theorem 5.

## 4. Results and proofs

### 4.0 Known facts (for completeness)

**Fact 1 (return).** For every tree T with n nodes, a robot that explores T with return from
every start node has at least n states ([Diks2004Tree] Thm 4.1). The robot may be built for T,
so knowing n or even T does not help. With [Ambuhl2011Tree], return costs Theta(log n) bits in
every knowledge model.

**Fact 2.** With a known bound N, stop costs O(log N) bits: run the basic walk (leave by entry
port + 1) and stop after 2(N-1) steps ([Diks2004Tree] Sec. 2).

### 4.1 Setting for the lower bounds

**Gamma.** Let Gamma = <a_0, a_1, a_2 | a_i^2 = 1>. Its Cayley graph (also called Gamma) is the
3-regular tree, where edge {y, y a_c} has colour c.
- Left multiplications are exactly the colour-preserving automorphisms, and they act freely on
  vertices.
- A non-trivial g is either an involution (it fixes an edge, and g^2 = 1) or hyperbolic, with an
  axis A_g along which it translates by l(g).
- l(g) equals the cyclically reduced length of g. Elements of cyclically reduced length 1 are
  involutions, so l(g) >= 2 for hyperbolic g.
- For every vertex y, d(y, g y) = l(g) + 2 d(y, A_g).
- The colour sequence along A_g is periodic with period l(g).

**Coloured trees and terminals.** Call a tree *coloured* if it has maximum degree 3 and every
edge whose endpoints both have degree 3 carries the same port number at both ends (its colour).
Nodes of degree 3 are *internal*; the others are *terminals*.

**Deep trees.** A coloured tree T is H-deep if it has a node v (the centre) such that every node
at distance < H from v is internal. Its three *principal subtrees* T_0, T_1, T_2 are the
components of T - v. Embed T in Gamma by sending v to the identity e and each node to the colour
word of its path from v. Edges at terminals get the colour of their internal end; the second edge
of a degree-2 terminal gets any other colour. Let r_j be the root of T_j, let d_j be the colour of
the edge v r_j, and let beta_j be the half-tree of Gamma beyond the edge (v, r_j). Then
T ∩ beta_j = T_j.

**Lemma 0 (sizes).** For every H and every n >= 3·2^H - 2 there is an H-deep coloured tree with
exactly n nodes.
- Start with the ball of radius H in Gamma; its leaves are at depth H.
- Repeatedly give a leaf two leaf children, adding 2 nodes each time.
- For odd n, as the last step, give one leaf a single leaf child instead. This creates one
  terminal of degree 2, at depth >= H. Its child is a leaf, so no colour constraint arises.

### 4.2 Internal walks

Let the robot be at an internal node of a coloured tree in state s, just after processing its
input. It leaves by colour c = lambda(s) mod 3. If it arrives at an internal node, its input is
(c, 3), so its new state is F(s) = delta(s, (c, 3)), which is independent of the tree. As long as
only internal nodes are met, the states are F^i(sigma) and the positions are
Z_{i+1} = Z_i a_{c_i}, where c_i = lambda(F^i(sigma)) mod 3.

**Lemma 2 (escape lemma).** Let sigma be a state that is reached at an internal node Z_0, and let
(Z_i) be the walk above in Gamma. Exactly one of the following holds.

- (H) A final state occurs among F^i(sigma) at some i <= K - 1. Then the walk stops within
  distance K - 1 of Z_0.
- (B) Otherwise there are t, p with t + p <= K and F^{t+p}(sigma) = F^t(sigma). Let
  G = Z_t w Z_t^{-1}, where w = c_t ... c_{t+p-1}. Then Z_{s+p} = G Z_s for all s >= t. In this
  case either:
  - **(bounded)** G^2 = 1, and all Z_i lie within distance 2K of Z_0; or
  - **(escaping)** G is hyperbolic with translation length 2 <= l <= p <= K, and for all
    s >= t:
    - (i) d(Z_s, A_G) <= 3K/2;
    - (ii) with zeta the coordinate along A_G, increasing in the direction of translation, and
      pi the nearest-point projection, zeta(pi Z_{s'}) >= zeta(pi Z_s) - 2K whenever
      s' >= s >= t;
    - (iii) zeta(pi Z_{t+qp+r}) lies in (zeta(pi Z_t) + q l - p, zeta(pi Z_t) + q l + p)
      for 0 <= r < p.

*Proof.*
- The sequence F^i(sigma) takes at most K values. Either a final state appears before the first
  repetition, at index <= K - 1 (case H), or the sequence is periodic from t on with period p,
  t + p <= K, and contains no final state.
- Write Z_{t+p+i} = Z_t w (c_t ... c_{t+i-1}) = G Z_{t+i}.
- If G^2 = 1, then Z_{s+2p} = Z_s, so the walk is {Z_0, ..., Z_{t+2p-1}}, within t + 2p - 1 <= 2K
  of Z_0.
- Otherwise G is hyperbolic.
  - l <= d(Z_t, G Z_t) <= p, and d(Z_t, A_G) = (d(Z_t, G Z_t) - l)/2 <= p/2.
  - Hence d(Z_{t+r}, A_G) <= p/2 + r < 3p/2, and G preserves distance to its axis. This gives (i).
  - pi commutes with G, and zeta(G x) = zeta(x) + l on the axis. The projection is 1-Lipschitz,
    so |zeta(pi Z_{t+r}) - zeta(pi Z_t)| <= r < p. This gives (iii), and (ii) follows. ∎

**Consequences in an H-deep tree, with H = 16K.** Fix a robot with K states that halts when
started at a leaf w_0 in T_{j_0} of an H-deep tree T. Its run has finitely many steps, fewer than
K|T|, since no (node, state) pair repeats. The run splits into *excursions* between consecutive
visits to terminals; the final excursion may end by halting. An excursion from a terminal in T_j
to a terminal in T_{j'} with j' ≠ j is a *long trip*. Its internal part passes through v. Let
L_1, ..., L_r be the long trips.

- **(C1) r <= K.** Every long trip passes through v. If v is ever visited twice in the same
  state, the run is periodic and never halts.
- **(C2) Long trips are escaping, and their axes pass through v.** Terminals of different
  principal subtrees are at distance >= 2H > 2K + 2, so a long trip is neither of type (H) nor
  (bounded).
  - Let it start at w in T_j, with first internal node Z_0, and end at u in T_{j'} at time tau.
  - pi(Z_t) is within K + 1 + 3K/2 of w, and pi(u) is within 3K/2 of u. Both are at distance
    >= H - 3K from v, in beta_j and beta_{j'} respectively.
  - So the axis A passes through r_j, v and r_{j'}. By (ii) its orientation goes from beta_j to
    beta_{j'}, and zeta(pi Z_t) <= zeta(v) - H + 3K and zeta(pi u) >= zeta(v) + H - 3K/2.
- **(C3) Short trips stay near their subtree.** Let S_k be the part of the run between L_k and
  L_{k+1}. S_0 is before L_1 and S_r is after L_r, ending with the halt. During S_k all terminals
  visited lie in T_{j_k}. Claim: every node visited during S_k lies in T_{j_k} ∪ B(v, 8K).
  - Excursions of type (H) or (bounded) stay within 2K + 1 of their start terminal. So does an
    escaping excursion that ends (at z') before time t, since then every position is within
    t + 1 <= K + 1 of z.
  - For an escaping excursion from z to z' (both in T_{j_k}) that ends at time tau > t, let
    a = pi(Z_t) and b = pi(z').
    Both are within R_0 = 5K/2 + 1 of T_{j_k}, so both lie in beta_{j_k} ∪ B(v, R_0).
  - The geodesic [a, b] lies in beta_{j_k} ∪ B(v, R_0), because half-trees and balls are convex.
  - By (i) and (ii), every position is within 3K/2 of an axis point that is within 2K of [a, b].
  - Hence every position is in beta_{j_k} ∪ B(v, R_0 + 7K/2) ⊆ beta_{j_k} ∪ B(v, 8K).
  - Positions are nodes of T, and T ∩ beta_{j_k} = T_{j_k}. Also B(v, 8K) consists of internal
    nodes, since 8K < H.

### 4.3 The unfolding lemma

Let Lambda_K = lcm(1, ..., K) <= 3^K, and let D be the least multiple of Lambda_K that is
>= 16K. So D <= 16K + 3^K.

**Lemma 3 (unfolding).** Let R be a robot with K states. Let T be a 16K-deep coloured tree, and
let w_0 be a leaf of T. If R, started at w_0, halts, then for every
N' >= 2K|T| + K^2 D + 4 there is a tree with exactly N' nodes and maximum degree 3 on which R,
started at a leaf, halts without visiting all nodes.

*Proof.* Use the notation of 4.2: H = 16K, long trips L_1..L_r, short trips S_0..S_r, and
subtree indices j_0, ..., j_r. Long trip L_{k+1} goes from w_{k+1} in T_{j_k} to u_{k+1} in
T_{j_{k+1}}. Let G_{k+1}, l_{k+1}, p_{k+1}, t_{k+1}, tau_{k+1} be its data from Lemma 2, in the
coordinates of T. Let m_{k+1} = D / l_{k+1}.

*Blocks.* Put gamma_0 = e and gamma_{k+1} = gamma_k G_{k+1}^{m_{k+1}}. Block k consists of:
- its *centre* c_k = gamma_k(v);
- its *plug* gamma_k(T_{j_k}), a copy of T_{j_k} with T's port numbers;
- its *plug branch* B_k = gamma_k(beta_{j_k}).

The plug hangs at c_k in direction d_{j_k}. The *corridor* N_{k+1} is the geodesic
[c_k, c_{k+1}]. It is the segment of the axis gamma_k A_{G_{k+1}} of length m_{k+1} l_{k+1} = D.
By (C2) it leaves c_k by colour d_{j_{k+1}} and enters c_{k+1} by colour d_{j_k}.

*T' (infinite).* Start from Gamma. For each block, replace the plug branch by the plug. All other
nodes are Gamma nodes with port = colour; they are internal. This is well defined if the
following holds.

**Consistency (★).**
- Blocks with the same centre have the same plug.
- No centre lies in another block's plug branch.
- No corridor meets a plug branch.

Then the plug branches are pairwise disjoint, since two distinct intersecting half-trees either
are nested (then one contains the other's base centre) or cover Gamma together (then each
contains the other's centre). So T' is a tree of maximum degree 3. Its
terminals are exactly the copies of terminals of T inside plugs, and they are at distance >= H
from their centre.

*Proof of (★).* Let S_k be the union of the centres and corridors created up to step k (it is
connected). We show by induction on k the following invariants:
- (I1) distinct centres are at distance >= D - 4K;
- (I2) a corridor and a centre that is not one of its endpoints are at distance >= D - 6K;
- (I3) every corridor leaves each of its endpoints in a non-plug direction, and corridors do not
  meet plug branches;
- (I4) blocks with the same centre coincide.

Step k → k+1. Let A' be the axis of the new long trip, translated into T' coordinates. It passes
through c_k, coming from the plug direction d_{j_k} and leaving in direction d_{j_{k+1}}, which
is not d_{j_k}. Let rho be the ray of A' from c_k in that direction. Its colour sequence is
periodic with period l' <= K. Every corridor Q incident to c_k is a segment of length D of a
periodic geodesic ray rho_Q from c_k, with period <= K.

- **Exact return.** Suppose rho and some rho_Q agree on their first 2K edges. Fine-Wilf says a
  word with periods l, l' and length >= l + l' - gcd(l, l') has period gcd(l, l'); since
  2K >= l + l', it follows that rho = rho_Q. Then c_{k+1}, the point of rho at distance D, is the
  other endpoint c_Q of Q.
  - gamma_{k+1} maps v to c_Q and is colour-preserving, so it equals the isometry of the
    existing block at c_Q (free action).
  - The plug directions also agree. If Q was created by a trip L_{i+1} from c_k to c_Q, then the
    first edge of rho is the first edge of Q, so d_{j_{k+1}} = d_{j_{i+1}}, which is the plug
    colour at c_Q (corridors leave their start in the direction of the target plug). If Q was created by a trip from c_Q to
    c_k, it left c_Q by colour d_{j_k} and arrived at c_k by colour d_Q. Then
    d_{j_{k+1}} = d_Q, because rho leaves c_k along Q, so j_{k+1} = j_Q.
  - So the new block equals the existing block at c_Q. Nothing new is created, and the
    invariants persist.
- **Fresh block.** Otherwise rho shares fewer than 2K edges with every corridor incident to c_k.
  - By (I1) and (I2), every point of S_k within distance 2K of c_k lies on a corridor incident to
    c_k (since D - 6K > 2K and D - 4K > 2K).
  - Let x be the last point of the new corridor N_{k+1} = [c_k, c_{k+1}] that lies in S_k (S_k is
    a subtree, hence convex, so [c_k, x] ⊆ S_k and N_{k+1} beyond x avoids S_k). Then
    d(c_k, x) < 2K. Indeed, otherwise the point y of N_{k+1} at distance 2K from c_k lies in S_k,
    hence on a corridor Q incident to c_k; Q is a geodesic from c_k, so it contains [c_k, y], and
    rho, rho_Q share 2K edges, which is the exact-return case.
  - N_{k+1} avoids all plug branches. The segment [c_k, x] lies in S_k, which meets no plug
    branch (I3). A plug branch B_b can be entered from outside only through its edge (c_b, r_b),
    and c_b ∈ S_k. The only point of S_k on [x, c_{k+1}] is x, so entering B_b would need x = c_b
    with the next edge the plug edge. By (I1) the only centre within 2K of c_k is c_k, so x = c_b
    forces x = c_k, and at c_k the corridor uses colour d_{j_{k+1}}, not the plug colour
    d_{j_k}.
  - The new centre c_{k+1} is at distance >= D - 2K from S_k, which gives (I1) and (I2) for
    c_{k+1}.
  - For an old centre c_i ≠ c_k: d(c_i, N_{k+1}) >= min(d(c_i, [c_k, x]), d(c_i, x))
    >= d(c_i, c_k) - 2K >= D - 6K. This gives (I2) for N_{k+1}.
  - The new plug branch B_{k+1} lies beyond c_{k+1} in direction d_{j_{k+1}}. N_{k+1} enters
    c_{k+1} by colour d_{j_k}, which is not d_{j_{k+1}}, and c_{k+1} is an endpoint of S_{k+1}
    reached only through N_{k+1}. So B_{k+1} contains no centre and meets no corridor (I3). ∎

*Internal neighbourhood.* Every node of T' within distance 8K of S_r (all centres and corridors)
is internal.
- A node in a plug branch B_b within 8K of S_r is within 8K of c_b, because S_r ∩ B_b is empty
  and B_b is attached only at c_b.
- Plug nodes within distance H - 1 of their centre are internal.

*The run on T' reproduces the run on T.* By induction on k, R in T' reaches gamma_k of the
position where S_k starts in T, at the corresponding time, in the same state. Here "corresponding
time" means the T-time plus the sum of m_i p_i over earlier long trips.

- **Short trips.** During S_k, R in T visits only T_{j_k} ∪ B(v, 8K) (C3). In T' the copy
  gamma_k(T_{j_k} ∪ B(v, 8K)) consists of the plug and nodes within 8K of c_k. These are internal
  by the previous paragraph, and they are internal in T because 8K < H. Ports agree, so R in T'
  repeats S_k exactly, including a halt at the end of S_r.
- **Long trips.** Let L = L_{k+1}. Write G, m, p, t, tau for its data, Z_s for its autonomous walk
  in T coordinates, continued past tau in Gamma, and zeta for the coordinate on its axis A. In T',
  R follows gamma_k Z_s as long as it meets only internal nodes. We show that the first terminal
  it meets is gamma_k Z_{tau+mp} = gamma_{k+1} u_{k+1}. Since Z_{s+mp} = G^m Z_s for s >= t,
  gamma_k G^m = gamma_{k+1}, and u_{k+1} = Z_tau, this equals gamma_{k+1}(u_{k+1}).

  Take 1 <= s < tau + mp, and z = gamma_k Z_s. The axis gamma_k A passes through c_k and
  c_{k+1}; "behind c_k" and "beyond c_{k+1}" below refer to the position of pi(z) on it
  (equivalently, of pi(Z_s) relative to v and G^m v on A). Positions with s < t are within K + 1 of w_{k+1},
  deep inside the plug of block k, and coincide with T's positions there. For s >= t, z is within
  3K/2 of the axis gamma_k A. Consider where its projection falls.
  - **Projection behind c_k.** Then z is in B_k and Z_s is in beta_{j_k}. By (ii) and (C2), for
    s >= tau we have zeta(pi Z_s) >= zeta(v) + H - 3K/2 - 2K, which is > zeta(v). So s < tau, and
    z = gamma_k Y_s, where Y_s is T's internal position at that time. Hence z is internal in T'.
  - **Projection beyond c_{k+1}.** Then Z_s is in G^m beta_{j_{k+1}}. Points of that half-tree
    within 3K/2 of A project to zeta >= zeta(G^m r_{j_{k+1}}) = zeta(v) + ml + 1. For s < t + mp,
    write s = t + qp + r with q <= m - 1. Then (iii) and (C2) give
    zeta(pi Z_s) < zeta(pi Z_t) + (m-1) l + p <= zeta(v) - H + 4K + ml < zeta(v) + ml.
    So s >= t + mp, and z = gamma_{k+1} Z_{s-mp} with s - mp < tau. That is the copy in plug k+1
    of an internal position of T.
  - **Projection on the corridor N_{k+1}.** Then z is within 3K/2 of S_r, hence internal.

  So R meets only internal nodes, with inputs (c, 3), until time tau + mp. It then arrives at the
  terminal gamma_{k+1}(u_{k+1}), with the same entry port and degree as at u_{k+1}. Its previous
  state F^{tau-1+mp}(sigma) = F^{tau-1}(sigma) (since tau - 1 >= t), so it enters the same state
  as in T.

*Truncation and padding.* R halts in T' after
steps(T) + sum_k m_k p_k <= K|T| + K · (D/2) · K steps, using m_k p_k = D p_k / l_k <= DK/2 and
r <= K. Let V' be the visited set. Then |V'| <= K|T| + K^2 D/2 + 1.
- Let T'' be the subtree of T' induced by V' and its neighbours. Since T' is infinite and V' is
  finite, there is at least one unvisited neighbour.
- T' has maximum degree 3 and V' is connected, so V' has at most |V'| + 2 outside neighbours, and
  |T''| <= 2|V'| + 2 <= 2K|T| + K^2 D + 4.
- R behaves on T'' exactly as on T', because visited nodes keep their degree and ports. So it
  halts without visiting the outside neighbours.
- Attaching a path of N' - |T''| new nodes to one unvisited leaf of T'' gives exactly N' nodes and
  keeps the maximum degree <= 3. ∎

### 4.4 Consequences

**Theorem 4 (stop, nothing known or a known upper bound).** Every robot with K states fails to
explore with stop some tree of maximum degree 3 with at most
N_K = 6K·2^{16K} + K^2(16K + 3^K) + 4 <= 2^{20K} nodes. Consequences:
- A robot that knows an upper bound N and explores every tree with at most N nodes needs
  K > (log2 N)/20 states, that is, at least log2 log2 N - 4.33 bits.
- A robot that knows nothing needs Omega(log log n) bits to explore all n-node trees of maximum
  degree 3.

*Proof.* Let T_0 be the ball of radius 16K in Gamma. It is 16K-deep, with |T_0| = 3·2^{16K} - 2.
- If R does not halt from some leaf of T_0, it fails on T_0.
- Otherwise Lemma 3 gives a failing tree with exactly 2K|T_0| + K^2 D + 4 <= N_K nodes. ∎

This answers, for maximum degree 3, half of the gap in the open question of [Diks2004Tree]
("Omega(log log log n) vs O(log n)"). The new gap is Omega(log log n) versus O(log n).

**Theorem 5 (stop, n known exactly).** Let A_n be a robot with K(n) states that explores with
stop every n-node tree of maximum degree 3.

- (a) Fix K, and let R be any robot with at most K states. The set of sizes n >= n_0(K) = 3·2^{16K}
  for which R works is contained in one interval [m, (2K+1)m). In particular, for each K only
  finitely many n have K(n) <= K, so K(n) → ∞.
- (b) For every K and every a >= n_0(K), some n in [a, a(2K+1)^{M(K)}] has K(n) > K. Here
  M(K) <= K^{8K} (for K >= 6) bounds the number of robots with at most K states. Hence
  log2 K(n) >= log2 log2 log2 n - log2 log2 log2 log2 n - O(1) for infinitely many n.

*Proof.*
- (a) Suppose R works for some n >= n_0(K). By Lemma 0 there is a 16K-deep tree T_n with n nodes,
  and R halts on it from a leaf. By Lemma 3, R fails at every size
  >= 2Kn + K^2 D + 4 <= (2K+1)n, using n >= K^2 D + 4. Taking m to be the least such n proves
  the claim. Finitely many robots with at most K states each serve finitely many sizes.
- (b) M(K) intervals of ratio 2K+1 cannot cover [a, a(2K+1)^{M(K)}].
  - For the count: s0 has K choices, the final set 2^K, lambda 3^K, and delta K^{6K} (6 inputs
    (i, d) with i < d <= 3). So M(K) <= K^{8K}.
  - Take a = n_0(K). This gives n with K(n) > K and log2 n <= 16K + 2 + K^{8K} log2(2K+1)
    <= K^{9K} (for K >= 6), so K log2 K >= (log2 log2 n)/9. These n tend to infinity with K. ∎

*Remarks.*
1. **Upper bound N = Theta(n).** Lemma 3 only shows that a K-state robot cannot serve two sizes
   whose ratio is above 2K+1. A robot for [N/c, N] therefore needs only K > (c-1)/2 states from
   this argument. So knowing n up to a constant factor is covered only by Theorem 5.
2. **A structural consequence for exact n.** Suppose A_n has K states with
   2K·(3·2^{16K}) + K^2 D + 4 <= n, roughly K <= (log2 n)/17. By Lemma 3, A_n must not halt from
   any leaf of any 16K-deep tree with at most (n - K^2 D - 4)/(2K) nodes. If it ran forever on
   such a tree without visiting some node, enlarging that tree at an unvisited place to n nodes
   would make A_n fail. So A_n must perpetually explore all small deep trees, yet halt on all
   n-node trees. We could not turn this into a contradiction. That is exactly what an
   Omega(log log n) bound for every n would need.
3. **The improvement over [Diks2004Tree].** Two changes explain it.
   - Diks et al. needed lengths a < b with f_a = f_b. Their pigeonhole over (3K)^{3K} functions
     forced a = K^{O(K)} and a tree of size 2^a.
   - Lemma 2 shows that every long internal walk is periodic along an axis after at most K
     steps. So any depth H = O(K) works, and an insertion of D = O(K + 3^K) is exact. The
     insertion contributes only additively to the size.
   - We also truncate to "visited set plus neighbours" instead of attaching complete binary
     trees.

### 4.5 Summary table (maximum degree 3)

| Knowledge | Stop: lower bound | Stop: upper bound | Return |
|---|---|---|---|
| nothing | **Omega(log log n)** (Thm 4; was Omega(log log log n)) | O(log n) [Ambuhl2011Tree] | Theta(log n) |
| upper bound N (all n <= N) | **Omega(log log N)** (Thm 4) | O(log N) [Diks2004Tree] | Theta(log N) for N = n |
| n exactly | **omega(1) for all n; (1-o(1)) log log log n infinitely often** (Thm 5) | O(log n) | Theta(log n) (Fact 1) |
| N with N/c <= n <= N | same as n exactly | O(log N) | Theta(log n) |

## 5. Computer checks

The code is `search/trees/unfold.py`. It works in Gamma, with reduced words over {0,1,2}. For a
robot R and a deep tree T that is given implicitly (centre = identity), it:
1. runs R from a leaf;
2. finds the long trips;
3. computes each G, l, p from the autonomous state sequence;
4. builds the block isometries gamma_{k+1} = gamma_k G^{D/l};
5. asserts consistency (★): equal centres have equal plugs, and no centre lies in another plug
   branch;
6. builds T' implicitly and simulates R on it;
7. asserts that R halts in T' after exactly steps(T) + sum m_k p_k steps, in the same final
   state, and that |V'| <= K·steps(T) + K^2 D + 1.

The runs:

- `python unfold.py 40000 2`: random robots with 3-8 states. H = 16K or H = 8K + 2. The trees are
  the ball, or deep trees with random extra growth of up to 4 levels. Start leaves are partly
  chosen adaptively so that the first excursion heads for the centre. D is the least multiple of
  lcm(1..K) that is >= 16K. Result: 13,129 halting instances, all checks passed; 433 had
  >= 1 long trip and 102 had 2 long trips. Those with 2 long trips were exact returns, so at most
  2 blocks.
- `python unfold.py 60 6 counter`: basic-walk robots that count occurrences of a random input
  pattern and halt at the c-th occurrence (c up to 3000, so K up to about 45,000 states). The
  trees have depth 8-11 with up to 3 random extra levels. D is a multiple of the observed
  translation lengths, >= 48. Result: 13 halting instances, all passed, with up to 13 long trips
  and 14 distinct blocks. These instances are outside the hypothesis H >= 16K, so they test the
  geometry with the actual t, p of the instance rather than the worst-case margins. One instance
  was skipped because a final state occurred in the autonomous phase of a long trip; this cannot
  happen when H >= 16K.

No assertion ever failed. The check does not test the bounds as functions of K (Lemma 3's
constants are proved, not searched). It also does not test exhaustively.

No exhaustive minimum-state search for small n was run. For sizes that a search could handle
(n <= 10 or so), the minimum state counts are dominated by the trivial lower bound for degree 3
and by edge effects, and they say nothing about the asymptotics.

## 6. Caveats

- **Model.**
  - The results are for trees of maximum degree 3 with adversarial port labels; the colouring
    must be symmetric on internal edges. Allowing larger degree only makes the lower bounds
    easier.
  - The robot is a Moore machine with input (entry port, degree), as in [Diks2004Tree]. Mealy
    robots (exit port chosen from state and input) need only cosmetic changes. Treat (state,
    last input) as the state; the bounds change by constant factors in K.
- **Start node.** The failing runs start at a leaf. "Exploration with stop from every start node"
  is required, so this is enough.
- **Exact n.** Theorem 5 gives K(n) → ∞ with no explicit rate for every n, and an explicit rate
  only for infinitely many n (in every window of the stated length). A robot designed for one
  special huge n with few states is not excluded by these arguments.
- **Size of the proof.**
  - Lemma 3 is the critical step. Its two delicate points are the global consistency (★), with
    exact returns to earlier blocks via Fine-Wilf, and the projection argument for long trips.
  - Both were checked by the randomised simulation on instances with up to 14 blocks.
  - An independent reading of Section 4.3 is advised before the survey reports Omega(log log n)
    as new.

## 7. What remains open

1. **Stop, nothing known or bound N:** close Omega(log log n) versus O(log n). Is stop easier than
   return (the question of [Diks2004Tree])? An o(log n) stop algorithm would have to exploit
   global structure without counting nodes. Our lower-bound trees have size 2^{Theta(K)} for
   K-state robots, which cannot give more than Omega(log log n).
2. **Stop, n known exactly:** is there an explicit unbounded lower bound for **every** large n,
   for example Omega(log log n)? This needs a single-size fooling argument. By Remark 2, a
   K-state A_n with K <= (log2 n)/17 must perpetually explore every small deep tree yet stop on
   every n-node tree. Turning this into a contradiction is the missing step. Conversely, can
   knowing n exactly help for special n?
   - **Progress** (`proof/trees-known-n-every-n.md`): the "single-size" machinery is now precise.
     The padding lemma (a run that misses a node of a tree fails at every size at least as large,
     because the unvisited part of a tree contains a leaf that can be padded) and the
     completeness lemma (a robot correct at size `n` visits every node of every smaller tree, and
     either stops after exploring it completely or never stops) give, **under the hypothesis that
     the robot halts somewhere on a small deep tree**, the bound `K(n) > (log2 n)/20 - 1` for
     *every* large `n`, that is `Omega(log log n)` bits for every `n` and not only for infinitely
     many. Without that hypothesis the question stays open, and the remaining gap is one sentence:
     a robot correct at size `n >= N_K` must never stop on any `16K`-deep tree with at most
     `s_0 = floor((n - K^2 D - 4)/(2K))` nodes, and must stop on every `n`-node tree. The same
     report gives two negative results that save the next worker time: the naive upward closure
     ("correct at `n` implies correct at `n-1`") is **false** (an explicit 5-state robot is
     correct at size 3 and never halts on the 2-node edge), and the natural "corridor trap" does
     not work either.
3. **Survey data (not edited).**
   - `trees-stop`: lower bound Omega(log log n) (Theorem 4), with the precondition "maximum
     degree 3, n unknown, or a bound N known with all n <= N to be explored". The note on a
     known bound N could read: memory Theta?: O(log N) vs Omega(log log N).
   - New remark for known exact n: K(n) → ∞, and (1-o(1)) log log log n bits infinitely often.
   - `trees-return`: unchanged; Theta(log n) for every kind of knowledge.
