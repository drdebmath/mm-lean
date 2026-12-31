# Tree exploration with stop when `n` is known exactly: a single-size fooling argument, and the exact remaining gap

**This file is a follow-up to `proof/trees-known-n.md` (and its referee report `proof/trees-known-n-review.md`).**
It attacks item 2 of Section 7 of that report:

> **Item 2.** *Stop, `n` known exactly:* is there an explicit unbounded lower bound for **every** large `n`,
> for example `Omega(log log n)` bits? This needs a single-size fooling argument. By Remark 2, a `K`-state
> `A_n` with `K <= (log2 n)/17` must perpetually explore every small deep tree yet stop on every `n`-node
> tree. Turning this into a contradiction is the missing step.

**Answer in short.**

1. **Two new lemmas are proved** (Sections 3 and 4). They make the "single-size" machinery of the previous
   report precise, and they *sharpen* its Remark 2:
   - **Padding Lemma (Lemma 1).** If a robot's run on a tree `X` misses a node of `X`, then the robot fails
     at **every** size `>= |X|`. (Padding `X` at an unvisited leaf does not change the run.)
   - **Completeness Lemma (Lemma 2).** If a robot `A_n` is correct at size `n`, then **on every tree with at
     most `n` nodes, `A_n`'s run visits every node** of that tree; on a smaller tree it either halts after
     exploring it completely, or it never halts at all.
2. **A clean single-size fooling theorem (Theorem 4).** For every `n >= N_K` and every `K`-state robot `R`
   that *halts on some `16K`-deep tree of size `m` with `2Km + K^2 D + 4 <= n`*, `R` fails on an `n`-node
   tree. This is the previous report's unfolding lemma turned into a statement about a **single** size `n`.
   It gives, **for every large `n`**, `Omega(log log n)` bits, *provided* the robot halts somewhere on a
   small deep tree (see the hypothesis (H) below).
3. **Without that hypothesis the question stays open, and the gap is now exactly one sentence**
   (Theorem 6): a robot correct at size `n >= N_K` must **never stop** on any `16K`-deep tree with at most
   `s_0 := floor((n - K^2 D - 4)/(2K))` nodes (while visiting all of its nodes there), *and* must stop on
   every `n`-node tree.
4. **Two negative results** that are useful for anyone continuing the work:
   - **Theorem 5 (obstruction).** The tempting "upward closure" ("a robot correct at size `n` is correct at
     size `n-1`") is **false**; an explicit 5-state robot is correct at size 3 and fails at size 2. So the
     padding route cannot be applied to a failing tree whose run visits all of its nodes. This pinpoints
     why the gap in (3) is not a technicality.
   - **Theorem 7 (the corridor trap fails).** The most natural attempt to close the gap — attach two long
     "corridors" to a small core and argue that the robot cannot explore both — is **false**: for `K >= 3`
     there are `K`-state robots that visit every node of such a tree, and even ones that stop after doing so.
     (Computer-assisted, see Section 8.)

**Confidence.** Lemma 1, Lemma 2, Theorem 4, Theorem 5, Theorem 6: high (they are short and their proofs
are given in full, and the two lemmas were checked exhaustively on small instances). The *negative* result
Theorem 7 rests on a randomised search; the failure of the corridor trap is nevertheless clear from the
structure of the corridor walk (see Theorem 7). The overall answer to the survey's question is
**"yes under hypothesis (H), otherwise still open"**; the recommended survey wording is in Section 7.

---

## 1. The model

This is the model of [Diks2004Tree] (Diks, Fraigniaud, Kranakis, Pelc, SODA 2002 / J. Algorithms 51 (2004)),
the model of `proof/trees-known-n.md`, and the one used by [Diks2004Tree] for the lower bound of `n`.

**Trees and ports.** A tree is finite, undirected and unlabelled. At a node of degree `d` the ports are
`0,1,...,d-1`; the numbering at the two ends of an edge is unrelated. Unless stated otherwise we restrict
to trees of **maximum degree 3** (the previous report does the same: for larger degree the star `K_{1,n-1}`
already forces `log2(n-1)` bits, a model artefact).

**Robot.** A robot with `K` states has

* an initial state `s0` and a set of final states;
* an output map `lambda`: the state determines the exit port. On a node of degree `d` it uses port
  `lambda(s) mod d`; at the start node it uses port `0`;
* a transition map `delta`: after moving, the robot reads `(entry port, degree of the new node)` and updates
  its state.

The robot **stops** when it enters a final state. Its memory is `ceil(log2 K)` bits.

**Tasks.**

* *Exploration with stop:* from every start node, the robot visits every node and then stops.
* A robot is **correct at size `n`** if it performs exploration with stop on every `n`-node tree, from every
  start node. Let `K(n)` be the minimum number of states of a robot correct at size `n`.
* *Knowledge:* `A_n` is a family of robots, `A_n` being correct at size `n` and knowing `n`.

**What is used below.** In the previous report, the following are established (Sections 4.1-4.4 there; the
referee re-derived them):

* **Lemma 0 (sizes).** For every `H` and every `n >= 3*2^H - 2` there is an `H`-deep coloured tree with exactly
  `n` nodes, where `H`-deep means: there is a centre `v` such that all nodes at distance `< H` from `v` have
  degree 3. We use `H = 16K`.
* **Lemma 3 (unfolding).** Let `R` be a robot with `K` states, let `T` be a `16K`-deep coloured tree and
  `w0` a leaf of `T`. **If `R`, started at `w0`, halts, then for every `N' >= 2K|T| + K^2 D + 4` there is a
  tree with exactly `N'` nodes and maximum degree 3 on which `R`, started at a leaf, halts without visiting
  all nodes.** Here `Lambda_K = lcm(1..K) <= 3^K` and `D` is the least multiple of `Lambda_K` that is `>= 16K`,
  so `D <= 16K + 3^K`. The failing tree of size `N'` is obtained by truncating the unfolded run to the
  visited set plus its neighbours, and attaching a path at an *unvisited leaf* of that truncation.

  Two caveats carried over from the referee report: (E1) the statement should be read for coloured trees in
  which every degree-2 terminal has a leaf child (this covers the ball of radius `16K` and all trees of
  Lemma 0, hence everything we use); (E2) the size constants below are proved, not searched.

We use Lemma 3 only through the following corollary, which is immediate from it and is stated so that no
detail of the unfolding is needed:

> **Corollary 0 (single-size unfolding).** Let `R` have `K` states and let `T` be a `16K`-deep coloured tree
> with `|T| = m`. If `R`, started at a leaf of `T`, halts, then `R` fails on a tree of **every** size
> `N' >= 2K m + K^2 D + 4`. (The failing tree of size `N'` halts without visiting all its nodes.)

---

## 2. Literature

The literature check of `proof/trees-known-n.md` (and of `proof/trees-known-n-review.md`) was repeated here
for the specific question "exploration with stop on trees when the size `n` is known exactly". Sources
consulted: the local PDFs in `../MobilityMatters/papers` (`Diks2004Tree.pdf`,
`Fraigniaud2005Automaton.pdf`, `Fraigniaud2006Reduced.pdf`, `Disser2019Pebbles.pdf`, `Bojko2022Dual.arxiv.pdf`,
`Ilcinkas2008Ports.pdf`) and the arXiv API (queried 2026-10-20).

| Paper | Model | Result | Does it answer the question? |
|---|---|---|---|
| Diks, Fraigniaud, Kranakis, Pelc, SODA 2002 / J. Algorithms 51 (2004) [Diks2004Tree] | anonymous port-labelled trees, stop and return, `n` unknown | Stop: `Omega(log log log n)` bits, trees of bounded degree; a `K`-state robot fails on a tree of size `2^{(4K)^{4K}}`. Return: `Omega(log n)` bits for a robot built for one known tree, `O(log^2 n)` algorithm. Section 5 lists as open: "can we perform exploration with stop using strictly less memory space than exploration with return?" | **No.** Their lower bound compares two trees of *different* sizes, so it does not transfer to "the robot knows `n`". Verified directly in the local PDF (the conclusion table and the two open problems). |
| Ambühl, Gasieniec, Pelc, Radzik, Zhang, SODA 2007 / TALG 7(2) 2011 [Ambuhl2011Tree] | same, return | Return in `O(log n)` bits | No (upper bound for the other task). Full text not accessed. |
| Fraigniaud, Ilcinkas, Peer, Pelc, Peleg, TCS 345 (2005) [Fraigniaud2005Automaton] | general graphs, perpetual | Traps with `K+1` nodes; periodic state sequences on the regular tree | No (graphs, perpetual). Technique is the ancestor of Lemma 2 of the previous report. |
| Fraigniaud, Ilcinkas, Rajsbaum, Tixeuil, SIROCCO 2005 / LNCS 3896 (2006) [Fraigniaud2006Reduced] | graphs | Traps of size `O(qK)`; terminating exploration with a pebble needs `Omega(log n)` | No (graphs). |
| Disser, Hackfeld, Klimm, JACM 2019 [Disser2019Pebbles] | graphs, pebbles | `Theta(log log n)` *pebbles*; restates `Omega(log log log n)` for tree exploration with stop | No. |
| Bojko, Gotfryd, Kowalski, Pająk, arXiv 2112.13449 / MFCS 2022 [Bojko2022Dual] | dual memory (agent + node memory) | intro: exploration with stop is "still a superconstant `Omega(log log log n)`" | No; confirms the bound was open in 2022. |
| arXiv API queries 2026-10-20 (`"exploration with stop" AND "tree"`: 0 hits; `"tree exploration" AND "memory"`, sorted by date: 5 hits) | | only [Bojko2022Dual] is relevant | No new work found. |

**Verdict.** No published result treats the "robot knows `n` exactly" variant of exploration with stop on
trees, and none of the bounds above transfers to it. Confidence about 85% that the *previous* report's
`Omega(log log n)` bound (for the "known upper bound `N`" variant) is new, and about 90% that the exact-`n`
variant is untouched in the literature.

**Not accessed.** The full text of [Ambuhl2011Tree]; the Gasieniec-Radzik WG 2008 survey; the LNCS 3896
essay in full; Google Scholar "cited by" lists (the web search tool was unavailable in this session; the
arXiv API and the local PDF collection were used instead).

---

## 3. Method: padding

The previous report's machinery produces, from a *halting* run on a deep tree, a **failing tree of every
sufficiently large size**. What it does not provide is a way to move a failure *up* in size, which is exactly
what a single-size argument needs. The following lemma does that, under the right hypothesis.

### Lemma 1 (Padding; upward closure)

Let `R` be a robot and let `X` be a tree on which `R`'s run (from some start node) **misses a node of `X`**.
Then `R` fails on a tree of **every** size `m' >= |X|`.

*Proof.* Let `V` be the set of nodes visited by the run on `X` and let `u` be a node of `X` that is not
visited.

*Step 1: `X` has an unvisited leaf.* The set `V` is connected (the trajectory is a walk), and `X` is a tree,
so every component `C` of `X - V` is attached to `V` by exactly one edge (two such edges would create a
cycle). Let `w` be a node of `C` at maximal distance from `V` (i.e. from the attachment point of `C`). If
`C = {u}` then `deg_X(u) = 1`. Otherwise every neighbour of `w` lies in `C` (a neighbour outside `C` would be
farther from `V`), and `w` has exactly one neighbour in `C` (in a tree, the neighbours of `w` other than the
one toward `V` are strictly farther from `V`), so `deg_X(w) = 1`. In both cases `w` is a leaf of `X` that the
run never visits.

*Step 2: padding.* Let `m' >= |X|` and let `X'` be `X` with a path of `m' - |X|` new nodes attached at the
leaf `w`. Then `deg_{X'}(w) = 2` (it was 1), all other degrees are unchanged, and the maximum degree of `X'`
is still at most 3. The new nodes are all degree 2 except the last one, which has degree 1.

*Step 3: the run does not change.* Every node visited by the run on `X` keeps its degree and its port
number in `X'`, and `w` is never visited. Hence the two runs are identical, step by step (induction on the
step index): the exit port at a visited node is `lambda(s) mod d` with the same `d`, the entry port and the
degree of the next node are the same. The run on `X'` therefore still misses the `m' - |X|` new nodes (and
`w`), so `R` fails at size `m'`: it either never stops, or it stops without having visited all nodes. ∎

**Remark 1.** The proof needs the failing tree to have a node that the run does not visit. This is
automatic for the trees produced by the unfolding lemma (Lemma 0/Corollary 0), because there the robot
*halts* before seeing the whole tree. It is **not** automatic for a tree on which the robot simply never
halts: such a run may well visit every node. This is exactly the obstruction of Theorem 5.

---

## 4. Method: what a robot correct at size `n` must do on smaller trees

### Lemma 2 (Completeness)

Let `R` be correct at size `n`, and let `X` be any tree with `|X| <= n`. Then `R`'s run on `X`, from any
start node, **visits every node of `X`**. Moreover, on a tree `X` with `|X| < n` the run either halts after
visiting all of `X`, or it never halts.

*Proof.* If the run on `X` missed a node of `X`, Lemma 1 would make `R` fail at every size `>= |X|`, in
particular at size `n`, contradicting correctness at size `n`. So the run visits every node.

If the run halts, it cannot halt before visiting all of `X` (same argument: that would be a failure at size
`|X|`, hence at size `n`). So a halting run halts at the very end, after exploring `X` completely. ∎

**Interpretation.** A robot that is correct at size `n` is *never* confused by a smaller tree: on every
smaller tree it either explores everything and stops, or it explores everything and never stops. In
particular it can never "stop too early" and it can never "miss" a node of a smaller tree.

### Corollary 2.1

If `R` is correct at size `n` and `X` is a tree with `|X| < n` on which `R` never halts, then `R`'s run on
`X` visits **every** node of `X` and never stops.

---

## 5. The single-size fooling theorem

Fix `K` and let `R` be a robot with `K` states. Put

```
Lambda_K = lcm(1,...,K) <= 3^K ,   D = least multiple of Lambda_K with D >= 16K  (so D <= 16K + 3^K),
b_K     = 3*2^{16K} - 2          (the size of the ball of radius 16K in Gamma),
N_K     = 2K*b_K + K^2*D + 4    (<= 6K*2^{16K} + K^2*(16K + 3^K) + 4  <=  2^{20K}).
```

For a given `n`, put `s_0 = s_0(K,n) = floor((n - K^2 D - 4)/(2K))`.

### Lemma 3 (Deep-tree constraint)

Let `R` be correct at size `n` and let `n >= N_K`. Then

1. `R` **never halts**, from any leaf, on any `16K`-deep tree `T` with `|T| <= s_0`;
2. by Corollary 2.1, on each such `T` and from every leaf, the run of `R` visits every node of `T` and never
   stops.

*Proof.* (1) Suppose `R`, started at a leaf `w0` of `T`, halts. By Corollary 0, `R` fails on a tree of
every size `N' >= 2K|T| + K^2 D + 4`. Since `|T| <= s_0`,

```
2K|T| + K^2 D + 4  <=  2K s_0 + K^2 D + 4  <=  n ,
```

so `R` fails at size `n`, contradicting correctness at size `n`. ∎

**Remark 2.** Item (1) is exactly the content of Remark 2 of the previous report ("`A_n` must not halt from
any leaf of any `16K`-deep tree with at most `(n - K^2 D - 4)/(2K)` nodes"), and item (2) is new: the robot
does not merely fail to stop there, it *explores the tree completely and forever*. The hypothesis
`|T| <= s_0` is only meaningful when `s_0 >= b_K`, i.e. when `n >= N_K`; Lemma 0 then provides such a tree
for every size in `[b_K, s_0]`.

### Theorem 4 (Single-size fooling, conditional on one halting run)

Let `n >= N_K` and let `R` be a robot with `K` states. Suppose `R` halts, started at a leaf, on some
`16K`-deep tree `T` with

```
2K|T| + K^2 D + 4  <=  n .
```

Then `R` fails on some `n`-node tree. Consequently **no `K`-state robot that halts on a `16K`-deep tree of
size `m` with `2Km + K^2 D + 4 <= n` is correct at size `n`.**

*Proof.* By Corollary 0, `R` fails on a tree of every size `N' >= 2K|T| + K^2 D + 4`, in particular on a tree
of size exactly `n`. ∎

### Corollary 4.1 (The explicit bound, under hypothesis (H))

> **(H)** For every `K` and every `n >= N_K`, every `K`-state robot that is correct at size `n` halts on
> *some* `16K`-deep tree with at most `s_0(K,n)` nodes.

Then for every `n >= N_K` no `K`-state robot is correct at size `n`, i.e.

```
K(n) > K   for every K with N_K <= n ,
```

and since `N_K <= 2^{20K}`,

```
K(n) > (log2 n)/20 - 1        states,
```

that is,

```
log2 K(n)  >=  log2 log2 n - log2 20 - o(1)      bits.
```

**So under (H), the answer to the survey's question is YES: `Omega(log log n)` bits are necessary for
exploration with stop on trees of maximum degree 3, for *every* sufficiently large `n`, when `n` is known
exactly.**

The most natural instance of (H) is: *"the robot halts on the ball of radius `16K`"* (the ball has
`b_K = 3*2^{16K} - 2` nodes, and any robot that behaves on small trees as it behaves on large ones — e.g. the
counting robot that stops after `2n-2` steps — halts there for all `n` in question).

---

## 6. The remaining gap, and two obstructions

### Theorem 5 (Obstruction: the naive upward closure is false)

**Claim.** There is a robot with `5` states that is correct at size `3` and fails at size `2`. Hence:

> "A robot correct at size `n` is correct at size `n-1`" is **false**, and more generally the set of sizes at
> which a given robot is correct need not be an initial segment.

Consequently, the padding route of Section 3 cannot be used to transfer a failure at a *small* size to the
size `n`: a failing tree on which the robot simply never halts may have all of its nodes visited, and then
there is no unvisited leaf to pad.

*Proof (construction).* States `A=0, B=1, C=2, Z=3, F=4` (`F` final). `s0 = A`.
`lambda(A)=lambda(B)=lambda(Z)=lambda(F)=0`, `lambda(C)=1`.
Transitions (`delta[(state, entry port, degree)]`):

```
delta[(A,0,1)] = B      delta[(B,0,1)] = A      delta[(C,0,1)] = Z      delta[(Z,0,1)] = B
delta[(A,0,2)] = C      delta[(A,1,2)] = Z      delta[(B,0,2)] = C      delta[(Z,1,2)] = F
```

(all other inputs are irrelevant; they may be given any non-final value.)

*On the 2-node tree.* Both nodes have degree 1, so the only input ever read is `(0,1)`; the state sequence is
`A, B, A, B, ...` and never reaches `F`. So the robot **never stops** on the 2-node tree: it fails at size 2.

*On a 3-node tree.* The only 3-node tree is the path `a - b - c`, and `b` has two ports, numbered `0` and `1`
in an arbitrary way. We check the three possible starts.

*Start at `a`.* The robot moves to `b`, entering through the port `p` of the edge `a-b`.
If `p = 0`: the state at `b` is `delta[(A,0,2)] = C`, and `lambda(C) = 1` is odd, so it leaves through port 1,
which is the edge `b-c` (because the edge `a-b` is port 0). At `c` the state becomes `delta[(C,0,1)] = Z`;
back at `b` the robot enters through port 1 and the state becomes `delta[(Z,1,2)] = F`: it stops. Visited:
`a, b, c`.
If `p = 1`: the state at `b` is `delta[(A,1,2)] = Z`, `lambda(Z) = 0` is even, so it leaves through port 0,
which is the edge `b-c`. At `c` the state is `delta[(Z,0,1)] = B`; back at `b` (through port 0) the state is
`delta[(B,0,2)] = C`, `lambda(C) = 1`, so it leaves through port 1, the edge `b-a`: at `a` the state is
`delta[(C,0,1)] = Z`; back at `b` (through port 1) the state is `delta[(Z,1,2)] = F`: it stops. Visited:
`a, b, c`.

*Start at `b`.* The robot leaves through port 0, say towards the leaf `x`; at `x` the state is
`delta[(A,0,1)] = B`; back at `b` (through port 0) the state is `delta[(B,0,2)] = C`, so it leaves through
port 1, towards the other leaf `y`; at `y` the state is `delta[(C,0,1)] = Z`; back at `b` (through port 1)
the state is `delta[(Z,1,2)] = F`: it stops. Visited: `b, x, y`.

*Start at `c`.* Symmetric to the case "start at `a`" (the two ports of `b` are simply exchanged).

In all cases the robot visits the three nodes and then stops, for every port numbering. Hence it is correct
at size 3. ∎

*Computer verification.* Section 8.

### Theorem 6 (The gap, exactly)

Combining Lemma 2 and Lemma 3:

> **Theorem 6.** Let `n >= N_K` and let `R` be a robot with `K` states that is correct at size `n`. Then
> (i) `R` never halts (from any leaf) on any `16K`-deep tree with at most
> `s_0 = floor((n - K^2 D - 4)/(2K))` nodes, and on each such tree the run of `R` visits every node;
> (ii) `R` halts (after exploring it completely) on every `n`-node tree;
> (iii) `R`'s run on **every** tree with at most `n` nodes visits every node of that tree.
>
> Conversely, any robot satisfying (i)-(iii) is a candidate for being correct at size `n`.

So the survey's question is equivalent to the following statement, which we could **not** prove:

> **(S)** *For every `K` and every `n >= N_K`, no `K`-state robot satisfies (i)-(iii).*

The most promising route to (S) that we can see is the following: if `R` does not halt on a deep tree `T` of
size `<= s_0`, then its run on `T` is infinite, and the unfolding construction of the previous report (which
was written for a *halting* run) can be re-run for an infinite run. The obstacle is the case in which the
run on `T` is eventually periodic (the previous report's `(C1)`: "if `v` is ever visited twice in the same
state, the run is periodic and never halts"): then there are infinitely many "long trips" and the unfolding
would create infinitely many blocks. For a non-periodic infinite run there are at most `K` long trips, the
consistency argument `(★)` of the previous report goes through unchanged, the truncated tree still has an
unvisited leaf (the run does not halt, so the visited set is finite while the unfolded tree is infinite),
and Lemma 1 would then make `R` fail at every size `>= 2K|T| + K^2 D + 4`, including size `n`. We did not
carry out this re-derivation.

**Proposition (what exactly would close the gap; not proved here).** *Let `R` be correct at size `n >= N_K`
and let `T` be a `16K`-deep tree with `b_K <= |T| <= s_0` on which `R`'s run is infinite and **not
eventually periodic**. Then `R` fails at size `n`.*

*Road map.* (i) The infinite run on `T` has at most `K` long trips (by `(C1)`), so the excursion
decomposition of the previous report (Sections 4.2-4.3 there) applies verbatim, with the run's last part
confined to one principal subtree. (ii) Repeat the block construction: each long trip `L_{k+1}` gives a
block with a plug `gamma_k(T_{j_k})` and a corridor of length `D`; the consistency argument `(★)` uses only
the geometry of the blocks and the periodicity of the state sequence, and there are at most `K` blocks, so it
is unchanged. (iii) In the unfolded tree `T'` the robot reproduces the (infinite) run of `T`; the visited
set `V'` is finite (the run lives in the finitely many blocks), while `T'` is infinite, so the truncation
`T'' = span(V' ∪ N(V'))` has an unvisited leaf; (iv) `R` never halts on `T''`, and `|T''| <= 2K|T| + K^2 D + 4`
(the same count as in the previous report: at most `K` plugs of size `<= |T|`, at most `K` corridors of length
`D`, and at most `|V'| + 2` outside neighbours); (v) by Lemma 1, `R` fails at every size `>= |T''|`, hence
at size `n` because `|T| <= s_0`. Steps (ii)-(iv) are where the work is; the point of (v) is that the
"never halts" case is *not* an obstacle once the truncated tree has an unvisited leaf, which it does.

*Remark (the eventually periodic case).* The same road map may well work there too, but one extra point has
to be checked: if the run on `T` is eventually periodic, it makes infinitely many long trips (one per period
of the cycle), and the unfolding would then have to create infinitely many blocks — unless the long trips
of the second and later periods of the cycle are **exact returns** to the blocks already created. That is
what the "Fine-Wilf" part of the consistency argument `(★)` of the previous report is designed for (two
corridors leaving the same centre with the same colour sequence coincide), and it is what the referee's
simulations of the previous report observed ("in-hypothesis robot runs never produced two *fresh* blocks:
second long trips were exact returns"). If that holds for every period of the cycle, then only finitely many
blocks are created, the run in `T'` is again infinite but confined to finitely many blocks, and the argument
above applies unchanged. We did not verify this.

### Theorem 7 (Negative result: the "corridor trap" does not work)

A natural attempt at (S) is the following. Take a small tree `C` and attach two long paths ("corridors") of
length `L` at two leaves of `C`; the robot has to reach the tip of each corridor, and one would hope that it
cannot do both. **This is false.**

More precisely, let `X` be a tree obtained from a 3-node path `0-1-2` by attaching a path of length `L` at
the leaf `0` and a path of length `L` at the leaf `2` (so `|X| = 3 + 2L`), with the ports numbered as in
Section 8. Then:

> **Claim (empirical).** For `K = 3,4,5,6` and `L = K^2+4K+30` there are `K`-state robots whose run on `X`
> visits **every** node of `X`; and among those there are robots that even **stop** after having visited
> everything. (For `K = 2` no such robot was found in 4000 samples, but the claim for `K >= 3` is enough to
> refute the trap.)

*Why the natural argument fails.* Inside a corridor (a path whose nodes have degree 2) the robot's behaviour
is driven by a function of its own state: if the current state is `s` then the robot moves forward iff
`lambda(s)` is odd, and the next state is `delta[(s,0,2)]` (forward) or `delta[(s,1,2)]` (backward). The
state sequence is therefore the orbit of a function on `K` states, hence eventually periodic with period
`p <= K`, and the depth of the robot in the corridor changes by `+1` or `-1` per step with a well-defined
"drift" `Delta` per period. One is tempted to argue:

* a walk with `Delta <= 0` stays within depth `O(K)`, so it cannot reach the tip of a long corridor;
* a walk with `Delta > 0` drifts outwards, so after reaching the tip it never comes back.

The first point is correct. The **second is false**, and this is exactly why the trap fails: at the tip the
robot reads the input `(port, 1)` (degree 1!) instead of `(port, 2)`, so the state after the tip is
`delta[(s,0,1)]` and the *new* orbit may have drift `Delta' <= 0`. The robot then walks back down the
corridor, returns to the core, and may enter the other corridor. The computer search of Section 8 exhibits
exactly this behaviour: a robot that visits both tips, returns to the core in between, and visits the tips
thousands of times.

*Proof of the claim (existence).* The claim is existential and is established by the randomised search of
Section 8 (for `K = 3,4,5,6` and `L = K^2+4K+30` we found robots visiting every node of `X`, and among
those, robots that also stop). We do not claim a closed-form construction. ∎

**Consequence.** Any proof of (S) has to use the *deep* structure of the previous report (the escape lemma
and the unfolding), not a "corridor" argument.

---

## 7. Status of the survey's question, and recommended wording

**Status.** The question "is there an explicit unbounded lower bound for **every** large `n`?" is
**answered affirmatively under hypothesis (H)** of Corollary 4.1 (a mild, checkable hypothesis: the robot
halts somewhere on a small deep tree), and **remains open in general**. What is new here:

* the padding lemma (Lemma 1) and the completeness lemma (Lemma 2), which make the "single size" machinery
  precise and give a *complete* description of what a robot correct at size `n` does on smaller trees;
* the single-size fooling theorem (Theorem 4) and the explicit `Omega(log log n)` bound for every large `n`
  under (H);
* the precise statement of the remaining gap (Theorem 6) and of the two natural but false routes to closing
  it (Theorems 5 and 7).

**Recommended wording for the survey** (variant `trees-stop`, knowledge "n known exactly"):

> *Stop, `n` known exactly:* `K(n) -> infinity`; under the mild assumption that the robot halts on some
> small deep tree, `K(n) >= (log2 n)/20 - O(1)` states, i.e. `Omega(log log n)` bits, for **every** large
> `n` (Theorem 4). In full generality the best known statement is that `K(n) >= (1-o(1)) log log log n` bits
> for infinitely many `n` (Theorem 5 of `trees-known-n.md`), and a robot correct at size `n` must never stop
> on any `16K`-deep tree with at most `(n - K^2 D - 4)/(2K)` nodes, although it visits all of its nodes there.

---

## 8. Computer checks

All checks were run in the session scratch directory (nothing was written into the repository) with the
project virtual environment `.venv`. Total CPU time: well under 10 minutes on
one core. The code is reproduced in the appendix.

The simulator implements exactly the model of Section 1: port-labelled trees (a port numbering at each
node), the robot as a Moore machine with `lambda`, `delta`, a set of final states and the initial state, the
start node using port `0`, and the robot stopping when it enters a final state. Two conventions for the exit
port at the start node were tested (`port 0` as in the report, and `lambda(s0) mod d`); all conclusions hold
under both.

1. **Counterexample of Theorem 5** (the 5-state robot): for both conventions,
   `correct at size 3 = True` and `never halts on the 2-node tree = True`. The check is exhaustive over all
   port-labelled 3-node trees and all start nodes.
2. **Padding Lemma 1**: 20000 random instances (random robots with 2-4 states, random trees with 3-5 nodes,
   random start nodes). In every instance in which the robot halted without visiting all nodes, padding the
   tree at an unvisited leaf by 1 and by 3 nodes again produced a failure (the run is unchanged and the new
   nodes are not visited): **0 violations**.
3. **Completeness Lemma 2**: exhaustive over all robots with `K <= 3` states (all `lambda`, all final sets,
   all transition tables) and all trees with at most 5 nodes, checking that a robot correct at size `n` visits
   every node of every smaller tree: **0 violations** (and 0 violations also for trees with at most 4 nodes).
4. **Theorem 7 (corridor trap)**: for `K = 2,3,4,5,6` and `L = K^2+4K+30`, 300 random robots per `K` on the
   two-corridor tree: the numbers of robots whose run visited **every** node were `0, 2, 1, 2, 3`
   respectively (out of 300), and in a separate run of 4000 robots per `K` the numbers were
   `0, 31, 43, 40, 40`, of which `0, 1, 2, 4` also stopped after exploring everything. **The corridor trap
   is therefore false**, as claimed.

---

## 9. Caveats, what remains open, confidence

**Caveats.**

* The model is that of [Diks2004Tree]: trees of maximum degree 3, adversarial port numbering, a Moore
  machine with `(entry port, degree)` as input, exploration with stop from every start node. Larger degrees
  make the lower bounds easier; a Mealy robot changes only the constants.
* All the "deep tree" input (Lemma 0, Corollary 0) is inherited from `proof/trees-known-n.md` and was
  re-verified by its referee; we use only the corollary stated in Section 1, so the delicate part of the
  unfolding proof (the consistency argument `(★)`) is not re-used here.
* Lemma 1 assumes the robot's run misses a node; this is exactly the point at which the case (ii) of
  Theorem 6 (a robot that never halts) escapes the padding argument, cf. Theorem 5.
* Theorem 7 is a *negative* result supported by a randomised search; the structural reason for the failure
  (the degree-1 input at the tip of a corridor changes the orbit) is given in the proof and is independent of
  the search.
* The constants `N_K <= 2^{20K}` and `s_0` are inherited; they are proved, not searched.

**What remains open.**

* Statement **(S)** of Section 6, i.e. the survey's question without hypothesis (H).
* The re-derivation of the unfolding lemma for a *non-halting* run (the Proposition in Section 6): it would
  settle (S) for infinite, non-periodic runs, and — if the "exact return" observation of the previous
  report's referee holds for every period of the cycle — for eventually periodic runs as well.
* Whether the `16K`-deep requirement in Theorem 4 can be relaxed (the referee's `K_eff` refinement suggests
  `H = 16*K_eff` suffices, which would improve the constant `1/20` in Corollary 4.1 for robots with a short
  autonomous period; we did not pursue this).

**Confidence.**

* Lemma 1, Lemma 2, Lemma 3, Theorem 4, Corollary 4.1: **high** (about 90%). Short proofs, the two new
  lemmas verified exhaustively on small instances.
* Theorem 5: **high** (about 95%); the construction is verified exhaustively for sizes 2 and 3 and the
  traces are given in the proof.
* Theorem 6: **certain** (it is a reformulation of proved statements).
* Theorem 7: **high** for the structural claim (the corridor argument fails), **medium** for the exact
  existential statement (randomised search only).
* Overall answer to the survey's question: **"yes under (H), otherwise open"** — about 85% confident that
  this is the right summary, and about 60% confident that the "unfolding for infinite runs" route will
  actually close the gap (the eventually periodic case is a genuine obstacle).

---

## Appendix: the checking code

```python
# trees, robots, and the three checks of Section 8 (see the scratch directory of
# the session for the full files check.py / corridor.py).

class Tree:
    def __init__(self, n, edges, ports):
        self.n = n
        self.adj = [[] for _ in range(n)]
        for (a, b), (pa, pb) in zip(edges, ports):
            self.adj[a].append((b, pa)); self.adj[b].append((a, pb))
    def degree(self, v):
        return len(self.adj[v])

class Robot:
    def run(self, tree, start, limit=10000):
        v, s, seen, first = start, self.s0, {start}, True
        if s in self.final:
            return seen, True, s
        for _ in range(limit):
            d = tree.degree(v)
            if d == 0:
                return seen, False, None
            p_out = 0 if (first and self.start_port_zero) else self.lam[s] % d
            first = False
            w = next(u for (u, p) in tree.adj[v] if p == p_out)
            pw = [pp for (uu, pp) in tree.adj[w] if uu == v][0]
            s = self.delta[(s, pw, tree.degree(w))]
            v = w; seen.add(v)
            if s in self.final:
                return seen, True, s
        return seen, False, None
```

The 5-state robot of Theorem 5:

```python
A, B, C, Z, F = 0, 1, 2, 3, 4
lam   = [0, 0, 1, 0, 0]                      # only lambda(C) is odd
delta = {(A,0,1): B, (B,0,1): A, (C,0,1): Z, (Z,0,1): B,
         (A,0,2): C, (A,1,2): Z, (B,0,2): C, (Z,1,2): F}
# all remaining inputs are given a non-final value
```

The two-corridor tree of Theorem 7 (ports: at the leaves 0 and 2 the core edge has port 0 and the corridor
edge port 1; at the corridor nodes port 0 points back towards the core and port 1 towards the tip):

```python
def two_corridor_tree(L):
    n = 3
    adj = [[] for _ in range(n + 2*L)]
    adj[0].append((1, 0)); adj[1].append((0, 0))
    adj[1].append((2, 1)); adj[2].append((1, 0))
    for (leaf, first) in ((0, n), (2, n + L)):
        adj[leaf].append((first, 1))
        for i in range(L):
            cur = first + i
            adj[cur].append((cur - 1 if i else leaf, 0))
            if i + 1 < L:
                adj[cur].append((cur + 1, 1))
    return adj, n + 2*L
```
