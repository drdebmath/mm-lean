# Protocol *Ignorance* (Dobrev, Flocchini, Prencipe, Santoro 2006): defects, an impossibility, and a repaired protocol

Target row: `Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0`
(variant `async-whiteboards`, model `model_async_whiteboards`).
Code: `search/bhs-ignorance/`. Design report only: nothing here is in the Lean library.

## 0. Status in one place

| item | status |
|---|---|
| Is the row reachable in the current model? | **No, and not by any protocol.** The row is *false* in the model: Theorem U (§1.4) shows that no protocol, with any number of agents, solves both the 5-node wheel with the black hole at the hub and its two "chord" variants. The Lean port of this refutation is a short application of the existing `BlackHoleModel.transfer` (§5.1). |
| Why | The goal `Solved` asks every survivor to output a port path that ends in the black hole, that is, to know one link of the black hole with certainty. With topological ignorance this is impossible when the black hole has four or more neighbours, two of them not adjacent: the agents destroyed through two such links look exactly like two slow agents crossing on a link between the two neighbours. The paper's own goal (§2.1: "know, for each edge, whether it leads to the Bh") is stronger, so the paper's Theorem 3.7 is false as stated (§2.3, defect D3). |
| Can the model express the protocol? | Yes. The row is stated over the asynchronous engine `Papers/BlackHoleModel.lean`, in which whiteboards are written (`actStep`); the "read-only whiteboards" note is about the graph-agents engine, which this family does not use (§1.1). |
| Printed protocol | Four defects (§2.3): D1 completion rule breaks the counter balance (reproduced by the simulator, §2.4); D2 termination rule false with a delayed safe traversal (reproduced); D3 the goal itself is unattainable (Theorem U); D4 the "O(n) per search" step of the cost proof is not justified for competing searchers on a growing tree. |
| Repaired protocol | *Ignorance-R* (§3): fully specified. It meets the strongest goal that is attainable: every survivor stops at the home base, after all `n − 1` safe nodes are visited, with a walk through all of them (so the black hole is located as the one node that is missing). At most `deg(b)` agents die; at most `8n²` moves, for every team size. Full proofs in §4; simulator checks in §4.7. |
| What the coordinator must decide | The repair of the goal (§1.5): this is a change of the assembler, not of the proof. |

## 1. The model and the exact statement of the row

### 1.1 Which model

`Survey/BlackHoleSearch/Models.lean`: `model_async_whiteboards = assemble axes_async_whiteboards familyGoal`
(`Assemble/BlackHole.lean`), with axes `appearance = initial`, `knowledge = none`, `marking = whiteboards`,
`timing = async`, `topology = arbitrary`. The semantics is the engine of `Papers/BlackHoleModel.lean`:

* **Instance** (`GraphInst`): `n`, a port bound `D`, a `PortGraph (Fin n) D` that is simple (`NoLoops`) and
  2-connected (`TwoConnected`), a home base `h`. Every instance is admitted.
* **Algorithm** (`KnownAlgo .async`): a team size `k` and a protocol `P n D : Protocol ℕ ℕ D` for every `n`
  and `D`. So the agents know `n` and the port bound `D` (not the maximum degree, not the graph). The team
  does not depend on the instance.
* **Protocol** (`Protocol S W D`): `init : ℕ → S` (by identifier), `board0 : W` (the same on every node),
  `act : S → View W D → S × W × Action D`. One action is atomic: the agent reads `View = (deg, board, entry)`
  of its node, writes the whiteboard, changes its state and chooses `wait`, `go p` or `stop out`.
  **Whiteboards are written** (`actStep` updates `board` at the agent's node). The marking `whiteboards`
  leaves the protocol unchanged (`marked .whiteboards … P = P`).
* **Asynchrony**: a schedule `σ : ℕ → Fin k × Bool`; the event `(i, true)` lets agent `i` act (if at a node) or
  arrive (if in transit); `Fair σ`: every agent has infinitely many events. Arrival and the next action are
  two events. An agent arriving at `b` becomes `dead`.
* **Goal**: `Solved N b c := (∃ i, Alive c i) ∧ ∀ i, Alive c i → ∃ out, c.status i = .done out ∧ follow N (c.pos i) out = some b`.
  Every survivor must have stopped, with a port sequence that leads from its node to the black hole.
  `Solves G h b P k := 0 < k ∧ ∀ σ, Fair σ → ∃ T, Solved …`. `SolvesAt`: for every `b ≠ h`.
* **Cost**: `movesBefore … T` counts the events before `T` at which an agent goes from `here` to `transit`;
  `CostBound alg w m := ∀ b ≠ h, ∀ σ fair, ∃ T, Solved … T ∧ movesBefore … T ≤ m`; `time alg w = cost` is the
  least such `m`.

### 1.2 The row, unfolded

```
∃ C : ℕ, ∀ d : ℕ, (∃ w : GraphInst, maxDegree w ≤ d) →
  ∃ alg : KnownAlgo .async, alg.k ≤ d + 1 ∧ (∃ w, True ∧ maxDegree w ≤ d) ∧
    ∀ w : GraphInst, True → maxDegree w ≤ d →
      (∀ b ≠ w.h, Solves w.G w.h b (alg.P w.n w.D) alg.k) ∧
      (∃ m, CostBound axes alg w m) ∧ cost axes alg w ≤ C * w.n ^ 2 + C
```

One constant `C` for all degree classes `d`; one algorithm per class; the team is at most `d + 1`
whatever the instance, so `d` may be much larger than `n` and the idle agents must also stop, without
moving. `GeneratedIgnorance.result_of_degree_class_cost` reduces the row to: for every `d` an algorithm with
`k = d + 1` and `CostBound … (C n² + C)` on every instance of maximum degree at most `d`.

### 1.3 What the goal asks

`Solved` asks each survivor for **one link of the black hole, with certainty**: the last port of `out` is
taken at a neighbour of `b` and leads to `b`. The paper asks for more (§2.1): "Bhs is solved if at least one
agent survives, and all surviving agents know, for each edge, whether it leads to the Bh".

### 1.4 Theorem U: no protocol knows a link of the black hole

**Graphs.** Nodes `0, 1, 2, 3, 4`; the rim is the cycle `0 – 1 – 2 – 3 – 0`; home base `0`.

* `W` (the wheel): node `4` is adjacent to `0, 1, 2, 3`.
* `W₀₂`: the link `0 – 2` is added, and node `4` is adjacent to `1` and `3` only.
* `W₁₃`: the link `1 – 3` is added, and node `4` is adjacent to `0` and `2` only.

Port labels: at the nodes `0` and `2` the rim links have the ports `0, 1` and the third link (to `4` in `W`
and `W₁₃`, to the other one of `0, 2` in `W₀₂`) has the port `2`; at the nodes `1` and `3` the third link (to
`4` in `W` and `W₀₂`, to the other one of `1, 3` in `W₁₃`) has the port `0` and the rim links have the ports
`1, 2`. The rim links carry the same labels in the three graphs. Each graph is simple, 2-connected, has
`n = 5` and maximum degree at most `4`; the degree of every rim node is `3` in each of them.

**Theorem U.** For every protocol `P` (any state and whiteboard types) and every team size `k`, `P` does
not solve all three of `(W, h = 0, b = 4)`, `(W₀₂, 0, 4)`, `(W₁₃, 0, 4)`.

*Proof.* Suppose `P` solves `(W, 0, 4)`. Take a fair schedule `σ` and `T` with `Solved` at `T`. Some agent
`z` is alive at `T`, has stopped with an output `out`, and `follow W (pos z) out = some 4`. No agent is ever
positioned at the black hole (`pos_ne_black`), so `out ≠ []`; write `out = pre ++ [r]` with
`follow W (pos z) pre = some y`, `r < deg y`, `nbr y r = 4`. The graph has no loop, so `y` is a rim node and
`r` is its port to the hub: `r = 2` if `y ∈ {0, 2}`, and `r = 0` if `y ∈ {1, 3}`.

Case `r = 2`. Run `P` on `W₀₂` with the schedule `σ'` that agrees with `σ` before `T`, except that every
event that delivers an agent into the node `4` in the run on `W` is replaced by a delay (and is fair after
`T`). By induction on `t ≤ T` the two runs have the same positions, entry ports, states and whiteboards, and
the same statuses except that the agents dead in `W` are in transit in `W₀₂`: an action reads only the
degree, which is the same; a delivery over a rim link reads the same neighbour and label; the deliveries
into the hub do not take place in the second run. (This is `BlackHoleModel.transfer` with `f = g = id`.) So
at `T`, in `W₀₂`, `z` has stopped with the same `out` at the same node. But in `W₀₂` no node `y'` has
`2 < deg y'` and `nbr y' 2 = 4`: the port `2` of `0` and `2` is the chord, the port `2` of `1` and `3` is a
rim link, and the node `4` has degree `2`. So `follow W₀₂ (pos z) out ≠ some 4`: `z` has stopped with a wrong
output, and no later configuration is solved (`not_solved_of_wrong_done`). `P` does not solve `(W₀₂, 0, 4)`.

Case `r = 0`. The same with `W₁₃`: there the port `0` of `1` and `3` is the chord, the port `0` of `0` and
`2` is a rim link, and the port `0` of the node `4` leads to `0` or `2`. ∎

**Corollary (the row is false).** For `d = 4` the class is not empty (`W`), and an algorithm of the row
would solve `W`, `W₀₂` and `W₁₃` (all have `n = 5`; take them with the same `D = 4`, so that the protocol
`alg.P 5 4` is the same). So
`¬ obligation_Dobrev2006Searching_async_whiteboards_0 model_async_whiteboards …`, for every bound on the
team and without any use of the cost.

**The general form.** Let `G` be an instance in which the black hole `b` has two non-adjacent neighbours
`u₁, u₂`, and let `G'` be `G` without the links `b u₁`, `b u₂` and with the link `u₁ u₂` on the same two
ports. If `G'` is 2-connected (in particular `deg b ≥ 4`), then every execution on `G` up to a time `T` is
also an execution on `G'` in which the agents that entered `b` through those two ports are still in transit,
crossing each other on `u₁ u₂`. So at no finite time can an agent know that the port of `u₁` leads to the
black hole. A protocol that outputs a path whose last step is one of these two ports is wrong on `G'`. (In
Theorem U the labels are chosen so that the last port of the output, alone, decides which chord defeats it.
In general the argument needs a small condition on the labels, as there; without it the statement is
"no agent knows that the port leads to `b`".)

**In the paper's range `Δ ≤ n − 4`.** The wheel has `Δ = n − 1`, where the paper relaxes its definition
(Appendix A). The same proof works on `C₈ + b`: the cycle `0 … 7`, the black hole adjacent to `0, 2, 4, 6`
(`n = 9`, `Δ = 4 ≤ n − 4`), the port to `b` labelled `2` at `0, 2` and `0` at `4, 6`; the variants are
"chord `0 – 2`, `b` adjacent to `4, 6`" and "chord `4 – 6`, `b` adjacent to `0, 2`". So Theorem 3.7 of the
paper, with the definition of §2.1, is false for `Δ = 4`, `n = 9`, and in the same way for every `Δ ≥ 4`.

**What is not excluded.** If `deg b ≤ 3`, or the neighbours of `b` are pairwise adjacent, the links of `b`
can be known in the limit and, with a suitable final check, in finite time (pairing two of at most three
unresolved ports would leave the black hole with at most one link, which 2-connectivity forbids). So the
row restricted to `d ≤ 3` is not refuted by this argument.

### 1.5 The repair of the goal (a decision for the coordinator)

What can be known in finite time is **which nodes are safe**: by Lemma 2.1 of the paper all `n − 1` safe
nodes must be visited, and once they are, the black hole is the node that is missing. Three ways to state
this in the engine, in the order I recommend them:

1. **Covering walk (recommended).** Keep `Action.stop (out : List (Fin D))`. Replace the last clause of
   `Solved` by: the walk `out` from `c.pos i` exists, never enters `b`, and visits every node other than `b`.
   The survivor reports the safe part of the network; the black hole is the one node not on the walk. This
   keeps `lemma2_1` meaningful (an unvisited safe node cannot be on a walk the agents know to be safe: the
   swap argument applies verbatim) and Ignorance-R meets it (§4.5).
2. **Suspected ports.** The output is a set of (path, port) pairs that contains every link of the black
   hole (the paper's Appendix A calls the extra ones "incorrectly suspected"). Weaker and heavier to state.
3. **Restrict the class** to the instances in which the links of the black hole can be known (`deg b ≤ 3` or
   the neighbours of `b` pairwise adjacent). Not the survey's claim.

The same defect affects every row of the family that uses `Solved` on unknown graphs without a sense of
direction (`tokens`: [Dobrev2013Tokens], `Δ + 1` agents): Theorem U refutes it too (a token protocol is a
whiteboard protocol). The rows on rings, with a map, or with a sense of direction are not affected (there the
protocol is chosen for the ring, the map or the coding, and the two graphs of the argument do not share
one). The proved lower bound `lb_Dobrev2006Searching_async_whiteboards_0` stays true; note that for `d ≥ 4`
its class has no solver at all in the current model, so its non-vacuity witness (the triangle) does not
speak for these classes.

## 2. Literature

### 2.1 The protocol as printed (journal version, local copy `Dobrev2006Searching.pdf`)

Goal, §2.1: "Bhs is solved if at least one agent survives, and all surviving agents know, for each edge,
whether it leads to the Bh" (footnote: "In the particular case of n − 4 < ∆ < n, as explained later, we will
use a relaxed definition").

Cautious walk, §2.2.1: ports are "unexplored – no agent has left from ar arrive to this port, explored – an
agent has arrived via this port, or dangerous – an agent has left via this port, but no agent has arrived via
it"; "Whenever an agent a leaves a node u through an unexplored port p (transforming it into dangerous),
upon its arrival to node v, and before proceeding somewhere else, a returns to u (transforming that port
into explored)."

Algorithm 1 (*Ignorance*), quoted with its step numbers:

> There are ∆ + 1 agents, with ∆ ≤ n − 4. At the home base there are two counters: cn ("agents-needed") and
> ce ("nodes-expanded"). Furthermore, at each node u there is a counter ca(u) ("asking"). Initially,
> ca(h) = cn = d(h) (the degree of the home base), ce = 0, ca(u) = 0 for all u ≠ h, h is marked as visited,
> all agents are waiting at h. T is a tree spanning the explored nodes; at the beginning it contains only h.
>
> **Waiting for Assignment** – Agent a is waiting at h while cn = 0.
> 1. If cn > 0 then a sets cn ← cn − 1 and starts searching for a node to expand.
>
> **Searching** – Agent a is searching for a node to expand.
> 1. a traverses T until a node u with ca(u) > 0 is found. A "right-hand-on-the-wall" rule for traversing
>    mazes is used (the ports at a node are cyclically ordered: after arriving by port p, an agent leaves
>    using the next port in the tree), as it does not require additional memory at the agent and/or nodes.
> 2. a sets ca(u) ← ca(u) − 1.
> 3. a starts expanding u.
>
> **Node Expansion** – Agent a is at u expanding it.
> 1. a leaves through an unexplored port p of u, making it dangerous. If the incident node v had already
>    been visited, a returns to u to continue its expansion. Otherwise
>    (1) a sets ca(v) ← 2, updates T by adding v and (u, v), and returns to u (making p explored).
>    (2) a goes to h where it sets cn ← cn + 2 (to register that another node has been visited and two
>        agents must be assigned to its expansion);
>    (3) It returns to u to continue its expansion. It is sufficient for a to remember the identifier of u
>        and traverse T until u is found. […]
> 2. If no port of u is unexplored (a has finished its expansion of u): if u is already marked as expanded,
>    a returns to h to wait; otherwise, a marks u as expanded, returns to h, sets ca(u) ← 0 and
>    ce ← ce + 1, and waits.
>
> **Termination** – When ce = n − 1, then T includes every node except the black hole; furthermore, at that
> time, every port p that is still dangerous leads to the black hole.

Theorem 3.7: "Algorithm Ignorance correctly locates the black hole in O(n²) moves using ∆ + 1 agents." Its
proof: "at any time cn + #s + 2#u = Σ ca(v)" (`#s` searching agents, `#u` agents travelling to the home base
to update `cn`); "a searching agent always finds a node with ca(v) > 0 in at most O(n) moves"; cost: per
vertex `O(deg v)` for its links, `O(n)` for the update of `cn`, and "the searching cost 2|T| ∈ O(n) of the (at
most two) agents that decrement ca(v) and expand v".

### 2.2 The reading used by the simulator (`engine.py`, class `Printed`)

The steps above, with these choices where the text is silent: the search leaves by the next tree port after
the entry port, cyclically; "sets ca(u) ← 0" is done at `u` before the agent leaves (the counter is at `u`;
it cannot be written from `h` unless `u = h`); an agent at `h` that reads `ce = n − 1` stops; agents return
to `h` along the parent ports and back to `u` along the remembered path.

### 2.3 The defects

* **D1, the completion rule breaks the balance.** "sets ca(u) ← 0" drops a request that no agent has
  taken (when one agent finishes `u` before a second one is assigned to it), while `cn` still counts it.
  Then `cn + #s + 2#u > Σ ca`, and the agent that takes the stale request finds no node with `ca > 0`. If
  all safe nodes are already visited, no request is ever created again and this agent goes round the tree
  **for ever**, under every fair continuation: it never stops and the number of moves is unbounded.
  (Recorded in the repository: commits `dcb0b0cc`, `97373a21`, `BlackHoleIgnoranceRun.clear_breaks_balance`
  and the six-node `PrintedTrace`.) The conference version does not have this assignment (§2.5): the defect
  was introduced in the journal version.
* **D2, the termination rule is false.** When `ce = n − 1`, a dangerous port may be the port of an agent
  still in transit over a link between two safe nodes (out, or on its way back): the node was marked
  expanded by the *other* agent expanding it.
* **D3, the goal of §2.1 cannot be met** by any protocol (Theorem U, §1.4), already for one link of the
  black hole. The same authors say so, without proof and for the whole map, from 2006 on (§2.5).
* **D4, the search bound is not proved.** "A searching agent always finds a node with ca(v) > 0 in at most
  O(n) moves" is clear on a fixed tree with one searcher. With several searchers and a tree that grows, a
  searcher can complete a round of the tree and find every request taken; each such round needs a node
  registered during it, so one search can take several rounds. I have neither a proof of an `O(n²)` total
  nor a counterexample; the repaired protocol avoids the question (§3.3, change C2).
* **Smaller points.** The home base starts with `d(h)` requests where two suffice; the printed restriction
  `Δ ≤ n − 4` is not needed for the upper bound; "sets ca(u) ← 0" is written after "returns to h" although
  the counter is at `u`.

### 2.4 The smallest executions (simulator)

`search/bhs-ignorance/trace.py` prints both, found by `defects.py` as the first hits in the order (number
of nodes, number of links) over all 2-connected graphs with at most 6 nodes. Both are on the **diamond**:
nodes `0, 1, 2, 3`, links `01, 02, 03, 12, 23`, home `0`, black hole `1`, four agents (`Δ + 1`); ports of
`0`: `0 → 2`, `1 → 1`, `2 → 3`; of `2`: `0 → 3`, `1 → 1`, `2 → 0`; of `3`: `0 → 0`, `1 → 2`. This is smaller
than the six-node trace of commit `97373a21`.

* **D1.** `ca(0) = cn = 3`. Agents `a2, a3, a1` take the three requests and leave by the ports `0, 1, 2`
  (`a3` towards the black hole). `a2` finds the node `2`, registers it (`cn = 2`). `a0` takes a request,
  reaches `2`, takes `ca(2)` (now `1`) and leaves `2` towards `3`: **delayed in transit** on this safe link.
  `a2` finds no unexplored port at `0`, marks it expanded (`ce = 1`), takes the last request (`cn = 0`),
  reaches `2` (`ca(2) = 0`) and leaves towards the black hole. `a1` finds the node `3`, registers it
  (`cn = 2`), takes a request (`cn = 1`), reaches `3`, takes `ca(3)` (now `1`), explores its last port
  (to `2`, already visited), finds no unexplored port, marks `3` expanded and **sets `ca(3) ← 0`**: the
  second request of `3` is dropped while `cn = 1` still counts it. `a1` returns (`ce = 2`), takes that
  request (`cn = 0`) and searches: every `ca` is `0`, and all three safe nodes are visited, so no request
  will ever exist. `a1` circulates on the tree `2 – 0 – 3` for ever. (When `a0` is delivered it finishes
  the node `2`, returns, and stops with `ce = 3`; `a1` never does.)
* **D2** (with the request retained, so that D1 does not interfere). `a1`, expanding the node `3`, leaves
  by its port `1` towards `2`, acts there, and is **delayed on its way back**. Meanwhile `a3` finishes the
  nodes `0`, `3` and `2` in turn (each has no unexplored port left) and brings `ce` to `3 = n − 1`. `a3`
  stops. At that moment the port `1` of the node `3` is dangerous and leads to the safe node `2`.
* **D3.** `defects.py` also runs the protocol on the wheel `W` until the first agent stops, with the ports
  `(0,2)` and `(2,2)` dangerous, and replays the same events on `W₀₂` with the deliveries into the hub
  delayed: the whiteboards, the states and the positions are identical; the four agents dead in `W` are in
  transit in `W₀₂`. This only illustrates Theorem U, whose proof does not depend on the protocol.

### 2.5 Errata, other versions, later papers

Sweep by a sub-agent (web search and Semantic Scholar; publisher pages; an OCR of the PODC 2002 scan). I did
not re-read the sources below myself, except the journal paper.

| paper | model | what it says | bears on |
|---|---|---|---|
| Dobrev, Flocchini, Prencipe, Santoro, PODC 2002 (doi 10.1145/571825.571853), conference version | the same | Goal: "BHS is solved if at least one agent survives, and all surviving agents know the location of the black hole" (node level, no "for each edge"). Completion: "a marks u as expanded, returns to h, sets c_e := c_e + 1, and waits" (no `ca(u) ← 0`). Termination: the same sentence, with "active" for "dangerous". The `Δ + 1` theorem is its Theorem 3.6 | D1 is absent (introduced in the journal version); D2 is present; the goal is the attainable one, but the termination sentence still claims the edges |
| journal version (doi 10.1007/s00446-006-0154-y); author preprint identical to the local copy | — | no correction listed by Crossref | no erratum |
| Dobrev, Flocchini, Královič, Santoro, "Exploring an unknown dangerous graph using tokens", IFIP TCS 2006; TCS 2013 (doi 10.1016/j.tcs.2012.11.022) | asynchronous, tokens, unknown graph, `Δ + 1` agents | "termination with an exact map in finite time is actually impossible … it cannot distinguish between the case when all unexplored ports lead to the black hole, and the case when some of them are connected to each other … an agent might incorrectly label some links as incident to Bh; however the agents need to be wrong only on at most Δ − d(Bh) links." Termination: "If N − 1 nodes have been visited, the remaining node is Bh and the algorithm can terminate." | D3 in a weak form (the whole map; unexplored ports), stated without proof and attributed to the journal paper; a node-level rule in place of D2's |
| Flocchini, Santoro, "Distributed Security Algorithms for Mobile Agents" (Wiley 2012, chapter) | survey | the same paragraph; Ignorance in prose only | D3, weak form |
| Balamohan, Dobrev, Flocchini, Santoro, TCS 610 (2016) (doi 10.1016/j.tcs.2014.07.013); Balamohan's thesis (2013) | asynchronous, unknown graph | distinguishes exact and partial knowledge ("some links might be incorrectly suspected"); Lemma 2, credited to the journal paper: explicit termination with exact knowledge is not possible "if only n is known"; with `n` and `m` known it is | D3, the closest statement; no proof given |
| Flocchini, Kellett, Mason, Santoro, IPDPS 2009 | scattered agents, black links | "unless both the number of safe nodes and the number of unsafe links are known precisely, it is impossible to guarantee also that all safe links will be marked as such in the map" | D3, one-sided |
| Glaus, ALGOSENSORS 2009 (thesis version read) | no knowledge of the incoming link | the definition asks for "a correct map … with correctly marked location of the black hole"; the theorem delivers "exploring whole graph except the edges possibly leading into the black hole" | the same mismatch, not remarked |
| Peng, Shi, Corriveau, Pazzi, Wang, survey, JPDC 2016 | survey | "at least one agent to survive and know all the edges leading to black holes"; restates `Δ + 1`, `Θ(n²)` | none |

**Verdict.**

* No erratum exists (confidence: high).
* D1 and D2 are not recorded in the literature (fairly high). D2's sentence is contradicted implicitly by
  the authors' own 2006 remark.
* D3: that the exact map cannot be known in finite time with only `n` known **is known** (same authors,
  2006, 2012, 2016), stated without proof. What I did not find: the explicit two-graph argument (delete
  two links of the black hole, join their ends); the sharper statement that **not even one** link of the
  black hole can be certified, by any number of agents; and the remark that the journal's definition of §2.1
  therefore cannot be met, so that Theorem 3.7 holds only at node level (fairly high, not certain: several
  sources below were not read).
* No formal verification, model checking or reimplementation of Ignorance among the 138 citing papers
  listed by Semantic Scholar (screened by title only).

**Not accessed:** Markou and Shi, "Dangerous Graphs" (LNCS 11340, paywalled); Markou's 2012 survey; Wei
Shi's thesis; the proceedings texts of Glaus 2009, Balamohan et al. (SIROCCO 2012), Flocchini et al. (SSS
2012); Kellett's thesis (keyword search only); Google Scholar, DBLP and arXiv were not queried directly.

## 3. The repaired protocol: Ignorance-R

### 3.1 What it guarantees

On every simple 2-connected graph with `n` nodes, every home base `h`, every black hole `b ≠ h`, every team
of `k ≥ deg(b) + 1` agents and every fair schedule:

1. at most `deg(b)` agents die, each through a different link of the black hole;
2. every surviving agent stops, at the home base, and by then every node other than `b` has been visited;
3. its output is a closed walk from `h` that never enters `b` and passes through every node other than `b`;
4. at most `8n²` moves are made in the whole execution, whatever `k`.

It uses `n` only: not `Δ`, not the team size, not the identifiers.

### 3.2 The protocol

Port states: `unexplored`, `dangerous`, `explored`.

**Whiteboard** (`RBoard D`): `visited : Bool`, `port : Fin D → PState`, `dir : List (Entry D)`, where an
entry is `(fwd bwd : List (Fin D), req : ℕ)`. The initial whiteboard `blank` is
`(false, all unexplored, [])`. Only the home base uses `dir` (the **directory**): one entry per registered
node `x`, with `fwd` the ports of a path from `h` to `x`, `bwd` the ports of the way back, and `req` the
number of requests for `x` not yet taken (`2` at the start).

**Agent state** (`RState D`): `mode`, `fwd bwd todo : List (Fin D)`, `p q : Fin D`. Modes:
`W` (waiting at `h`; the initial mode of every agent, with empty lists), `GO` (walking to its node), `X` (at
its node, expanding), `OUT` (first half of a cautious step), `BACK` and `BACKNEW` (second half, the far node
being old or new), `REG` (walking to `h` to register a new node), `RET` (walking back), `HOME` (walking to
`h` after the expansion). In the modes other than `W`, `(fwd, bwd)` is the directory entry of the node the
agent expands ("its node" `u`).

**One action**, from the mode, the degree `deg`, the whiteboard `B` and the entry port `e`:

| mode | condition | new whiteboard | new state | action |
|---|---|---|---|---|
| `W` | `B` is blank (first action of the execution, at `h`) | first set `B := (true, all unexplored, [([], [], 2)])`, then apply the rows below | | |
| `W` | `B.dir.length = n − 1` | — | — | `stop (walk B.dir)`, where `walk` is the concatenation of `fwd ++ bwd` over the entries |
| `W` | otherwise, some entry has `req > 0`; `j` the first one | `req_j := req_j − 1` | `GO`, `(fwd, bwd) := (fwd_j, bwd_j)`, `todo := fwd_j` | `wait` |
| `W` | otherwise | — | — | `wait` |
| `GO`, `RET` | `todo = t :: ts` | — | `todo := ts` | `go t` |
| `GO`, `RET` | `todo = []` | — | `X` | `wait` |
| `X` | some `p < deg` has `B.port p = unexplored`; take the least | `port p := dangerous` | `OUT`, `p` | `go p` |
| `X` | none | — | `HOME`, `todo := bwd` | `wait` |
| `OUT` | `B` blank (a new node; `e = some q`) | `visited := true`, `port q := explored` | `BACKNEW`, `q` | `go q` |
| `OUT` | `B` not blank (`e = some q`) | `port q := explored` | `BACK` | `go q` |
| `BACK` | — | `port p := explored` | `X` | `wait` |
| `BACKNEW` | — | `port p := explored` | `REG`, `todo := bwd` | `wait` |
| `REG` | `todo = t :: ts` | — | `todo := ts` | `go t` |
| `REG` | `todo = []` (at `h`) | append `(fwd ++ [p], q :: bwd, 2)` to `dir` | `RET`, `todo := fwd` | `wait` |
| `HOME` | `todo = t :: ts` | — | `todo := ts` | `go t` |
| `HOME` | `todo = []` (at `h`) | — | `W` | `wait` |

(`OUT` with `e = none` cannot occur; define it as `wait`.) The reference implementation is the class `R` of
`search/bhs-ignorance/engine.py`; the table and the class agree line by line.

In words: an agent waits at the home base; it takes a request for a **named** node, walks there along the
recorded path, and explores the unexplored ports of that node one at a time by cautious walk; when it finds
a new node it returns to its node, walks to the home base, appends the new node (with its paths and two
requests) to the directory, and walks back; when its node has no unexplored port it walks home and waits
again. An agent that waits at the home base and sees `n − 1` nodes in the directory stops.

### 3.3 What changed with respect to the source, and why

* **C1, the requests are kept at the home base, per node** (the directory), instead of a counter `ca(u)` at
  each node and their sum `cn` at the home base. The counter `cn` of the source is `Σ_j req_j`; there is no
  completion rule, so nothing is dropped. This removes D1.
* **C2, no search.** A request names its node and carries the path, so the agent walks there directly
  (at most `n − 2` moves). The source lets agents remember a path ("It is sufficient for a to remember the
  identifier of u"); here the path is also written at the home base. This removes D4 and the balance
  invariant: a request is taken in one atomic action at the home base.
* **C3, two requests for the home base** instead of `d(h)`.
* **C4, no `ce`, no "expanded" mark.** Termination reads the number of registered nodes.
* **C5, the termination rule and the output.** "`n − 1` nodes are registered" replaces "`ce = n − 1`", and
  the output is the walk through the registered nodes, not a set of links of the black hole (D2, D3). The
  agents in the field are not told: each finishes its node, comes home and then stops.
* **C6, any team.** No assumption `Δ ≤ n − 4`; the agents that are not needed never move.
* **Kept:** the cautious walk and its three port states; two agents per node; the tree of first visits
  (as the recorded paths); the registration trip to the home base and back for every new node; the home
  base as the only place of coordination; the cost accounting of Theorem 3.7.

A smaller repair, closer to the source (keep `ca(u)` and the search, never clear `ca(u)`, let the second
agent find nothing to do), also removes D1; I do not recommend it, because its cost needs D4.

## 4. Proofs for Ignorance-R

Fix a simple 2-connected graph `G` with `n` nodes, `h`, `b ≠ h`, a team `k`, and a schedule `σ`. All
statements are about the configurations `run … t`. "Visited" means: the whiteboard is not blank. For an
agent in a mode other than `W`, **its node** `u` is the end of its `fwd` from `h`; an agent is **on duty**
when its mode is not `W` and it is neither dead nor stopped. The **pending port** of an agent in a mode
`OUT`, `BACK`, `BACKNEW` is the pair `(u, p)`.

### 4.1 Invariants (each is proved by induction on `t`, one case per row of the table and one for an arrival)

* **J1 (start).** Before the first action every agent is at `h` in the mode `W` and every whiteboard is
  blank. From the first action on, `h` is visited, its directory starts with `([], [], ·)`, and no other
  whiteboard has a non-empty `dir`.
* **J2 (ports).** For a visited node `x` and a port `p < deg x`:
  (a) the state changes only `unexplored → dangerous` (row `X`), `unexplored → explored` or
  `dangerous → explored` (rows `OUT`, `BACK`, `BACKNEW`); it never goes back;
  (b) if `p` is explored then `nbr x p ≠ b` and `nbr x p` is visited;
  (c) if `p` is dangerous then exactly one agent has the pending port `(x, p)`; if `p` is unexplored, none.
* **J3 (pending ports).** Two agents never have the same pending port. An agent in the mode `OUT` is in
  transit from `u` through `p`, or dead (then `nbr u p = b`), or at `nbr u p` and has not acted there. An
  agent in the mode `BACK` or `BACKNEW` is in transit from `v = nbr u p` through `q = rev u p`, or at `u`
  and has not acted; `v ≠ b` is visited.
* **J4 (moves are safe).** A `go t` of the rows `GO`, `RET`, `REG`, `HOME` is along a recorded path, and a
  `go q` of the rows `OUT` is back along the link just used: none leads to `b`. So an agent dies only in
  the mode `OUT`, through its pending port.
* **J5 (directory).** Let `dir = [e₀, …, e_{m−1}]`. For every `j`: `follow h fwd_j = some x_j` and
  `follow x_j bwd_j = some h`, both walks avoid `b`; `x_j` is visited; `x₀ = h`; the `x_j` are pairwise
  distinct; `|fwd_j| ≤ j` and `|bwd_j| ≤ j`. Hence `m ≤ n − 1`, and if `m = n − 1` the `x_j` are all the nodes
  other than `b`.
* **J6 (agents and entries).** Every agent in a mode other than `W` carries the paths of an entry `e_j`
  (`x_j` is its node), and its position follows its mode: in `GO` and `RET` it is at the node reached from `h`
  by the part of `fwd` already walked; in `X` it is at `u`; in `REG` and `HOME` at the node reached from `u`
  by the part of `bwd` already walked. The number of agents that have ever taken a request of `e_j` is
  `2 − req_j`; so at most two agents ever have `x_j` as their node.
* **J7 (registration).** Every visited node other than `h` is either some `x_j`, or the far end
  `nbr u p` of exactly one agent on duty in the mode `BACKNEW` or `REG` (its **registrar**; the registrar
  is not dead, by J4).
* **J8 (expansion).** For every `j`: if some port of `x_j` is unexplored, then
  `req_j + #{agents on duty with node x_j} + #{dead agents with node x_j} = 2`.
  (An agent leaves duty alive only by the second row `X`, when `x_j` has no unexplored port; by J2(a) none
  appears later.)

J2(b), row `OUT`: the agent arrived at `x` through `q`, from a node where it stood, which is visited and is
not `b`. Rows `BACK`, `BACKNEW`: the agent acted at `nbr u p`, which is therefore visited and not `b`.
J5 for a new entry: by J3 and J6 the registrar's `fwd ++ [p]` leads from `h` to `u` and then to `v`, and
`q :: bwd` back; `v` is not yet in the directory by J7 (it has one registrar, so it is registered once);
`|fwd ++ [p]| ≤ j' + 1 ≤ m` where `j' < m` is the index of `u`.

### 4.2 Safety: at most `deg(b)` agents die

By J4 a dead agent has a pending port `(u, p)` with `nbr u p = b`; by J3 these are different for different
agents; `(u, p) ↦ rev u p` is an injection into the ports of `b` (the graph is simple). So the dead agents
inject into `Fin (deg b)`. With `k > deg b` some agent is alive, at every time
(`BlackHoleIgnoranceSafety.survivor_of_injective_dead_charge` is exactly this step).

**Exact invariant:** the map dead agent `↦` its pending port is injective, and every pending port of a
dead agent leads to `b`.

### 4.3 At most one agent dies at each node

Two dead agents with the same node `u` would have two different pending ports of `u` leading to `b`,
against `nbr_inj`. With J8: if a port of `x_j` is unexplored then `req_j > 0` or an agent is on duty with
node `x_j`.

### 4.4 Progress: no stuck configuration

Call a configuration **quiet** when no event changes it: every agent is dead, stopped, or in the mode `W`
with the first three rows not applicable.

**Lemma P.** In a reachable quiet configuration with an agent alive, every alive agent has stopped.

*Proof.* Suppose an alive agent `a` has not stopped; it is in the mode `W` at `h` (J6: a `W` agent is at `h`),
`h` is visited (otherwise the first row applies), `m < n − 1` and every `req_j = 0`. No agent is on duty
(an agent on duty is in transit, or has a row that changes its state). Then:
(i) by J7 the visited nodes are exactly `x₀, …, x_{m−1}`;
(ii) by §4.3 no `x_j` has an unexplored port;
(iii) by J2(c) and J3 the owner of a dangerous port is dead (it is not on duty), so the port leads to `b`;
(iv) by J2(b) an explored port leads to a visited node.
So every link from a visited node leads to a visited node or to `b`. The visited set contains `h` and is
closed under the links of `G − b`, which is connected (`TwoConnected` with `z = b`). So all `n − 1` nodes
other than `b` are visited and, by (i) and J5, `m = n − 1`. Contradiction. ∎

**Lemma F (finitely many effective events).** An event is effective when it changes the configuration.
Along any execution the number of effective events is at most `5 · (8n²) + 10n + k + 1`: every effective
event is a move, an arrival (one per move), a `stop` (at most `k`), the initialisation of `h`, the taking of
a request (at most `2(n − 1)`, by J5 and J6), or a silent change of mode, and between two moves of one agent
there are at most three silent changes (`BACK → X → OUT`, `BACKNEW → REG`, `REG → RET`, `GO → X`,
`X → HOME → W`), and at most four more per request taken (an agent whose node is `h` and has no
unexplored port goes `GO → X → HOME → W` without a move); the moves are bounded in §4.6.

**Theorem (termination).** Let `σ` be fair and `k > deg b`. There is `T` at which every alive agent has
stopped, and some agent is alive. *Proof.* If the configuration at `t` is not quiet, some agent has an
effective event; that agent's status and whiteboard row do not become ineffective by the events of the
others while it waits, except a `W` agent whose request is taken by another agent, which is itself an
effective event; so by fairness an effective event occurs after `t`. By Lemma F this can happen only
finitely often, so the execution reaches a quiet configuration; by §4.2 an agent is alive; by Lemma P
every alive agent has stopped. ∎

(For the port: the cleanest form is "if the configuration is not quiet, an effective event occurs later",
then strong induction on the bound of Lemma F minus the number of effective events so far.)

### 4.5 The black hole is located

An agent stops only by the second row, at `h`, when `m = n − 1`. By J5 the `x_j` are then all the nodes
other than `b`, each is visited, and the output `walk dir` is, from `h`, the concatenation of the closed
walks `h → x_j → h`: it exists, avoids `b`, and passes through every node other than `b`. The directory only
grows by appending, so agents that stop later output a walk with the same property. This is clause 3 of
§3.1 and the goal "covering walk" of §1.5.

It is **not** claimed that the dangerous ports are the links of the black hole when an agent stops; by
Theorem U no protocol can claim it.

### 4.6 The number of moves: at most `8n²`

Every move is one of:

* a step of a `GO` walk or of a `HOME` walk: one of each per request taken, at most `2(n − 1)` requests,
  each walk of length `|fwd_j| ≤ n − 2`: at most `2 · 2(n − 1)(n − 2)`;
* the first half of a cautious step (row `X`): one per pair (safe node, port), since the port stops being
  unexplored: at most `Σ_{x ≠ b} deg x ≤ (n − 1)²`; and the second half (rows `OUT`): one per first half that
  did not end in `b`: at most `(n − 1)²`;
* a step of a `REG` or `RET` walk: one of each per registered node other than `h`, at most `n − 2` nodes,
  each of length at most `n − 2`: at most `2(n − 2)²`.

Total: `4(n − 1)(n − 2) + 2(n − 1)² + 2(n − 2)² = 8n² − 24n + 18 ≤ 8n²` for `n ≥ 3`. The bound does not
depend on `k`, on `Δ` or on the degree class: **`C = 8`** for every class. Agents that never take a request
never move.

### 4.7 Computer checks

Simulator `search/bhs-ignorance/engine.py` (the engine of `BlackHoleModel`: atomic actions, separate
arrivals, one event at a time), protocol class `R`, checks `check_R`: a survivor exists; no two deaths
through one port; at most `deg(b)` deaths; every survivor stopped at `h`; its output is a walk from `h` that
avoids `b` and covers all other nodes; every safe node visited; at most `8n²` moves. A run ends when no
event can change the configuration.

`test_R.py`: **every** 2-connected graph of the networkx atlas with 3 to 7 nodes (1, 3, 10, 56, 468
graphs), every home base, every black hole, fresh random port labels for each run; teams `Δ + 1`,
`deg(b) + 1` and `Δ + 4` in turn; four schedulers in turn (uniform random; "lazy": the agents in the first
half of a cautious step are delivered with probability 0.02 while another agent can act; a random fixed
priority order; lazy with probability 0, that is, delivered only when nothing else can happen).

| nodes | graphs | runs | failures | most moves | most moves / n² | most deaths |
|---|---|---|---|---|---|---|
| 3 | 1 | 144 | 0 | 3 | 0.33 | 1 |
| 4 | 3 | 864 | 0 | 13 | 0.81 | 2 |
| 5 | 10 | 4 800 | 0 | 31 | 1.24 | 3 |
| 6 | 56 | 40 320 + 6 720 | 0 | 53 | 1.47 | 4 |
| 7 | 468 | 78 624 | 0 | 80 | 1.63 | 5 |

Commands: `python test_R.py 6 24 11` (11.5 s) and `python test_R.py 7 4 12` (29.5 s), with the project's
`.venv`. These are random schedules, not an exhaustive search of the schedules. `defects.py` and `trace.py`
are described in §2.4 (one early run of `defects.py` with a weaker scheduler took 122 s and found nothing;
the final version takes 0.2 s). Total CPU: about 170 s, one core. The signatures of §5.1 were checked with
`lake env lean ownscratch/bhs_ignorance_check.lean` (only `#check` and four `example … := rfl`).

## 5. Lean interface

### 5.1 The refutation of the row (portable now; every name below exists and was checked with `#check`)

Existing lemmas (namespace `MobilityMatters.Papers.BlackHoleModel` unless said):

```
transfer (N₁ : Net V₁ D) (N₂ : Net V₂ D) (b₁ h₁ : V₁) (b₂ h₂ : V₂) (P : Protocol S W D)
  (f : V₁ → V₂) (g : V₂ → V₁) (hh : f h₁ = h₂) (σ : ℕ → Fin k × Bool) (T : ℕ)
  (hact : …degrees agree where an agent acts…) (harr : …links agree for the deliveries not into b₁, and
  do not lead to b₂…) (hsol : Solved N₁ b₁ (run N₁ b₁ h₁ P σ T))
  (hwrong : ∃ i out, (run N₁ b₁ h₁ P σ T).status i = .done out ∧
     follow N₂ (f ((run N₁ b₁ h₁ P σ T).pos i)) out ≠ some b₂) :
  ∃ σ', Fair σ' ∧ ∀ t, ¬ Solved N₂ b₂ (run N₂ b₂ h₂ P σ' t)
pos_ne_black (N) (b h) (P) (σ) (hhb : h ≠ b) (t) (i) : (run N b h P σ t).pos i ≠ b
not_solves_of_fails : Fails G h b P k → ¬ Solves G h b P k
Assemble.BlackHole.GraphInst.mk (n D) (G : PortGraph (Fin n) D) (h : Fin n) (noLoops) (twoConnected) (code)
Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0 (M) (hassumptions) : Prop
```

and, by `rfl` (checked): `model_async_whiteboards.World = GraphInst`,
`model_async_whiteboards.Algo = KnownAlgo .async`,
`model_async_whiteboards.Solves alg w = (∀ b, b ≠ w.h → Solves w.G w.h b (alg.P w.n w.D) alg.k)`,
`model_async_whiteboards.degree w = Finset.univ.sup w.G.degree`.

New declarations, in order (suggested file `Papers/BlackHoleEdgeUnknowable.lean`, then a section of
`Survey/BlackHoleSearch/GeneratedIgnorance.lean`):

```
-- 1. three port graphs on Fin 5 with D = 4, by tables (degree, nbr, rev); the tables agree on the rim
--    ports and on the ports that do not exist (take nbr x p = x, rev x p = p there)
def wheel   : PortGraph (Fin 5) 4
def wheel02 : PortGraph (Fin 5) 4
def wheel13 : PortGraph (Fin 5) 4
--    fields degree_le, nbr_inj, rev_valid, rev_spec: `decide`                         (~60 lines)

-- 2. the last step of a path that ends in b
lemma follow_eq_some_last {V : Type*} {D : ℕ} (N : Net V D) (x b : V) (out : List (Fin D))
    (hx : x ≠ b) (h : follow N x out = some b) :
    ∃ pre r y, out = pre ++ [r] ∧ follow N x pre = some y ∧ r.val < N.degree y ∧ N.nbr y r = b
lemma follow_append_singleton {V : Type*} {D : ℕ} (N : Net V D) (x : V) (pre : List (Fin D))
    (r : Fin D) (z : V) (h : follow N x (pre ++ [r]) = some z) :
    ∃ y, follow N x pre = some y ∧ r.val < N.degree y ∧ N.nbr y r = z                 (~30 lines)

-- 3. the transfer, once for each chord (f = g = id; hact, harr by `decide` after `pos_ne_black`)
lemma wheel_to_wheel02 {S W : Type*} (P : Protocol S W 4) (k : ℕ) (σ : ℕ → Fin k × Bool) (T : ℕ)
    (hsol : Solved (net wheel) 4 (run (net wheel) 4 0 P σ T))
    (hwrong : ∃ i out, (run (net wheel) 4 0 P σ T).status i = .done out ∧
      follow (net wheel02) ((run (net wheel) 4 0 P σ T).pos i) out ≠ some 4) :
    Fails wheel02 0 4 P k
lemma wheel_to_wheel13 …  (the same with wheel13)                                      (~50 lines)

-- 4. Theorem U
theorem no_protocol_knows_a_link {S W : Type*} (P : Protocol S W 4) (k : ℕ) :
    ¬ (Solves wheel 0 4 P k ∧ Solves wheel02 0 4 P k ∧ Solves wheel13 0 4 P k)        (~50 lines)
--    proof: a fair σ (roundRobin), T, the alive stopped agent z, follow_eq_some_last in wheel;
--    y ≠ 4 (no loop at 4: decide), so (y, r) ∈ {(0,2), (2,2), (1,0), (3,0)} (decide);
--    r = 2: in wheel02 no y' has 2 < deg y' ∧ nbr y' 2 = 4 (decide) → hwrong → wheel_to_wheel02;
--    r = 0: the same with wheel13.

-- 5. the instances and the row
lemma wheel_noLoops / wheel02_noLoops / wheel13_noLoops       : NoLoops …   (decide)
lemma wheel_twoConnected / wheel02_… / wheel13_…              : TwoConnected …
--    card: decide; connectivity: for each removed z, a spanning path of the other four nodes (as
--    `ring_twoConnected` does for rings; `Relation.ReflTransGen` steps by explicit ports)    (~120 lines)
def wheelInst wheel02Inst wheel13Inst : GraphInst      -- n := 5, D := 4, h := 0
theorem not_result_async_whiteboards :
    ¬ Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0
        model_async_whiteboards model_async_whiteboards_assumptions                   (~30 lines)
--    proof: C; d := 4; the class is not empty (wheelInst; sup of degrees ≤ 4: decide); the algorithm
--    solves the three instances at b = 4 ≠ 0; `no_protocol_knows_a_link (alg.P 5 4) alg.k`.
```

About 350 lines. The only part that is not `decide` or a direct application is `TwoConnected` for three
5-node graphs. Whether `not_result_async_whiteboards` is *booked* is the coordinator's decision: by the
project rule it is a statement about the goal of the model, and the row should rather be restated (§1.5).
It is nevertheless a theorem about the paper: the paper's goal is stronger than `Solved`.

### 5.2 The protocol (after the goal is repaired; names proposed, not existing)

The row term through `GeneratedIgnorance.result_of_degree_class_cost` **does not exist**: its hypothesis
(`CostBound`, which contains `Solved`) is false for `d ≥ 4` by §5.1. With the goal "covering walk" the same
reduction goes through unchanged once `Solved` is replaced in `Solves`/`CostBoundWith`. Declarations:

```
-- model side (assembler; coordinator)
def Covers (N : Net V D) (b x : V) (out : List (Fin D)) : Prop :=
  ∃ w : List V, walk N x out = some w ∧ b ∉ w ∧ ∀ y, y ≠ b → y ∈ w      -- walk = follow, with the nodes
def SolvedCover (N : Net V D) (b : V) (c : Config V S W D k) : Prop :=
  (∃ i, Alive c i) ∧ ∀ i, Alive c i → ∃ out, c.status i = .done out ∧ Covers N b (c.pos i) out

-- protocol side (suggested file Papers/BlackHoleIgnorance.lean)
inductive PState | unexplored | dangerous | explored
structure Entry (D : ℕ) where (fwd bwd : List (Fin D)) (req : ℕ)
structure RBoard (D : ℕ) where (visited : Bool) (port : Fin D → PState) (dir : List (Entry D))
inductive RMode | W | GO | X | OUT | BACK | BACKNEW | REG | RET | HOME
structure RState (D : ℕ) where (mode : RMode) (fwd bwd todo : List (Fin D)) (p q : Fin D)
def ignoranceR (n D : ℕ) [NeZero D] : Protocol (RState D) (RBoard D) D   -- the table of §3.2
structure Inv (G) (h b) (c : Config V (RState D) (RBoard D) D k) : Prop  -- J1 … J8 as fields
theorem inv_init / inv_step      : Inv holds initially / is preserved by `step`        (~900 lines)
theorem dead_le_degree           : #dead ≤ G.degree b                                   (~80)
theorem quiet_all_stopped        : Lemma P                                              (~200)
theorem moves_le                 : movesBefore … T ≤ 8 * n ^ 2      (for every T)       (~400)
theorem effective_finite, exists_solvedCover : the termination theorem of §4.4          (~300)
theorem ignoranceR_cost (hk : G.degree b < k) (σ) (hσ : Fair σ) :
    ∃ T, SolvedCover (net G) b (run (net G) b h (ignoranceR n D) σ T) ∧
      movesBefore (net G) b h (ignoranceR n D) σ T ≤ 8 * n ^ 2
-- coding to ℕ: `Proofs.encProtocol`, `Proofs.run_encode` (existing; the cost transfers with the run)
```

Estimated 2 000 to 2 500 lines in total, of the size of `Papers/BlackHoleMapLogMoves.lean` (2 557 lines).
`D = 0` cannot occur with a 2-connected graph; use an `Option (Fin D)` for `p`, `q` if `NeZero D` is
inconvenient.

## 6. Caveats

* **Verified in detail:** Theorem U (§1.4), by hand against the exact definitions of `Solved`, `follow`,
  `transfer`; the three graphs and their labels were checked port by port; `defects.py` replays one
  execution on `W` and `W₀₂`. It is not machine-checked: §5.1 is an interface, not a proof file.
* **Verified in detail:** the safety argument (§4.2), the move bound (§4.6), Lemma P (§4.4). **Sketched:**
  the inductive proofs of J1–J8 (stated, with the non-trivial cases argued, not written case by case);
  Lemma F's constant; the fairness step of the termination theorem. The simulator supports them on all
  2-connected graphs up to 7 nodes, with random schedules only.
* **The printed protocol** is tested in one reading (§2.2). D1 depends on where "sets ca(u) ← 0" is done;
  doing it at `u` is the only reading that the whiteboards allow for `u ≠ h`. That the stranded agent
  never stops is an argument (no request can be created once all safe nodes are visited); the simulator
  agrees on finite prefixes: in 48 of 400 adversarial runs on the diamond an agent is stranded, and in a
  uniformly random continuation of 20 000 events it makes about 10 000 more moves while the other survivor
  stops with `ce = 3`.
* **"Not excluded" in §1.4** (`deg b ≤ 3`, or the neighbours of `b` pairwise adjacent) is a sketch; no
  protocol is designed for it.
* **Novelty.** D1, D2 and the sharp form of D3 were not found in the literature; the weak form of D3 is
  the authors' own remark of 2006. Several sources were not read (§2.5). I claim no novelty beyond "not
  found".
* Ignorance-R departs from the source in C1–C2 (directory, no search). It is the same strategy with the
  bookkeeping moved to the home base; it is not a proof that the source's search costs `O(n²)`.
* The literature sweep was done by a sub-agent; I read only the journal paper.

## 7. What remains open

1. **The goal of the model** (§1.5): a decision for the coordinator. Until then the row
   `obligation_Dobrev2006Searching_async_whiteboards_0` cannot be proved; in the current model its negation
   is provable (§5.1). The rows `optimal_time_async_whiteboards` (upper half) and `Dobrev2013Tokens_tokens_0`
   are in the same position.
2. The port of §5.1 (small) and, after the repair, of §5.2 (large).
3. Whether the source's search, with requests retained, costs `O(n²)` in total (D4).
4. A protocol that reports the links of the black hole on the instances where this is possible
   (`deg b ≤ 3`, or the neighbours of `b` pairwise adjacent), and the exact class of instances where it is.
5. The `Δ`-agent protocol of the paper's Appendix A (`n − 4 < Δ ≤ n − 1`) was not examined.

## Lean port (10 November 2026)

### Status in one place

**The row term is proved.**
`Survey.BlackHoleSearch.GeneratedIgnoranceR.result_async_whiteboards :
Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0
model_async_whiteboards model_async_whiteboards_assumptions`, through
`GeneratedIgnorance.result_of_degree_class_cost` with `C = 8`, the team `d + 1`
(`ignoranceRAlgo d`, `alg.k = d + 1` by `rfl`), and the cost certificate
`ignoranceRAlgo_cost d w : CostBound axes_async_whiteboards (ignoranceRAlgo d) w (8 n² + 8)` on
every `GraphInst` of maximum degree at most `d`. No `sorry`, `admit`, `native_decide` or new
`axiom`; axioms of every main theorem: `propext`, `Classical.choice`, `Quot.sound`. The final
statement was not weakened, no hypothesis was added, the scheduler and the graphs are
unrestricted (every fair schedule, every simple 2-connected `GraphInst`, any `n`, any port bound
`D`, every `b ≠ h`); every alive agent, including those that never move, has stopped with a
covering walk.

The protocol of §3.2 was **not changed**: every invariant, the progress argument and the move
bound went through for the table as written (with the three encoding choices below). So no
re-run of `test_R.py` was needed and none was made. What changed is the *form* of the proofs
(§§ "The invariants as finally stated" and "Departures from §4"): the eight invariants were
restated so that they are inductive clause by clause, Lemma F was replaced by a potential, and
the move accounting by a prepaid budget.

Not done (outside the brief): the new modules are **not imported in `MobilityMatters.lean`**
and no tracker, generator or site file was touched; the coordinator has to add
`import MobilityMatters.Survey.BlackHoleSearch.GeneratedIgnoranceR` (which imports the five
paper files) and book the row. No full `lake build` was run.

### Files and Lean names

| file | lines | main declarations | status |
|---|---|---|---|
| `MobilityMatters/Papers/IgnoranceR.lean` | 347 | `PState`, `Entry`, `RBoard`, `RMode`, `RState`, `blank`, `homeInit`, `newBoard`, `takeReq`, `walkOf`, `firstUnexp`, `setPort`, `markExplored`, `newEntry`, `actR` (the table of §3.2), `ignoranceR n D : Protocol (RState D) (RBoard D) D`; `takeReq_some/none`, `firstUnexp_some/none`; paths: `SafeP` (a port path that never meets `b`), `safeP_append`, `safeP_follow`, `safeP_unique`, `follow_append`, `trace_append_safe`, `trace_walkOf` | built |
| `MobilityMatters/Papers/IgnoranceRInvariants.lean` | 1885 | `Pend`, `Reg`, `InDir`, `Att`, `target`, `EntryOK`, `HasUnexp`, `GInv` (11 clauses), `WalkOK`, `AgOK` (one clause per mode), `Inv`; `inv_init`; generic: `agOK_mono` (frame), `gInv_of_sameProj` (silent rows), `gInv_take`, `gInv_explore`, `gInv_unpend`, `inv_homeInit`; one lemma per row: `inv_act_W`, `inv_act_GO`, `inv_act_RET`, `inv_act_X_none`, `inv_act_X_some`, `inv_act_OUT`, `inv_act_OUT_new`, `inv_act_BACK`, `inv_act_BACKNEW`, `inv_act_REG_cons`, `inv_act_REG_nil`, `inv_act_HOME_cons`, `inv_act_HOME_nil`, `inv_arrive`; **`inv_step`, `inv_run`**; `GInv.dir_length_le` (`m ≤ n − 1`), `GInv.full`, `GInv.cover` (a full directory's walk covers) | built |
| `MobilityMatters/Papers/IgnoranceRSafety.lean` | 95 | `Inv.dead_info`, `deadCharge`, `dead_charge_injective`, `Inv.survivor`, `survivor_run` (§4.2) | built |
| `MobilityMatters/Papers/IgnoranceRCost.lean` | 674 | `pendCost`, `entryCost`, `dirCost`, `touched`, `nodeCost`, `budget`, `pendTotal`, `sum_update_add`, `sum_map_set`, `movesBefore_succ`, `CostOK`, one lemma per row (`cost_act_*`), **`cost_step`**, `moves_pend_le`, `card_ports_le`, `budget_le`, **`moves_le`** (`movesBefore ≤ 8 n²` at every instant) | built |
| `MobilityMatters/Papers/IgnoranceRProgress.lean` | 836 | `walkRank`, `modeRank`, `rank`, `taken`, `phi`, `phi_actStep_of`, one lemma per row (`phi_act_*`, `phi_arrive`), **`phi_step`**, `phi_le`, `Quiet`, `phi_mono`, **`exists_quiet`**, `GInv.length_ge`, `quiet_waiting`, **`quiet_stopped`** (Lemma P), **`ignoranceR_cost`** | built |
| `MobilityMatters/Survey/BlackHoleSearch/GeneratedIgnoranceR.lean` | 174 | `Countable` instances, `encS/decS`, `encB/decB`, `ignoranceRCoded`, `ignoranceRAlgo d` (`k := d + 1`), `run_coded`, `movesBefore_coded`, `solvedCover_coded`, `ignoranceRAlgo_cost`, **`result_async_whiteboards`** | built |

`ignoranceR_cost` (the theorem of §3.1, items 1–4, for one instance):

```lean
theorem ignoranceR_cost (hG : NoLoops G) (hG2 : TwoConnected G) (hhb : h ≠ b)
    (hk : G.degree b < k) (σ : ℕ → Fin k × Bool) (hσ : Fair σ) :
    ∃ T, SolvedCover (net G) b (run (net G) b h (ignoranceR (Fintype.card V) D) σ T) ∧
      movesBefore (net G) b h (ignoranceR (Fintype.card V) D) σ T ≤ 8 * (Fintype.card V) ^ 2
```

### Encoding choices (equivalent to §3.2 on every reachable configuration)

* "`B` blank" is tested by the flag `visited = false`; the invariant `GInv.blank` (an unvisited
  whiteboard is the initial one) makes the two tests agree on every reachable configuration.
* The ports `p`, `q` of the state are `Option (Fin D)` (`Fin 0` is empty); the new entry is
  `newEntry s = (fwd ++ p.toList, q.toList ++ bwd, 2)`, which is `(fwd ++ [p], q :: bwd, 2)`
  whenever the invariant holds (`p`, `q` are then set).
* "The first entry with `req > 0`" is `takeReq` on the directory; the proofs use only that some
  entry with `req > 0` is taken (`takeReq_some`), or that none has one (`takeReq_none`).
* For the row, states and whiteboards are coded by injections into `ℕ` chosen classically from
  `Countable` instances (`Proofs.encProtocol`); the coded protocol has the same runs up to the
  coding (`Proofs.run_encode`), hence the same moves and the same outcome.

### The invariants as finally stated (`IgnoranceRInvariants.lean`)

Notation: `B` the whiteboards, `S` the states, `d = (B h).dir`, `m = d.length`; the **node** of a
state is `follow h s.fwd`; an agent is **pending** in the modes `OUT`, `BACK`, `BACKNEW`, a
**registrar** in `BACKNEW`, `REG`; its **target** is `follow h (s.fwd ++ s.p.toList)` (the far end
of its pending port); it is **attached** to an entry `e` when its mode is not `W` and
`s.fwd = e.fwd`. `Inv c` is `GInv B S ∧ (∀ i, AgOK …) ∧ (∀ i, pos i ≠ b)`.

`GInv` (each clause proved for every row of the table and every arrival):

| field | statement | design |
|---|---|---|
| `blank` | an unvisited whiteboard is `blank` | J1 |
| `entries` | every `e ∈ d` has a node `u` with `SafeP h e.fwd u`, `SafeP u e.bwd h`, `u` visited, `|e.fwd| < m`, `|e.bwd| < m`, `e.req ≤ 2` | J5 (lengths `< m` instead of `≤ j`) |
| `nodup` | the nodes of the entries are pairwise distinct (`(d.map (follow h ·.fwd)).Nodup`) | J5 |
| `visReg` | a visited node is the node of an entry or the target of a registrar | J7 |
| `regNew` | the target of a registrar is not the node of an entry | J7 ("exactly one registrar", first half) |
| `regUniq` | two registrars have different targets | J7 (second half) |
| `explored` | an explored port `p < deg x` leads to a visited node other than `b` | J2(b) |
| `unexp` | no pending agent has an unexplored port as its pending port | J2(c), second half |
| `dang` | every dangerous port `p < deg x` is the pending port of some pending agent | J2(c), first half |
| `pendUniq` | two agents never have the same pending port | J3 |
| `reqs` | if the node of `e ∈ d` has an unexplored port, then `req = 2`, or `req = 1` and one agent is attached to `e`, or `req = 0` and two distinct agents are attached to `e` | J8, as an inequality with explicit witnesses |

`AgOK` (one clause per mode; `InDir d s`: the state carries the paths of an entry; `WalkOK x0
path todo pos st`: at the node reached by the part of `path` already walked, or in transit on
its last port):

| mode | clause |
|---|---|
| `W` | at `h`; at a node, or stopped with an output `out` such that `CoversSafe (net G) b h out` |
| `GO`, `RET` | `InDir`; `WalkOK h fwd todo` |
| `X` | `InDir`; at a node, at its node |
| `OUT` | `InDir`; pending port `(u, p)`, `p < deg u`; in transit on `p` from `u`, or at `nbr u p` having entered by `rev u p`, or dead at `u` with `nbr u p = b` |
| `BACK` | `InDir`; `(u, p)`, `p < deg u`, `nbr u p ≠ b` visited; in transit on `rev u p` from `nbr u p`, or at `u` |
| `BACKNEW` | as `BACK`, and `q = some (rev u p)` |
| `REG` | `InDir`; `(u, p)` as `BACKNEW`; `WalkOK u bwd todo` |
| `HOME` | `InDir`; no port of its node `u` is unexplored; `WalkOK u bwd todo` |

The design's J2(a) (ports never go back) and J4 (moves are safe) are not separate clauses: J2(a)
is the frame relation `BoardMono` (visited stays visited, a port that is not unexplored stays so,
the entries keep their paths) under which every `AgOK` of a non-acting agent survives
(`agOK_mono`); J4 is the `SafeP` part of `entries` together with `WalkOK` (an arrival other than
on the first half of a cautious step is never at `b`: `inv_arrive`). J6 is the `InDir`/`WalkOK`
part of `AgOK`; its counting part ("`2 − req_j` agents have taken a request") is replaced by the
witnesses of `reqs`. Lemma 4.3 ("at most one agent dies at each node") is the step of
`quiet_stopped` that combines `reqs`, `pendUniq` and `nbr_inj`.

### Departures from §4 (the proofs, not the protocol)

* **J7** needed the two halves `regNew`/`regUniq` stated separately (the design's "exactly one
  registrar" is not inductive on its own: at a registration the other registrars' targets must
  be known to differ from the new entry, and at a new visit the new target must be known to
  differ from the others; `OUT` at a new node uses that a registrar's target is visited,
  `Inv.target_visited`).
* **J8** is proved as an inequality with witnesses (`reqs`); the design's equality is not needed
  and was not proved. The witnesses survive every event except the detach step (`HOME → W`),
  where the clause is vacuous because a `HOME` agent's node has no unexplored port (part of
  `AgOK HOME`).
* **Lemma F** (finitely many effective events, with an explicit constant) is replaced by a
  **potential** `phi` (`IgnoranceRProgress.lean`): a per-agent rank (bands by mode, increasing
  along each walk and at each arrival) plus `(13 + 6n)` times (requests taken + ports no longer
  unexplored). Every event either leaves the configuration unchanged or raises `phi`
  (`phi_step`), and `phi ≤ k (12 + 6n) + (13 + 6n)(2n + nD)` (`phi_le`). The fairness step is
  simpler than the design's: if the configuration is not quiet, some agent's event changes it;
  if nothing changed until that agent's next event, the configuration is literally the same, so
  that event still changes it (`exists_quiet`). The design's sentence about events of other
  agents not making an event ineffective is not needed.
* **Lemma P** (`quiet_stopped`) is the design's proof, with "an agent on duty is not quiet" read
  off the potential (an event that raises `phi` changes the configuration) instead of a separate
  case analysis.
* **The move bound** (§4.6) is proved by a prepaid budget (`IgnoranceRCost.lean`): `budget =
  Σ_entries (2 − req)(|fwd| + |bwd|) + 2·#(ports no longer unexplored) + 2(n − 2)·#(visited nodes
  other than h)`, and each agent owes `pendCost` (its current walks). Every event keeps
  `moves + Σ pendCost ≤ budget` (`cost_step`; the only event where the budget must grow by more
  than the move is the arrival at a new node, which raises the debt by `|fwd| + |bwd| ≤ 2(n − 2)`
  and the budget by `2 + 2(n − 2)`). With `|fwd|, |bwd| < m ≤ n − 1` and `deg x ≤ n − 1` (simple
  graph, `card_ports_le`): `budget ≤ 4n² + 4n² = 8n²` (`budget_le`). The row's bound is
  `8 n² + 8`.

### Builds and audit

| command | result |
|---|---|
| `LEAN_NUM_THREADS=3 lake build MobilityMatters.Papers.IgnoranceR MobilityMatters.Papers.IgnoranceRInvariants MobilityMatters.Papers.IgnoranceRSafety MobilityMatters.Papers.IgnoranceRCost MobilityMatters.Papers.IgnoranceRProgress MobilityMatters.Survey.BlackHoleSearch.GeneratedIgnoranceR` | exit 0, `Build completed successfully (9054 jobs)` (log: `ownscratch/build-ignoranceR-nov10.log`); rebuilt after the last edit of `IgnoranceRProgress.lean`: OK. Only linter warnings in the new files (unused variables, unused simp arguments, two deprecated names) |
| `lake env lean ownscratch/ir_audit.lean` (`#print axioms`) | `inv_run`, `survivor_run`, `moves_le`, `exists_quiet`, `quiet_stopped`, `ignoranceR_cost`, `ignoranceRAlgo_cost`, `result_async_whiteboards`: each `[propext, Classical.choice, Quot.sound]`; the file also checks by `example` that `result_async_whiteboards` has the type of the row |
| `grep -nE` for `sorry`, `admit`, `native_decide` and `axiom` declarations on the six files | nothing |
| full `lake build`, `scripts/audit_axioms.lean`, `generate_models.py --check` | **not run** (the new modules are not imported by `MobilityMatters.lean`, which this brief does not allow to edit) |

Non-Lean computation: none (the simulator was not needed: no invariant failed).

### What remains (for the coordinator)

1. Import `MobilityMatters.Survey.BlackHoleSearch.GeneratedIgnoranceR` in `MobilityMatters.lean`,
   run the full build and the axiom audit, book the row
   `obligation_Dobrev2006Searching_async_whiteboards_0` as proved, and update the tracker/site.
2. `optimal_time_async_whiteboards` is equivalent to this row by
   `GeneratedIgnorance.optimal_iff_upper_shape`; its lower half is vacuous by the team shape
   (the row is now provable as `(optimal_iff_upper_shape).mpr result_async_whiteboards`: checked
   by an `example` in `ownscratch/ir_audit.lean`, not written in the library, since it is a
   booking decision).
3. The `tokens` rows are not addressed (Ignorance-R writes directories, not tokens).
