# Meetings on a torus: the exhaustive list of the four shapes (items O2, O3a, O4)

> **Refereeing (21 October 2026).** This report was read by a second agent; the review is
> `proof/torus-two-colours-meetings-review.md`. The verdict is mixed, and the important part
> is positive: **Theorem 8.2, the spacing of the surviving pattern, is VERIFIED** — the
> geometry was re-derived and the pattern traced for two full cycles with the colours
> tracked, and the adversary's choice of the side of the turn changes only the direction of
> the sweep, not its spacing. That is the check the whole approach rests on.
>
> The review lists twelve corrections, of which these matter most:
>
> * **Theorem 5.2 is not exhaustive as stated.** In the two cases where the corner's move
>   leaves the arms asymmetric, the report analyses one arm's rule (`sigma`) and never the
>   other's (`tau(gamma)`); two of the missing branches are legal continuations, not fatal
>   ones (an `S2` straight cluster, and an `L` shape of the same type);
> * the perpendicular cell of Lemma 5.3 is **false** (the two robots are adjacent, not
>   isolated);
> * the head-on analysis of Theorem 7.2 uses views that cannot occur; the conclusion (that
>   item (O3a) is closed) is right, but the correct argument is a two-line collision in the
>   meeting round itself.

Companion file to `proof/torus-two-colours-structural.md` (and to its referee report
`proof/torus-two-colours-structural-review.md`). It does **not** modify those files. It
repeats the model so that it can be read alone, and then attacks three of the five open
items of Section 7 of the structural report:

* **(O2)** the exhaustive list of the configurations in which some two of the three robots
  are adjacent (the four shapes of Lemma 3.2), of the global moves the adversary can force
  in them, and of the rules the
  algorithm would have to prescribe in order to survive;
* **(O3a)** the branch in which the rule for the view "own colour `c`, one neighbour of
  colour `c`" is *not* "`Idle` and change the colour" (the report leaves open the case
  "away", which produces a pair marching along a column with the lone robot on their
  line three rows behind the trailer);
* **(O4)** the direction of the turns: the adversary chooses the side of every turn, and
  the spacing between two consecutive sweep lines must never be 1.

Everything below is a mathematical argument. The only computation performed is a
hand-trace of three specific configurations with the rule table of the known algorithm
`Algorithm B` (Section 6.3 of the structural report) and with one rule modified; it is
reported in Section 11 and is used only to *check* hand-derived traces, never as a step
of a proof. No search was run.

**Headline results of this file.**

1. **The four shapes are exactly four** (Lemma 3.2): a pair plus a lone robot on
   the pair's line, a pair plus a lone robot one row off that line, three collinear
   robots (`I`), and three cells of a `2x2` block (`L`). Everything else is either the
   all-isolated configuration (fatal) or a same-colour pair (fatal).

   *(Terminology: the cluster report calls a path of three robots a **cluster** (its
   types `S1`/`S3`/`B1`/`B3`) and calls the two `P` shapes of the list above
   **travelling configurations**; this file uses "cluster shape" for the four shapes of
   Lemma 3.2, so that the two files agree: the `I` and the `L` shapes of Lemma 3.2 are
   the cluster report's "clusters", and the `P-line` and `P-off` shapes are its
   "travelling configurations".)*

   > (Correction 12, referee report of 21 October 2026: the report called all four shapes
   > "cluster configurations", whereas the cluster report uses "cluster" for a *path* of
   > three robots and "travelling configuration" for the `P` shapes; the two files now
   > agree.)
2. **The `L` shape with the two arms of the same colour is fatal in every case**
   (Theorem 5.1). This generalises Part 1 of Theorem 4 of the structural report, which
   only treated one colour assignment.
3. **Item (O3a) is closed: the branch "the same-colour rule is `away`" is fatal**
   (Theorem 7.2). It does not lead to a pattern of spacing 3; it dies at the first
   head-on meeting, by a collision between the trailer and the lone robot (or, depending
   on the other rules, earlier: to the all-isolated configuration, to a swap, or to a
   same-colour pair).
4. **Item (O4): the spacing of the only surviving pattern is 3, for both choices of the
   turn direction** (Theorem 8.2). The spacing is never 1 and never 2.
5. The analysis of the `L` shape (Theorem 5.2) is **not exhaustive**: the readings in
   which the arm `B` moves while the corner moves West lead to legal continuations
   (a straight cluster, or an `L` shape of the present type), and the perpendicular
   reading of the retreat leads to the `staircase`. They are listed in Section 10,
   item 3, and in the statement of Theorem 5.2. What is **not** closed is listed in
   Section 10: the `staircase` variant of the pair's
   rules, the `L`-shape branches that lead to an `I` shape or to a pair with the roles
   reversed, and the colour-change bits attached to some of the rules. The reduction of
   *every* algorithm to the standard pattern (items (O1), (O3b), (O5) of the structural
   report) is still not done, so **Statement S of the structural report is not proved
   here**.

---

## 1. The model

Fix `C, R >= 6` (in the setting of Statement S of the structural report, `3 | C` and
`3 | R`, so `C, R >= 6`). The torus is `T = Z_C x Z_R`; write `v(i,j)` for the node in
column `i` and row `j` (indices mod `C` and mod `R`). The four *directions* are
`E = (1,0)`, `N = (0,1)`, `W = (-1,0)`, `S = (0,-1)`.

**Robots.** There are exactly three robots. Each carries a light of colour in `{1,2}`. A
*configuration* is a set of three pairs `(p, c)` with distinct nodes `p`; the colour `c`
is the colour of the robot at `p`. *Exclusivity*: no two robots may occupy the same node,
and no two robots may traverse the same edge in opposite directions in the same round
("no swap"). A configuration or a round violating either rule is *illegal*.

**Rounds (FSYNC).** In each round, simultaneously for all three robots:

1. *Look.* A robot at `p` sees the **view** `v(p)`: the five nodes `p, p+E, p+N, p+W,
   p+S`, each labelled with the colour of the robot standing there, or with `0` ("empty")
   if nobody stands there. The robot also sees its own colour. There are no towers and no
   obstructions.
2. *Compute.* The robot outputs a pair `(d, c')` where `d` is one of `{E,N,W,S,Idle}`
   (a direction or "stay") and `c'` is its new colour. The rule is a *transition function*
   `T : Views -> {Idle,E,N,W,S} x {1,2}`; the same table is used by all robots. A robot's
   decision depends on its view only.
3. *Move.* The robot moves one step in the direction `d` (or stays if `d = Idle`), and
   its light becomes `c'`.

**Orientation (no chirality, self-inconsistent).** The view a robot *perceives* is
`f(v(p))` for an element `f` of the dihedral group `D_4` (4 rotations, 4 reflections)
of the square, centred at the robot. The adversary picks `f` **independently for each
robot in each round**. The robot computes `d = T(f(v(p)))` and the **global** move is
`f^{-1}(d)`.

**Initial configuration.** `Init` is a map from tori to non-empty sets of
configurations; it may depend on the torus. We use the standard consequence (Darwich et
al., and the round-2 report): *every configuration reachable from an initial
configuration is a legal initial configuration*, so an impossibility proof may start from
any reachable configuration.

**PTE (perpetual torus exploration).** `A` solves PTE on `T` if in **every** execution of
`A` on `T`, every node of `T` is occupied infinitely often. To show that `A` does *not*
solve PTE it suffices to exhibit **one** execution in which some node is occupied only
finitely often.

**Equivariance (Lemma 2 of the structural report).** WLOG the rule table is
`D_4`-equivariant, i.e. it is defined on one representative of each `D_4`-orbit of views
and extended by the group action. Then for a global view `v` with stabiliser `Stab(v)`,
the set of global moves the adversary can force is the `Stab(v)`-orbit of the prescribed
move. In particular: if `Stab(v)` is trivial the move is **forced**; otherwise the
adversary has a genuine choice, and the size of the orbit is the number of possible
global moves.

**What we reuse from the structural report** (proved there; not re-proved here):

* **Theorem 1 (isolation trap).** If at some moment the three robots are pairwise
  non-adjacent, the visited set can be confined to three rows, so PTE fails.
* **Theorem 2 (travelling pair).** Let `{A,B}` be an adjacent pair and `Z` a third robot
  adjacent to neither. Then: (1) `A` and `B` have *different* colours, and a
  same-colour adjacent pair with an isolated third robot is fatal; (2) if the pair is
  rigid in the current round then the rule of the *trailer* (the member that moves
  towards its partner) for the view "own colour `c`, one neighbour of the other colour"
  is "towards" and the rule of the *leader* is "away"; (3) as long as `Z` stays
  non-adjacent to the pair, the pair translates rigidly by one node per round in a fixed
  direction; (4) the rule for the view "no occupied neighbour" is `Idle` for the colour of
  `Z` (so `Z` is frozen), and `Z` lies on the line of the pair or at distance exactly 1
  from that line.
* **Theorem 3 (the pair must turn).** At a meeting the direction of the pair changes.
* **Theorem 4 (the side meeting) and Theorem 5 (the standard patterns)**, with the four
  corrections of the referee report. In particular: the *spacing-3* pattern (STP3) has
  its sweep lines 3 apart and is obstructed when `3 | R` (resp. `3 | C` for the
  transpose); the *spacing-2* pattern (STP2) does not repeat and dies by a collision in
  its second cycle, so it is obstructed for every `C, R >= 6`.

We use two more facts of the structural report that are stated there but not used as
lemmas: (i) the rule for the view "own colour `c`, one neighbour of the *other* colour"
determines the *roles*: the robot whose rule is "towards" is the trailer, the one whose
rule is "away" is the leader; (ii) in the view "own colour `c`, two opposite neighbours
of *different* colours", the two along-line moves are illegal (both along-line
neighbours are occupied), so the rule is either `Idle` or a perpendicular move.

---

## 2. The view types (Lemma 1 of the structural report, with `Idle` added)

**Definition 2.1 (view).** For a robot at `p` with colour `c`, the *global view* is
`v = (c; s(p+E), s(p+N), s(p+W), s(p+S))` where `s(q)` is `0` if `q` is empty and the
colour of the robot at `q` otherwise. `D_4` acts on views by permuting the four neighbour
slots: `(g.v)[g(d)] = v[d]`.

**Lemma 2.2 (the seven view types and the adversary's freedom).** Let a robot have global
view `v` and own colour `c`. There are exactly the following cases; in each case the
adversary's freedom is as stated. (This is Lemma 1 of the structural report, with the
possibility `Idle` added: the report's table lists only the four directions, but the rule
table may also prescribe "stay", which no frame can change.)

| # | occupied neighbours | their colours | `\|Stab(v)\|` | the rule may prescribe | the global moves the adversary can force |
|---|---|---|---|---|---|
| V0 | none | – | 8 | `Idle`, or a direction | `Idle`, or **any** of the four directions |
| V1 | one, in direction `d` | any | 2 | `Idle`, *towards* `d`, *away from* `d`, *perpendicular* to `d` | `Idle`; *towards* (forced); *away* (forced); *perpendicular* (the adversary picks which of the two) |
| V2p-diff | two, at a right angle | **different** | 1 | `Idle`, or one of the four directions | `Idle`, or one of the four, **all forced** |
| V2p-eq | two, at a right angle | **equal** | 2 | `Idle`, *towards one of them*, *away from both* | `Idle`; *towards one of the two* (the adversary picks which); *away from both* (the adversary picks which) |
| V2o-diff | two, opposite | **different** | 2 | `Idle`, *towards the colour-1 one*, *towards the colour-2 one*, *perpendicular* | `Idle`; the two along-line moves (forced, one each); *perpendicular* (the adversary picks the side) |
| V2o-eq | two, opposite | **equal** | 4 | `Idle`, or a direction | `Idle`, or **any** of the four directions |

*Proof.* The report's Lemma 1 computes the stabilisers and the orbits of the four
directions; the only addition here is `Idle`, which is invariant under the group and is
therefore not affected by the frame. ∎

**Notation for the rules.** Because the rule table is defined on orbits and the two
colours play different roles, we name the rules as follows. For `c in {1,2}`:

* `sigma(c)`: the rule for the view "own colour `c`, exactly one neighbour, of the other
  colour"; it is one of `Idle`, *towards*, *away*, *perpendicular*;
* `tau(c)`: the rule for the view "own colour `c`, exactly one neighbour, of the same
  colour"; same five possibilities;
* `pi(c)`: the rule for the view "own colour `c`, no occupied neighbour";
* `rho(c)`: the rule for the view "own colour `c`, two neighbours at a right angle of
  **different** colours"; its move is forced (Lemma 2.2, V2p-diff);
* `rho'(c)`: the rule for the view "own colour `c`, two neighbours at a right angle of the
  **same** colour";
* `rho''(c)`: the rule for the view "own colour `c`, two **opposite** neighbours of
  **different** colours";
* `rho'''(c)`: the rule for the view "own colour `c`, two **opposite** neighbours of the
  **same** colour".

The colour change attached to a rule is written next to it; a rule may or may not change
the robot's colour.

**Observation 2.3 (the rules `sigma` carry no colour change).** In a correct algorithm,
`sigma(c_T)` (the trailer's rule) and `sigma(c_L)` (the leader's rule) carry **no** colour
change, and the same holds for `rho(c_L)` (the rule of the leader at a side meeting).

*Proof.* Suppose the trailer's rule changes the colour. The trailer and the leader are
adjacent, and the third robot is not adjacent to either (a `P` configuration, Lemma 3.2
below). After the round the trailer has the leader's colour, so the pair is now a
*same-colour* adjacent pair with an isolated third robot, which is fatal (Theorem 2,
Part 1, of the structural report). The same argument applies to `rho(c_L)`: at the side meeting the leader
retreats and the trailer follows it, and the two remain adjacent; a colour change of the
leader would make the pair same-coloured at the next round. ∎

> (Correction 2, referee report of 21 October 2026: the cited statement carries the caveat of
> the cluster report's Lemma 3.4 (a same-coloured pair is fatal unless the same-colour rule
> is "`Idle` **and** change the colour"); the colours report's Lemma B closes that case in
> the regime of the standard chain, and the conclusion of Observation 2.3 is conditional on
> it.)

---

## 3. The four shapes (item O2, first part)

**Definition 3.1 (adjacency graph, shape).** For a configuration `sigma` of three robots,
let `A(sigma)` be the graph on the three robots in which two robots are joined when they
are on adjacent nodes. The *shape* of `sigma` is the pair `(A(sigma), the geometric
arrangement)`.

**Lemma 3.2 (the four shapes).** Let `A` be a correct algorithm, let `C, R >= 6`,
and let `sigma` be a configuration of three robots that is **reached in an execution of
`A`** and in which some two robots are adjacent. Then `sigma` is of
exactly one of the following four types:

* **(P-line)** an adjacent pair `{A,B}` and a third robot `Z` adjacent to neither, with
  `Z` **on the line of the pair** (the row or column containing the pair);
* **(P-off)** an adjacent pair `{A,B}` and a third robot `Z` adjacent to neither, with `Z`
  at perpendicular distance exactly **1** from the line of the pair;
* **(I)** three robots on three consecutive nodes of a row or of a column (the middle one
  adjacent to the other two, which are on opposite sides of it);
* **(L)** three robots on three cells of one `2 x 2` block (the "corner" robot adjacent to
  the other two, which stand at right angles to it).

Moreover the *views* in the four types are:

| shape | views |
|---|---|
| P-line, P-off | `A` sees one neighbour (`B`), `B` sees one neighbour (`A`), `Z` sees none |
| I | the middle robot sees two **opposite** neighbours, each end sees one neighbour |
| L | the corner sees two **perpendicular** neighbours, each arm sees one neighbour |

*Proof.* If `A(sigma)` has no edge, the three robots are pairwise non-adjacent: the
all-isolated configuration, fatal by Theorem 1 of the structural report. If `A(sigma)` has one edge, we have an
adjacent pair and a third robot adjacent to neither. By Theorem 2, Part 4, of the structural report, the third
robot is on the line of the pair or at perpendicular distance 1 from it (if it were at
perpendicular distance `>= 2`, the pair would march along its line for ever without ever
meeting it, and the visited set would be contained in that line together with one node:
fatal). If `A(sigma)` has two edges, the graph is a path `Y - X - Z`: `X` is adjacent to
both `Y` and `Z`, which are not adjacent to each other. The nodes `Y` and `Z` are then
either in **opposite** directions from `X` (the `I` shape: three consecutive nodes of a
row or column) or at a **right angle** (the `L` shape: three cells of a `2 x 2` block).
`A(sigma)` cannot have three edges: three pairwise adjacent nodes would form a triangle
in the grid, and the grid (a torus with `C, R >= 6`) has no triangle, because the
neighbourhood of a node is a `+` and two of its neighbours are at distance 2 from each
other. Finally, the views are read off from the definition: in a `P` shape each of the
pair sees only its partner and `Z` sees nobody; in an `I` shape the middle robot sees
two neighbours in opposite directions and each end sees one; in an `L` shape the corner
sees two neighbours at a right angle and each arm sees one. ∎

> (Correction 1, referee report of 21 October 2026: the statement was false as written (a
> configuration consisting of an adjacent pair and a third robot at perpendicular distance
> `2` from the pair's line is legal); the hypothesis "reached in an execution of a correct
> algorithm" has been added, and it is inherited by Observation 2.3 and by Theorem 5.2.)

**Remark 3.3 (completeness).** Lemma 3.2 is complete: a configuration is given by the
three positions and the three colours; the positions are classified by `A(sigma)` and by
the geometry of the (at most two) edges, which is exactly what the lemma does. The
*colours* are not classified by the lemma, because they are the subject of the case
analysis of Sections 5 to 7; the classification of the shapes does not depend on them.
∎

---

## 4. Two general obstructions

**Lemma 4.1 (the confined lone robot).** Suppose `{A,B}` is an adjacent pair of
*different* colours whose rules are `sigma(c_A) = towards` and `sigma(c_B) = away`, so
that the pair translates rigidly along its line `l` at speed 1 (Theorem 2, Part 3, of the structural report), and
let `Z` be adjacent to neither, at perpendicular distance `>= 2` from `l`. Then `A` does
not solve PTE.

*Proof.* The pair marches along `l` for ever, in a direction parallel to `l` (the pair is
rigid, so it moves along its own line). If the rule `pi(c_Z)` prescribes `Idle`, `Z`
stands still and the visited set is contained in `l` together with one node: a proper
subset of `T` (as `R >= 4`), so PTE fails. If `pi(c_Z)` prescribes a move, the adversary
moves `Z` in a direction parallel to `l` in every round; `Z` then stays in its row (or
column) and its distance along `l` from the pair stays constant, so the pair never meets
it, and the visited set is contained in `l` together with that one row (or column): again
a proper subset of `T`. ∎

**Lemma 4.2 (line confinement).** Suppose an execution has the three robots on one line
`l` (a row or a column of the torus) at some moment, with two of them adjacent and the
third one on `l` as well, and suppose from that moment on the two adjacent robots keep
marching rigidly along `l` and the third one stays on `l`. Then the visited set is
contained in `l`, so PTE fails.

*Proof.* Immediate: all three robots remain on `l` for ever. ∎

**Lemma 4.3 (a same-colour pair is fatal when the third robot is isolated).** Let
`{A,B}` be an adjacent pair of the same colour and let `Z` be adjacent to neither. Then
PTE fails.

*Proof.* This is Theorem 2, Part 1 of the structural report; we recall it because we use
it constantly. `A` and `B` have the same view type ("own colour `c`, one neighbour of
colour `c`"), hence the same rule `tau(c)`. If `tau(c) = towards`, the two exchange
nodes: an illegal swap, or (if swaps were allowed) an oscillation. If `tau(c) = away`,
they separate to distance 2 and, with `Z` isolated, the configuration becomes the
all-isolated one: fatal by Theorem 1 of the structural report. If `tau(c) = perpendicular`, the adversary makes
them diverge: again all-isolated. If `tau(c) = Idle`, the pair does not move, but the
third robot `Z` is *isolated* (it is adjacent to neither member of the pair), so its
view is `V0` and the rule `pi(c_Z)` applies: if it prescribes `Idle`, `Z` is frozen and
the visited set is three nodes; if it prescribes a move, the adversary moves `Z` East in
every round, so that `Z` keeps its row and stays at distance `>= 2` from the (immobile)
pair — the visited set is then contained in the two nodes of the pair together with one
row, a proper subset of `T` (as `C, R >= 4`). Both are fatal. ∎

> (Correction 2, referee report of 21 October 2026: the `Idle` case said "nothing ever moves
> and the visited set is three nodes"; that is false, because the third robot `Z` is
> isolated and its rule `pi(c_Z)` may prescribe a move. The confinement argument of the
> cluster report's Lemma 3.3(a) is used instead, and the caveat of Observation 2.3 applies
> to the whole lemma.)

---

## 5. The `L` shape (the side meeting): the exhaustive analysis

This is the heart of item (O2). We analyse the `L` shape in full generality, i.e. for
**every** colour assignment and **every** rule.

**Setting.** The corner `C` is at `(0,0)` with colour `gamma`; the arm `A` is at `(-1,0)`
(West) with colour `alpha`; the arm `B` is at `(0,1)` (North) with colour `beta`. The
views are:

| robot | view | type of Lemma 2.2 |
|---|---|---|
| `C` | own `gamma`; two neighbours at a right angle, of colours `alpha` (W) and `beta` (N) | V2p-diff if `alpha != beta`, V2p-eq if `alpha = beta` |
| `A` | own `alpha`; one neighbour of colour `gamma` (E) | V1 |
| `B` | own `beta`; one neighbour of colour `gamma` (S) | V1 |

So `A` uses the rule `sigma(alpha)` (if `alpha != gamma`) or `tau(alpha)` (if
`alpha = gamma`), and similarly for `B`.

### 5.1 The two arms have the same colour

**Theorem 5.1 (the `L` shape with the arms of the same colour is fatal).** Let
`alpha = beta != gamma`. Then PTE fails, whatever the rules are.

*Proof.* The arms use the rule `sigma(alpha)` and the corner uses the rule `rho'(gamma)`,
which is one of `Idle`, *towards one of the arms* (the adversary then picks which), or
*away from both* (the adversary then picks which).

*Case `sigma(alpha) = towards.*` Both arms move into the corner's node `(0,0)`: a
**collision**. ∎

*Case `sigma(alpha) = Idle.*` The arms do not move.
* `rho'(gamma) = Idle`: nothing ever moves; the visited set is three nodes: fatal.
* `rho'(gamma) = towards one of the arms`: the corner moves into that arm's node: a
  **collision** (the arm did not move).
* `rho'(gamma) = away from both`: the corner moves to `(1,0)` or `(0,-1)`; the three
  robots are then pairwise at distance 2: the **all-isolated configuration**, fatal by
  Theorem 1 of the structural report. ∎

*Case `sigma(alpha) = away.*` The arms move to `(-2,0)` and `(0,2)`.
* `rho'(gamma) = Idle`: the corner stays at `(0,0)`; the pairwise distances are 2, 2, 4:
  **all-isolated**.
* `rho'(gamma) = away from both`: the corner moves to `(1,0)` or `(0,-1)`; the pairwise
  distances are 3, 3, 4: **all-isolated**.
* `rho'(gamma) = towards one of the arms`: suppose the adversary makes the corner move
  West, to `(-1,0)` (the other case is the mirror image). The result is `A` at `(-2,0)`,
  `C` at `(-1,0)` (adjacent, of different colours) and `B` at `(0,2)`, which is isolated
  and at perpendicular distance 2 from the row 0. Now four things may happen:
  - if `sigma(gamma) = towards`, the pair `{A,C}` is rigid (it marches West at speed 1)
    and `B` is confined by Lemma 4.1: fatal;
  - if `sigma(gamma) = away`, the two separate and the configuration becomes
    **all-isolated**;
  - if `sigma(gamma) = perpendicular`, `C` moves sideways and `A` moves West: the two end
    up at distance 3: **all-isolated**;
  - if `sigma(gamma) = Idle`, `C` stays at `(-1,0)` and `A` is at `(-2,0)`: distance 2,
    and `B` is at distance 3 from `C` and 4 from `A`: **all-isolated**.
  In all four sub-cases, fatal. ∎

*Case `sigma(alpha) = perpendicular.*` The arms move sideways; the adversary chooses
`A -> (-1,-1)` and `B -> (1,1)` (diverging). The corner is then at distance 2 from each
arm and the arms are at distance 4 from each other: the **all-isolated configuration**:
fatal by Theorem 1 of the structural report. ∎

All cases are fatal. ∎

### 5.2 The two arms have different colours

**Theorem 5.2 (the `L` shape with the arms of different colours).** Let
`alpha != beta`. Then `gamma` is one of `alpha, beta` (two colours only). By the symmetry
of the square we may assume `gamma = beta`, i.e. the corner shares its colour with the
North arm `B`, and `alpha != gamma` for the West arm `A`. Then:

* the corner's view is V2p-diff, so its move is **forced**: `rho(gamma)` is one of
  `Idle`, *West* (towards `A`), *North* (towards `B`), *East* (away from `A`), *South*
  (away from `B`);
* `A` uses `sigma(alpha)` and `B` uses `tau(gamma)`.

Moreover:

1. if the corner moves **West**, the configuration is fatal, except in the readings listed
   in Section 10, item 3: the reading `sigma(alpha) = away`, `sigma(gamma) = towards`,
   which leads to a side meeting at which the lone robot has the *trailer's* colour, and
   is therefore fatal as well (by Theorem 5.1 applied at that meeting); and the readings
   in which the arm `B` moves (`tau(gamma) = towards` or `tau(gamma) = perpendicular`),
   which lead to a straight cluster resp. to an `L` shape of the present type, and are
   legal continuations rather than fatal configurations;
2. if the corner moves **North**, the configuration is fatal. (The reading
   `tau(gamma) = perpendicular` chosen by the adversary towards the West produces again an
   `L` shape of the present type, with the arms interchanged; the adversary chooses the
   other side, which is fatal, so the configuration is fatal in every reading.)
3. if the corner moves **East**, the configuration is fatal or reduces to a `P` shape or
   to an `I` shape (the table of Section 5.3);
4. if the corner moves **South** (the *retreat*), then the configuration is fatal unless
   `sigma(alpha) = towards` (Lemma 5.3), in which case it is the **standard travelling
   configuration**: the pair `{A,C}` marches rigidly South along the column, the lone
   robot `B` is frozen on that column two rows North of the trailer, and `B` has the
   leader's colour. (In the reading `sigma(alpha) = perpendicular` the outcome is a `P`
   configuration with a non-rigid pair, i.e. the `staircase` of Section 10, item 1, which
   this file does not close.)

*Proof.* We go through the four possibilities for the corner's move.

**(1) The corner moves West** (into `A`'s node `(−1,0)`); `A` must vacate it. The arm `B`
has the rule `tau(gamma)` (its view is "own `gamma`, one neighbour of colour `gamma` at
South"), and its move does not depend on `sigma(alpha)`. We first treat the three
readings of `tau(gamma)` that are not `Idle`; they matter only in the cell
`sigma(alpha) = away` and in the cell `sigma(alpha) = perpendicular`, since in the other
two cells the round is already illegal. We assume `sigma(alpha) = away`, so that `A`
moves to `(−2,0)` and the corner to `(−1,0)`.

* `tau(gamma) = towards`: `B` moves South into `(0,0)`, the corner's vacated node. The
  configuration after the round is the straight cluster `A(−2,0)` [alpha], `C(−1,0)`
  [gamma], `B(0,0)` [gamma]. Its two *ends* have *different* colours, so Theorem 6.1 of
  this report (which assumes the ends have the same colour) does **not** apply. The state
  is the "S2" straight cluster of the cluster report (its Lemma 5.5), whose outcome is
  "fatal or the travelling configuration": a legal continuation, not a fatal
  configuration. It is one of the branches left open in Section 10, item 3.
* `tau(gamma) = perpendicular`: `B` moves West to `(−1,1)` or East to `(1,1)`. With
  `B -> (−1,1)` the configuration is again an `L` shape of the present type (the corner
  `C`, the arms `A` of colour alpha and `B` of colour gamma): a legal continuation of the
  type left open in Section 10, item 3. With `B -> (1,1)` the pair `{A,C}` is in the row
  `y = 0` with `B` isolated at perpendicular distance 1: a **P-off** configuration whose
  pair is *not* rigid, because `sigma(alpha) = perpendicular`; that is the `staircase` of
  Section 10, item 1, which is also left open.
* `tau(gamma) = away`: `B` moves North to `(0,2)`. Then the pair `{A,C}` is rigid iff
  `sigma(gamma) = towards`, and in the other readings the configuration is all-isolated.
  So this reading is fatal, but again only after checking `sigma(gamma)`: with
  `sigma(gamma) = towards` the pair marches West rigidly and the frozen robot `B` sits at
  `(0,2)`, two rows North of the row 0, so the lone robot is at perpendicular distance 2
  from the line of a rigid pair: fatal by Lemma 3.3(b) of the cluster report; with
  `sigma(gamma) = away`, `perpendicular` or `Idle` the three robots are pairwise at
  distance `>= 2`: all-isolated, fatal by Theorem 1 of the structural report.

We now assume `tau(gamma) = Idle`, so that `B` stays at `(0,1)`.

* `sigma(alpha) = towards`: `A` moves to `(0,0)`, the corner's old node, and the corner
  moves to `(−1,0)`: the two **swap** the edge between `(−1,0)` and `(0,0)`: illegal.
* `sigma(alpha) = Idle`: `A` stays at `(−1,0)` and the corner moves into it: a
  **collision**.
* `sigma(alpha) = away`: `A` moves to `(−2,0)`; the result is `A` at `(−2,0)`, `C` at
  `(−1,0)` (adjacent, of different colours) and `B` at `(0,1)`, which is isolated and at
  perpendicular distance 1 from the row 0: a **P-off** configuration. We now look at
  `sigma(gamma)`:
  - `sigma(gamma) = towards`: the pair `{A,C}` is rigid and marches West along the row
    0; the frozen robot `B` sits at `(0,1)`, one row North of that line, and the foot of
    its perpendicular is `(0,0)`. The pair laps the row and meets `B` in a side meeting
    in which the corner is the arriving
    leader `A` (colour `alpha`) and the two arms are the trailer `C` (colour `gamma`) and
    the lone robot `B` (colour `gamma`): the two arms have the **same colour**, so that
    meeting is fatal by Theorem 5.1;
  - `sigma(gamma) = away`: `C` moves East into `(0,0)`, `A` moves West into `(−3,0)` and
    the frozen `B` is at `(0,1)`; so `C` and `B` are **adjacent and of the same colour
    `gamma`**, with `A` isolated (distances 3 and 4): a same-coloured pair with an
    isolated third robot, **fatal by Lemma 4.3** — and *not* the all-isolated
    configuration;
  - `sigma(gamma) = perpendicular`: the adversary chooses the side. If `C` goes North to
    `(−1,1)` it becomes adjacent to `B` (the same-coloured pair `{C,B}`, fatal by
    Lemma 4.3); if it goes South to `(−1,−1)` the configuration is all-isolated (the
    three robots are pairwise at distance `>= 2`). Both readings are fatal; only the
    second one is "all-isolated";
  - `sigma(gamma) = Idle`: `C` stays at `(−1,0)`, `A` moves West to `(−3,0)` (its rule
    is `sigma(alpha) = away`) and `B` is at `(0,1)`; the distances are then `2` (`A`-`C`),
    `2` (`C`-`B`) and `4` (`A`-`B`): all-isolated, fatal by Theorem 1 of the structural
    report.
* `sigma(alpha) = perpendicular`: the adversary chooses `A -> (-1,1)`: then `A` and `B` are
  adjacent and `C` is adjacent to `B`: an **`L` shape whose two arms have the same
  colour** — the corner is `A` (colour `alpha`) and the two arms are `C` and `B`, **both
  of colour `gamma`** — which is fatal by Theorem 5.1. (The other choice, `A -> (-1,-1)`,
  gives a `P-off` configuration whose pair is *not* rigid,
  because `sigma(alpha) = perpendicular`: that is the `staircase` of Section 10, item 1,
  which we leave open.) This analysis assumes `tau(gamma) = Idle`. With
  `tau(gamma) = towards` the arm `B` moves South into `(0,0)`, the corner's vacated
  node, and the resulting `L` shape has the corner `C` and the arms `A` (colour alpha)
  and `B` (colour gamma): the arms have *different* colours, so Theorem 5.1 does not
  apply and this is a legal continuation of the type left open in Section 10, item 3.
  With `tau(gamma) = perpendicular` the arm `B` moves sideways, and the outcome is
  either a collision (if `B` moves West into `A`'s node) or a `P` configuration with the
  non-rigid pair `{A,C}` (the `staircase` of Section 10, item 1); with
  `tau(gamma) = away` the arm `B` moves North to `(0,2)` and the outcome is again a `P`
  configuration with the non-rigid pair `{A,C}`.

> (Correction 3, referee report of 21 October 2026: the corner's West move never treated the
> rule `tau(gamma)` of the arm `B`; the three missing rows are added (two of them are legal
> continuations, listed in the statement of the theorem and in Section 10, item 3), and
> three cells are corrected (the `sigma(gamma) = away` row is a same-coloured pair, the
> `sigma(gamma) = perpendicular` row must say that the adversary chooses the side, and the
> distances and the labelling of two further cells were wrong).

**(2) The corner moves North** (into `B`'s node `(0,1)`); `B` must vacate it.
* `tau(gamma) = towards`: `B` moves to `(0,0)`, the corner's old node, and the corner
  moves to `(0,1)`: the two **swap**: illegal.
* `tau(gamma) = Idle`: `B` stays and the corner moves into it: a **collision**.
* `tau(gamma) = away`: `B` moves to `(0,2)`; then `C` (at `(0,1)`) and `B` (at `(0,2)`)
  are adjacent and have the **same colour** `gamma`, while `A` at `(−1,0)` is isolated
  (distance 2 and 3): a same-colour pair with an isolated third robot: **fatal** by
  Lemma 4.3.
* `tau(gamma) = perpendicular`: the adversary chooses `B -> (1,1)`: then `C` at `(0,1)`
  and `B` at `(1,1)` are adjacent and of the **same colour** `gamma`, with `A` isolated:
  **fatal** by Lemma 4.3. (The other choice, `B -> (-1,1)`, gives an `L` shape whose
  corner is `B` (colour `gamma`) with the arms `A` (colour `alpha`) at South and `C`
  (colour `gamma`) at East: the same type as the present one, with the arms interchanged,
  a symmetry of the square. The adversary does not take that choice: in an impossibility
  proof the adversary chooses, so the configuration is fatal in every reading.)

> (Correction 4, referee report of 21 October 2026: the statement of the theorem listed an
> exception for the reading `tau(gamma) = perpendicular` chosen towards the West; the
> exception is spurious, because the adversary chooses the other side, which is fatal. The
> statement now says "fatal", with the remark above.)

**(3) The corner moves East** (to `(1,0)`, away from `A`). Now `A` at `(−1,0)` and `B` at
`(0,1)` must move. The complete table is:

| `sigma(alpha)` (`A`) | `tau(gamma)` (`B`) | result |
|---|---|---|
| towards (`A -> (0,0)`) | towards | `B -> (0,0)`: **collision** with `A` |
| towards | away (`B -> (0,2)`) | the pair `{A,C}` at `(0,0)`, `(1,0)` and the lone `B` at `(0,2)`: a **`P` configuration** (the lone robot at perpendicular distance 2 from the row 0): *continue* (Section 10, item 3) — in the reading `sigma(gamma) = away` the pair is rigid (the trailer's rule is `towards`, the leader's is `away`) and the case is fatal by Lemma 4.1, in the readings `sigma(gamma) = towards` resp. `Idle` it is a swap resp. a collision, and in the reading `sigma(gamma) = perpendicular` the pair is not rigid: the `staircase` (Section 10, item 1) |
| towards | perpendicular | the adversary chooses `B -> (1,1)`: an `L` shape with the corner `C` at `(1,0)`, the arms `A` (West) and `B` (North): the same type as the present one, with the arms interchanged: *continue* |
| towards | `Idle` | `A` at `(0,0)`, `C` at `(1,0)`, `B` at `(0,1)`: an `L` shape whose two arms (`C` and `B`) have the **same colour** `gamma`: **fatal** by Theorem 5.1 |
| away (`A -> (-2,0)`) | towards (`B -> (0,0)`) | the pair `{B,C}` at `(0,0)`, `(1,0)` and the lone `A` at `(-2,0)`, on the row 0: the pair `{B,C}` is a **same-colour** pair (both of colour `gamma`) with the lone robot `A` isolated (distances 2 and 3): **fatal** by Lemma 4.3 |
| away | away | pairwise distances 3, 3, 4: **all-isolated** |
| away | perpendicular | the adversary chooses `B -> (-1,1)`: pairwise distances 2, 3, 3: **all-isolated** |
| away | `Idle` | pairwise distances 3, 3, 2: **all-isolated** |
| perpendicular | towards (`B -> (0,0)`) | the adversary chooses `A -> (-1,-1)`: the pair `{B,C}` is a **same-colour** pair (both of colour `gamma`) with the lone robot `A` isolated (distances 2 and 3): **fatal** by Lemma 4.3 |
| perpendicular | away | the adversary chooses `A -> (-1,-1)`, `B -> (0,2)`: pairwise distances 4, 3, 3: **all-isolated** |
| perpendicular | perpendicular | the adversary chooses `A -> (-1,-1)`, `B -> (-1,1)`: pairwise distances 2, 3, 3: **all-isolated** |
| perpendicular | `Idle` | the adversary chooses `A -> (-1,-1)`: pairwise distances 3, 3, 2: **all-isolated** |
| `Idle` (`A` stays) | towards (`B -> (0,0)`) | `A` at `(-1,0)`, `B` at `(0,0)`, `C` at `(1,0)`: three collinear: an **`I` shape** whose two *ends* have *different* colours: *continue* — the right reference is **Lemma 5.5 of the cluster report** (the straight cluster whose corner and one end share their colour: here the middle `B` and the end `C`), and *not* Theorem 6.1 of this report, which assumes the two ends to have the same colour |
| `Idle` | away | pairwise distances 2, 3, 3: **all-isolated** |
| `Idle` | perpendicular | the adversary chooses `B -> (-1,1)`: the pair `{A,B}` (adjacent, of different colours) and the lone `C` at `(1,0)`; the pair is not rigid (`A` is pinned), and whichever rule `sigma(gamma)` has, the configuration becomes all-isolated, a collision, or static: **fatal** |
| `Idle` | `Idle` | pairwise distances 2, 2, 2: **all-isolated** |

> (Correction 5, referee report of 21 October 2026: five cells of this table were wrong or
> under-described: the cell `(towards, away)` reduces to a `P` configuration (the pair is
> rigid only in the reading `sigma(gamma) = away`); the cells `(away, towards)` and
> `(perp, towards)` are same-coloured pairs, hence fatal by Lemma 4.3; the distances of two
> further cells were wrong; and the cell `(Idle, towards)` leads to an `I` shape whose two
> *ends* have different colours, so the right reference is Lemma 5.5 of the cluster
> report, not Theorem 6.1 of this one.)

**(4) The corner moves South** (to `(0,-1)`, away from `B`): this is the *retreat*. If
`sigma(alpha) = towards`, then `A` moves into the corner's vacated node `(0,0)` and the
result is the standard travelling configuration: the pair `{A,C}` (the trailer `A`, the
leader `C`) marches rigidly South along the column `x = 0`, and the lone robot `B` is
frozen at `(0,1)`, on that column, two rows North of the trailer. The other readings of
`sigma(alpha)` are fatal; see Lemma 5.3. ∎

**Lemma 5.3 (the retreat needs the trailer's rule "towards").** In the setting of
Theorem 5.2, if the corner moves South, then the configuration is fatal unless
`sigma(alpha) = towards`; in the reading `sigma(alpha) = perpendicular` the outcome is a
`P` configuration whose pair is not rigid (the `staircase` of Section 10, item 1), which
this file does not close.

*Proof.* We describe the **moves of the round in which the corner retreats**: the corner
`C` moves from `(0,0)` to `(0,−1)`, and `A` is at `(−1,0)` and `B` at `(0,1)` at the
beginning of that round. The positions after the round depend on `sigma(alpha)`, and the
rule of the arm `B` is `tau(gamma)`.

* `sigma(alpha) = towards`: `A -> (0,0)`; this is the standard travelling configuration
  (the pair `{A,C}` marches South along the column, `B` is frozen on the column two rows
  North of the trailer). Not fatal by itself.
* `sigma(alpha) = away`: `A -> (-2,0)`; then `C` at `(0,-1)` and `A` at `(−2,0)` are at
  distance 3, and `B` at `(0,1)` is at distance 2 from `C` and 3 from `A`: the
  **all-isolated configuration**: fatal by Theorem 1 of the structural report.
* `sigma(alpha) = Idle`: `A` stays at `(−1,0)`; then `A` is at distance 2 from `C` and
  2 from `B`, and `C` is at distance 2 from `B`: **all-isolated** — provided
  `tau(gamma) = Idle`, so that `B` stays at `(0,1)`. The reading `tau(gamma) = towards`
  has to be added: then `B` moves South into `(0,0)`, the corner's vacated node, and the
  configuration is an `L` shape of the present type (the corner `B` at `(0,0)`, the arms
  `A` of colour alpha at West and `C` of colour gamma at South) — a legal continuation,
  not the all-isolated configuration. (It is in fact fatal one round later: the new corner
  `B` applies `rho(gamma)`, and `C`, which applies `tau(gamma) = towards`, moves into the
  corner's vacated node, which is a swap if the corner moves into `C`'s node and a
  collision otherwise.)
* `sigma(alpha) = perpendicular`: the adversary chooses `A -> (-1,-1)`; then `A` at
  `(−1,−1)` and the corner `C` at `(0,−1)` are **adjacent** (distance 1), so the
  configuration is a `P` configuration (the pair `{A,C}` in the row `y = −1`, with `B`
  isolated at perpendicular distance 2), and the pair is *not* rigid, because
  `sigma(alpha) = perpendicular`: that is the `staircase` of Section 10, item 1, which
  the report leaves open. (The other side, `A -> (-1,1)`, makes `A` adjacent to `B`
  instead: again a `P` configuration.) So the claim "the configuration is fatal unless
  `sigma(alpha) = towards`" is **not** established for the perpendicular reading.

> (Correction 6, referee report of 21 October 2026: the setting line was only true in the case
> `sigma(alpha) = Idle`; the perpendicular cell was false (the two robots are adjacent:
> it is a `P` configuration, and the staircase, which is open); the `tau(gamma) = towards`
> reading of the `Idle` cell was missing; and the distance from `A` to `B` in the `away`
> cell is 3, not 4.)

**Corollary 5.4 (the side meeting has a unique outcome in the standard setting).** Suppose
the `L` shape arises at a *side meeting* in the sense of Theorem 4 of the structural
report: the corner is the **leader** `L` of a rigidly marching pair, the West arm is the
**trailer** `T` (so `sigma(c_T) = towards` and `sigma(c_L) = away`), and the North arm is
the frozen **lone** robot `Z`. Then:

* the corner's colour must differ from the trailer's: otherwise the two arms have the
  same colour and Theorem 5.1 applies. This is Part 1 of Theorem 4 of the structural
  report, now proved for the general `L` shape;
* the corner's move must be **South** (the retreat): West and North are illegal (a swap
  or a collision, Theorem 5.2 (1) and (2)) and East means "the pair continues straight",
  which is fatal by Theorem 3 of the structural report.

∎

---

## 6. The `I` shape (the head-on meeting)

**Setting.** Three collinear robots: `A` at `(-1,0)` (colour `alpha`), `M` at `(0,0)`
(colour `mu`), `B` at `(1,0)` (colour `beta`). `M` sees `A` at West and `B` at East (two
**opposite** neighbours); `A` sees `M` at East; `B` sees `M` at West.

**Theorem 6.1 (the `I` shape with two robots of the same colour is fatal).** Suppose
`alpha = beta`. Then PTE fails.

*Proof.* There are two cases.

*Case `mu != alpha.*` Then the two ends use the rule `sigma(alpha)` and the middle uses
`rho'''(mu)` (two opposite neighbours of the same colour, so the adversary may send the
middle robot in any of the four directions).
* `sigma(alpha) = towards`: both ends move into the middle's node: a **collision**.
* `sigma(alpha) = away`: the ends move to `(-2,0)` and `(2,0)`; the adversary makes the
  middle stay (or move sideways): the three are then pairwise at distance `>= 2`:
  **all-isolated**.
* `sigma(alpha) = perpendicular`: the adversary makes the ends diverge (to `(-1,1)` and
  `(1,-1)`): the middle is then at distance 2 from both ends and the ends at distance 2
  from each other: **all-isolated**. (If the middle moves as well, the distances are
  3, 3, 2: still all-isolated.)
* `sigma(alpha) = Idle`: the ends do not move; if the middle stays, nothing moves at all
  (three nodes visited); if the middle moves sideways, it is at distance 2 from both
  ends: **all-isolated**; if the middle moves **along the line**, it moves into the node
  of an end that does not move: a **collision**.

> (Correction 7, referee report of 21 October 2026: the coordinates of the perpendicular
> moves were wrong (a perpendicular move from `(-1,0)` goes to `(-1,±1)`, not to
> `(-2,1)`), and the case in which the middle moves along the line was missing: it is a
> collision, since the end it moves into does not move. The conclusions are unchanged.)

*Case `mu = alpha.*` All three robots have the same colour; the ends use `tau(alpha)` and
the middle uses `rho'''(alpha)`.
* If `rho'''(alpha) = Idle`: the middle stays; the two ends use `tau(alpha)`:
  * `tau(alpha) = towards`: both ends move into the middle's node: a **collision**;
  * `tau(alpha) = away`: the ends move to `(-2,0)`, `(2,0)`: **all-isolated**;
  * `tau(alpha) = perpendicular`: the adversary makes them diverge: **all-isolated**;
  * `tau(alpha) = Idle`: nothing moves: fatal.
* If `rho'''(alpha)` prescribes a direction, the adversary chooses it:
  * *West* (into `A`'s node): `A` must vacate it, and the reading of `tau(alpha)` decides:
    `towards` sends `A` to `(0,0)`, the middle's vacated node, while the middle moves to
    `(-1,0)`: the two **swap**; `Idle` leaves `A` in the middle's target: a
    **collision**; `away` sends `A` to `(-2,0)`, and then the same-colour pair `{A,M}`
    (adjacent) faces the isolated robot `B` (distance 3 and 4): **fatal** by Lemma 4.3;
    `perpendicular` sends `A` to `(-1,1)` or `(-1,-1)`, and again the same-colour pair
    `{A,M}` faces the isolated robot `B`: **fatal** by Lemma 4.3. The same holds for
    *East*.
  * *North* or *South* (sideways): say the middle moves to `(0,1)`. The two ends use
    `tau(alpha)`: `towards` sends **both** of them to `(0,0)`, the middle's vacated node: a
    **collision**; `away` sends them to `(-2,0)` and `(2,0)`, at distance 3 from the
    middle: **all-isolated**; `perpendicular` lets the adversary make them diverge, e.g.
    to `(-1,1)` and `(1,-1)`: then the middle is adjacent to the first end (a same-colour
    pair) and the second end is isolated: **fatal** by Lemma 4.3; `Idle` leaves them at
    `(-1,0)` and `(1,0)`, at distance 2 from the middle: **all-isolated**. ∎

**Theorem 6.2 (the head-on meeting).** Suppose the `I` shape arises at a *head-on
meeting*: the middle robot `M` is the **leader** `L` of a rigidly marching pair `{T,L}`,
the West arm `A` is the **trailer** `T` (`sigma(c_T) = towards`, `sigma(c_L) = away`),
and the East arm `B` is the frozen **lone** robot `Z`, whose colour is `c_L` (the leader's
colour; the other possibility, `c_Z = c_T`, is the subject of Section 10). Then:

1. the middle robot's view is V2o-diff ("own `c_L`, two opposite neighbours of
   *different* colours: `T` of colour `c_T` at West, `Z` of colour `c_L` at East"), so its
   move is forced by `rho''(c_L)`: `Idle` is a collision (the trailer moves into the
   leader's node), West is a swap (the trailer moves into the leader's node), East is a
   collision (the lone robot does not move), and the only possibility is the
   **perpendicular** move, whose side the adversary chooses;
2. the trailer moves into the vacated node of the leader;
3. the lone robot's rule is `tau(c_L)`, which in the standard chain (Theorem 7.1) is
   "`Idle` and change the colour", so it stays put and changes its colour to `c_T`;
4. the result is an `L` shape whose corner is the trailer `T` (colour `c_T`), with the
   arms the old leader `L` (of colour `c_L`: the bit of `rho''(c_L)` is "keep", so the
   leader keeps its colour) and the old lone robot `Z` (now of colour `c_T`, because it
   applied `tau(c_L)` = "`Idle` and change the colour"): the corner and one arm (the
   lone robot) share the colour `c_T`, i.e. the "case (ii)" of Theorem 5.2 with
   `gamma = c_T`;
5. in the next round the trailer moves towards the old leader (which has become the new
   leader of a new pair), the old leader moves away from it, and the old lone robot stays
   and changes its colour back: the new pair is `{T, Z}` (the trailer and the old lone
   robot) and it marches along the row in which the head-on meeting took place. This is
   phase (P5) of the spacing-3 pattern of the structural report.

*Proof.* (1) is Lemma 2.2, V2o-diff, together with the illegality of the two along-line
moves: West would put the leader on the trailer's node while the trailer moves into the
leader's node (a swap), and East would put the leader on the lone robot's node, which
does not move (a collision). Hence the perpendicular move, whose side the adversary
chooses (Lemma 2.2, V2o-diff, with the perpendicular choice belonging to the adversary).
(2) is `sigma(c_T) = towards` (the trailer moves into the node the leader vacated).
(3) is Theorem 7.1 below (in the standard chain the rule is fixed by the side meeting
that led here). (4) and (5) follow by inspecting the views after the meeting: the
trailer `T` now sees the old leader at a right angle (of colour `c_L`, the *other*
colour) and the recoloured lone robot at the other side (of colour `c_T`, the trailer's
own colour): the trailer's view is V2p-diff, its rule is `rho(c_T)`, which by Lemma F.4
of the colours report prescribes *towards the other-coloured neighbour*, i.e. towards
the old leader — which is also the only legal move; the
old leader sees the trailer of the other colour and moves away from it; and the lone
robot sees the trailer (now of its own colour `c_T`) and applies `tau(c_T) = "Idle` and
change the colour". ∎

> (Correction 8, referee report of 21 October 2026: points 4 and 5 had the colours of the two arms
> swapped: the old leader keeps the colour `c_L` and the lone robot takes the colour
> `c_T`; the conclusion of point 4 is unaffected, but the proof of point 5 has to be
> repaired, because the trailer's `V2p-diff` view then has the old leader of the *other*
> colour. The new pair of point 5 is `{T, Z}`.)

---

## 7. Item (O3a): the same-colour rule is not "`Idle`"

This is the branch left open by Theorem 4, Part 3 of the structural report.

**Theorem 7.1 (the same-colour rule).** Consider a side meeting in the standard setting
of Corollary 5.4: the pair marches East along the row `y = 0`, the trailer `T` (colour
`c_T`) is at `(x0−1,0)`, the leader `L` (colour `c_L`) is at `(x0,0)`, and the lone robot
`Z` (of colour `c_L`, by Corollary 5.4) is frozen at `(x0,1)`. Then:

* **round 1.** The lone robot's rule is `tau(c_L)`; the readings *towards* and *away* are
  fatal, and the readings "`Idle`" (with or without a colour change) and *perpendicular*
  are the only ones left (the *perpendicular* one is not closed here, Section 10).
* **round 2** (in the "`Idle`" branch). The lone robot's rule is now `tau(c_T)` and the
  trailer's rule is `rho''(c_T)`. If `tau(c_T) = "Idle` and change the colour" and
  `rho''(c_T) = Idle`, we obtain the **standard travelling configuration** of Theorem 8.1.
  Every other combination is fatal, with the single exception of the combinations in
  which the colour-change bit of `tau(c_T)` or of `rho''(c_T)` is "on" and the outcome is
  a legal `P`- or `I`-configuration (Section 10, item 4).

In particular, the reading "`Idle` without a colour change" for `tau(c_T)` is fatal, and
the reading *away* for `tau(c_T)` is fatal (Theorem 7.2 below); so the only reading of the
same-colour rule that is compatible with the standard chain is "`Idle` and change the
colour", except for the reading *perpendicular* for `tau(c_L)`, which we do not close
(Section 10, item 2).

*Proof.* *Round 1.* The leader retreats South to `(x0,−1)` (Corollary 5.4) and the
trailer moves East into `(x0,0)`. The lone robot's view is V1 ("own `c_L`, one neighbour
of colour `c_L` at South"), so its rule is `tau(c_L)`:

* `tau(c_L) = towards`: `Z` moves into `(x0,0)`, the trailer's node: a **collision**.
* `tau(c_L) = away`: `Z` moves North to `(x0,2)`; then the pair `{T,L}` marches South
  along the column `x0` and the lone robot `Z` is on that column, two rows North of the
  trailer. The pair laps the column and meets `Z` head-on: when the leader `L` arrives at
  `(x0,3)` (with the trailer at `(x0,4)` and `Z` at `(x0,2)`), the leader's view is
  V2o-diff ("own `c_L`, two opposite neighbours of *different* colours: the trailer
  `c_T` at North and `Z` of colour `c_L` at South"), so its move is forced by
  `rho''(c_L)`:
  - `Idle`: the leader stays and the trailer moves into its node: a **collision**;
  - *towards the trailer* (North): the leader moves to `(x0,4)`, the trailer's node, and
    the trailer moves South into `(x0,3)`: a **swap**;
  - *towards `Z`* (South): the leader moves to `(x0,2)`, `Z`'s node; `Z`'s view is V1
    ("own `c_L`, one neighbour of colour `c_L` at North") and `tau(c_L) = away`, so `Z`
    moves North to `(x0,3)`, the leader's vacated node — and the trailer, whose rule is
    `sigma(c_T) = towards`, moves South into the same node `(x0,3)`: a **collision**
    between `Z` and the trailer (and if `Z` did not move, a collision as well);
  - *perpendicular*: the adversary chooses East, say: the leader moves to `(x0+1,3)`;
    the three robots are then pairwise at distance `>= 2`: **all-isolated**.
  Every reading is fatal.
* `tau(c_L) = perpendicular`: `Z` moves sideways to `(x0±1,1)`; the result is the pair
  `{T,L}` at `(x0,0)`, `(x0,−1)` marching South along the column, with the lone robot
  `Z` at `(x0±1,1)`, i.e. at perpendicular distance 1 from the column but on a *different*
  column: a `P-off` configuration, which we do **not** close here (Section 10, item 2).
* `tau(c_L) = Idle`: `Z` stays at `(x0,1)`; we treat the two sub-cases below.

*Round 2, sub-case "`tau(c_L) = Idle` and the colour changes.*" Then `Z` stays at
`(x0,1)` and becomes of colour `c_T`. Round 2: the leader's view is V1 ("own `c_L`, one
neighbour of colour `c_T` at North"), so it moves away from the trailer, to `(x0,−2)`; the
lone robot's view is V1 ("own `c_T`, one neighbour of colour `c_T` at South"), so its
rule is `tau(c_T)`; and the trailer's view is V2o-diff ("own `c_T`, two opposite
neighbours of *different* colours: the leader `c_L` at South and `Z` of colour `c_T` at
North"), so its rule is `rho''(c_T)`. The four readings of `rho''(c_T)` are:

| `rho''(c_T)` | where `T` goes | outcome with `tau(c_T) = "Idle` and change the colour" |
|---|---|---|
| `Idle` | stays at `(x0,0)` | the pair `{T,Z}` at `(x0,0)`, `(x0,1)` of **different** colours (`c_T` and `c_L`), and the lone robot `L` at `(x0,−2)`, on the column: the **standard travelling configuration** (the new pair `{T,Z}` marches North along the column, the lone robot `L` is frozen two rows South of the trailer) |
| towards the leader (South) | `(x0,−1)` | the pair `{T,L}` marching South along the column and the lone `Z` at `(x0,1)` on the column: the **spacing-2 pattern** of the structural report, which is obstructed (it dies by a collision in its second cycle, Theorem 5 of the structural report as corrected by the referee) |
| towards `Z` (North) | `(x0,1)` | a **collision** with the lone robot `Z`, which does not move |
| perpendicular | `(x0±1,0)` | pairwise distances `>= 2`: **all-isolated** |

and the readings of `tau(c_T)` are:

| `tau(c_T)` | where `Z` goes | outcome (with `rho''(c_T) = Idle`) |
|---|---|---|
| "`Idle` and change the colour" | stays at `(x0,1)`, becomes `c_L` | the **standard travelling configuration** (the first row of the previous table) |
| "`Idle`" (no change) | stays at `(x0,1)`, stays `c_T` | the pair `{T,Z}` is now a **same-colour** adjacent pair (`c_T` and `c_T`) with the lone robot `L` isolated (distance 2 and 3): **fatal** by Lemma 4.3 |
| towards | `(x0,0)` | a **collision** with the trailer `T` |
| away | `(x0,2)` | pairwise distances 2, 2, 4: **all-isolated** (this is the branch of item (O3a), analysed in Theorem 7.2) |
| perpendicular | `(x0±1,1)` | pairwise distances 2, 2, 4: **all-isolated** |

(The two tables are to be read together: the reading `tau(c_T) = "Idle` and change the
colour" together with `rho''(c_T) = Idle` gives the standard configuration, and the
readings listed as fatal in one table remain fatal in the other, except where the
trailer's move changes the outcome; the exceptions are exactly the configurations in
which the trailer does not stay at `(x0,0)`, and they are listed in Section 10, item 4.)

*Round 2, sub-case "`tau(c_L) = Idle` and the colour does **not** change.*" Then `Z`
stays at `(x0,1)` and keeps the colour `c_L`. Round 2: the leader moves South to
`(x0,−2)` (as above); the lone robot's view is now V1 ("own `c_L`, one neighbour of
colour `c_T` at South"), so it moves away from the trailer, to `(x0,2)`; and the
trailer's view is V2o-**eq** ("own `c_T`, two opposite neighbours of the *same* colour
`c_L`"), so the adversary chooses the trailer's move:
* East or West: the trailer leaves the line; the three robots are then pairwise at
  distance `>= 2`: **all-isolated**. So this sub-branch is fatal;
* North: the trailer moves to `(x0,1)`, `Z`'s vacated node (`Z` moved North to
  `(x0,2)`); then the trailer `(x0,1)` and `Z` `(x0,2)` are adjacent and have the
  **same colour** `c_T`, and the leader at `(x0,−2)` is isolated: **fatal** by
  Lemma 4.3.
* South: the trailer moves to `(x0,−1)`, the leader's vacated node; the configuration is
  then the pair `{T,L}` marching South along the column with the lone robot `Z` at
  `(x0,2)`, on the column, three rows North of the trailer. We do **not** analyse this
  branch: it is one the adversary has no reason to take (the East and West readings
  already give the all-isolated configuration, which is the argument of Theorem 4, Part 3,
  of the structural report).

> (Correction 9, referee report of 21 October 2026: the "South" cell was argued with views that
> cannot occur (at the head-on meeting the leader sees two neighbours, and the trailer
> sees only the leader); the cell is no longer argued, the conclusion of the sub-case being
> obtained from the East and West readings. In the round-1 bullet `tau(c_L) = away`,
> *towards `Z`*, the outcome is a collision between `Z` and the trailer, not a swap.)

∎

**Theorem 7.2 (item (O3a): the branch "the same-colour rule is `away`" is fatal).**
Suppose the side meeting of Theorem 7.1 occurs and `tau(c_T) = away`. Then PTE fails.
Moreover the branch does **not** lead to a travelling pattern of sweep-line spacing 3:
it dies at the **first** head-on meeting, by a collision between the trailer and the lone
robot (or, depending on the other rules, earlier: to the all-isolated configuration, or to
a swap, or to a same-colour pair).

*Proof.* We are in the "`Idle`" branch of round 1 with the colour change (so that `Z` is
of colour `c_T` at the start of round 2), and `tau(c_T) = away`. (The case in which the
colour does **not** change in round 1 is disposed of by Theorem 7.1's second sub-case:
the adversary takes East or West for the trailer in round 2, which gives the all-isolated
configuration; in that case the lone robot's rule in round 2 is `sigma(c_L) = away` and
the same positions are reached, so the analysis below would apply as well.) At the end of
round 1
the configuration is `T` (colour `c_T`) at `(x0,0)`, `L` (colour `c_L`) at `(x0,−1)`,
`Z` (colour `c_T`) at `(x0,1)`.

*Round 2.* The leader's view is V1 ("own `c_L`, one neighbour of colour `c_T` at North"),
so it moves away, to `(x0,−2)`. The lone robot's view is V1 ("own `c_T`, one neighbour of
colour `c_T` at South"), and `tau(c_T) = away`, so `Z` moves North to `(x0,2)`. The
trailer's view is V2o-diff ("own `c_T`, two opposite neighbours of *different* colours:
the leader `c_L` at South and `Z` of colour `c_T` at North"), so its rule is
`rho''(c_T)`:
* *towards the leader* (South): the trailer moves to `(x0,−1)`, the leader's vacated
  node; the configuration is then the pair `{T,L}` marching South along the column, with
  the lone robot `Z` on the column, three rows North of the trailer — this is the
  configuration described in item (O3a) of the structural report. We analyse it below.
* *towards `Z`* (North): the trailer moves to `(x0,1)`, `Z`'s vacated node (`Z` moved
  North); then the trailer `(x0,1)` and `Z` `(x0,2)` are adjacent and have the **same
  colour** `c_T`, and the leader at `(x0,−2)` is isolated: **fatal** by Lemma 4.3.
* *perpendicular*: the adversary chooses East or West; the trailer leaves the line and
  the three robots are pairwise at distance `>= 2`: **all-isolated**: **fatal**.
* `Idle`: the trailer stays at `(x0,0)`; the three robots are then at `(x0,0)`,
  `(x0,−2)`, `(x0,2)`: pairwise distances 2, 2, 4: **all-isolated**: **fatal**.

So the only reading that is not immediately fatal is *towards the leader* (South), which
produces the configuration of item (O3a): the trailer `T` at `(x0,−1)`, the leader `L` at
`(x0,−2)`, the lone robot `Z` (colour `c_T`) at `(x0,2)`, on the column, three rows
North of the trailer.

*Now follow the pair.* The pair `{T,L}` is rigid and marches South along the column
`x = x0` (the trailer follows the leader). The lone robot `Z` is frozen at `(x0,2)`
(`pi(c_T) = Idle`, by Theorem 2, Part 4, of the structural report, applied to the pair `{T,L}`). The pair laps the
column and meets `Z` head-on: the leader `L` reaches `(x0,3)` (the trailer `T` is then at
`(x0,4)`, and `Z` is at `(x0,2)`). In that round:

* the leader's view is "own `c_L`, two **opposite** neighbours: the trailer `T` of colour
  `c_T` at North and `Z` of colour `c_T` at South": two opposite neighbours of the **same**
  colour, so the leader's rule is `rho'''(c_L)` and **the adversary chooses its move**
  (Lemma 2.2, V2o-eq: any of the four directions);
* the trailer `T` (colour `c_T`) sees **exactly one** neighbour, namely the leader `L`
  (colour `c_L`), so it applies `sigma(c_T) = towards` and moves into the leader's vacated
  node `(x0,3)`;
* the lone robot `Z` (colour `c_T`) also sees **exactly one** neighbour, namely the
  leader `L` (colour `c_L`), so it applies `sigma(c_T) = towards` as well and moves into
  the same node `(x0,3)`.

The trailer and the lone robot therefore land on the same node: a **collision** in the
meeting round itself. The leader's move (`rho'''(c_L)`, any of the four directions) is
irrelevant: whichever way the leader goes, the trailer and the lone robot collide.

*Variant: the colour-change bit of `tau(c_T) = away` is on.* Then `Z` becomes of colour
`c_L` at the end of round 2, and at the head-on meeting the leader's view is V2o-diff
("own `c_L`, two opposite neighbours of *different* colours: the trailer `c_T` at North
and `Z` of colour `c_L` at South"), so the leader's move is forced:
`Idle` is a collision (the trailer moves into the leader's node); *towards the trailer*
(North) is a swap (the trailer moves South into the leader's vacated node); *towards
`Z`* (South) is a collision (the lone robot does not move, its rule being
`tau(c_L) = "Idle` and change the colour"); *perpendicular* is **not** the all-isolated
configuration: the leader moves East (the adversary's choice), the trailer moves into
`(x0,3)` and the lone robot stays at `(x0,2)`, so the trailer and the lone robot are
**adjacent**, and the leader is isolated at perpendicular distance 1 from the column
`x = x0` of that pair: a `P-off` configuration (the mirror image of the side meeting of
Section 10, item 2), which this file does not close. The first three readings of the
variant are therefore fatal, and the fourth is an open branch. ∎

> (Correction 10, referee report of 21 October 2026: the analysis of the head-on meeting used views
> that cannot occur (neither the trailer nor the lone robot sees the other, so neither
> applies `tau(c_T)`); with the correct views the branch dies faster, by a collision
> between the trailer and the lone robot in the meeting round itself. The last cell of the
> Variant is a `P-off` configuration, not the all-isolated one.)

**Remark 7.3 (what item (O3a) would have needed).** The report conjectured that the
branch "the same-colour rule is `away`" leads to a pattern whose sweep-line spacing is 3.
The analysis above shows that the branch never gets to have a sweep line: the pair and
the lone robot stay on one column, and at the next head-on meeting the trailer and the
lone robot — both of colour `c_T`, both seeing exactly one neighbour (the leader, of
colour `c_L`), and both therefore applying `sigma(c_T) = towards` — move into the
leader's vacated node and collide. In particular the conjecture "the spacing is 3" is
**not** the right description of this branch; the branch is simply dead. ∎

> (Correction 11, referee report of 21 October 2026: the remark still described the old
> argument (the adversary colliding the leader with the lone robot, or turning the pair
> off the column); it is now adjusted to the argument of Theorem 7.2, in which the
> trailer and the lone robot collide in the meeting round itself.)

---

## 8. The standard patterns and the direction of the turns (item O4)

**Theorem 8.1 (the only surviving pattern).** If an execution of a correct algorithm
contains a side meeting and survives it, then from that meeting on the execution follows
the spacing-3 pattern of Definition 6.1 of the structural report (or its transpose), up
to the choice of the turn direction.

*Proof.* By Corollary 5.4 the corner retreats South; by Lemma 5.3 the trailer's rule is
`towards`, so the trailer follows; by Theorem 7.1 the lone robot's rule is "`Idle` and
change the colour", so it stays on the line and flips; the trailer's view in round 2 is
V2o-diff and its rule `rho''(c_T)` must be `Idle` (the alternatives are: *towards the
leader* (South), which produces the spacing-2 pattern, which is obstructed by Theorem 5
of the structural report as corrected by the referee; *towards `Z`* (North), a collision
with the lone robot, which does not move; *perpendicular*, the all-isolated
configuration). Hence the configuration after round 2 is: the trailer `T` at `(x0,0)`,
the old leader `L` at `(x0,−2)`, the lone robot `Z` at `(x0,1)` of colour `c_L`; the new
pair `{T,Z}` marches North along the column `x = x0` (the trailer follows the old lone
robot, which is now the leader), and the pair meets the old leader head-on when the
leader reaches `(x0,−3)`. Theorem 6.2 then applies and gives the pattern of Definition 6.1.
∎

**Theorem 8.2 (item (O4): the spacing is 3, for both turn directions).** In the pattern
of Theorem 8.1, the sweep lines are 3 apart, whatever side the adversary chooses at the
head-on meeting; in particular the spacing is never 1 and never 2.

*Proof.* The geometry is the one computed in Section 6.2 of the structural report, which
we repeat with the role rotation made explicit.

* The lone robot `Z` sits one row North of the sweep line `y = 0` (by construction of the
  side meeting).
* At the side meeting the leader `L` retreats **two** rows South: once at the meeting
  (South) and once in the next round (its rule "one neighbour of the other colour ⇒
  away" applies again, the trailer being now its neighbour). It lands at `y = −2`.
* The new pair `{T,Z}` marches North along the column `x = x0` and meets the old leader
  when the new leader stands at `y = −3`, i.e. **one** row South of the lone robot.
* That meeting is a head-on meeting; the pair turns (Theorem 3 of the structural report) and the new sweep line is
  the row of the new leader at that moment, i.e. `y = −3`.

So the sweep line drops by `2 + 1 = 3`. The **direction** of the turn (East or West) is
chosen by the adversary at the head-on meeting: by Theorem 6.2 the middle robot's view is
V2o-diff and its rule is a perpendicular move, of which the adversary picks the side.
The new sweep line is the row of the new leader *whatever* the side: the side only
determines the column in which the next transverse march takes place, not the row of the
sweep line. Hence the spacing is 3 in both cases.

It follows that the consecutive sweep lines are `y ≡ a (mod 3)`, and the transverse
marches all take place in one column; the visited set is contained in

> `S = { (x,y) : y ≡ a (mod 3) } ∪ { (x0,y) : y in Z_R }`,

a union of `R/3` complete rows and one complete column, which is a proper subset of `T`
whenever `3 | R` and `C >= 2` (and, for the transpose, whenever `3 | C`). This is
Theorem 5 of the structural report. ∎

**Remark 8.3 (the spacing is never 1, and never 2).** The two ingredients of the
computation above are each at least 1 and cannot be 0: the leader's retreat is at least
1 row (it must move away from the lone robot, and the retreat is forced), and the head-on
meeting happens at least one row beyond the lone robot (the leader must stop next to it,
since it cannot occupy its node). So the spacing is at least 2 in every pattern of this
family, and it is exactly 3 in the only surviving one. The branch of item (O3a), which
might have produced a different spacing, is fatal (Theorem 7.2), and the spacing-2
pattern dies by a collision in its second cycle (Theorem 5 of the structural report, as
corrected by the referee). ∎

---

## 9. Conclusions

**9.1 The exhaustive list of the four shapes and their obstructions.**

| shape | the views | what the adversary can force | outcome |
|---|---|---|---|
| all-isolated | three empty views | any direction for each non-pinned robot | **fatal** (Theorem 1 of the structural report) |
| P-line, P-off | pair: one neighbour; lone: none | the pair's role rules (`sigma`), the lone robot's rule (`pi`) | rigid travelling pair; the lone robot is frozen on the line or one row off it; if it is at perpendicular distance `>= 2`, **fatal** (Lemma 4.1) |
| I (three collinear) | the middle: two opposite neighbours; the ends: one neighbour | the middle's move is forced (V2o-diff) or free (V2o-eq) | two robots of the same colour: **fatal** (Theorem 6.1); the ends of different colours: the head-on meeting of Theorem 6.2 |
| L (three cells of a 2x2 block) | the corner: two perpendicular neighbours; the arms: one neighbour | the corner's move is forced if the arms have different colours, free (2 choices) if they have the same colour | the arms of the same colour: **fatal** (Theorem 5.1); the arms of different colours: the corner must retreat (Corollary 5.4), and the retreat needs the trailer's rule "towards" (Lemma 5.3) |

**9.2 Which branches are possible and which are obstructed.**

| branch | obstruction |
|---|---|
| the same-colour rule "towards" | collision (two robots on one node) |
| the same-colour rule "perpendicular" | all-isolated configuration (at a side meeting), or an open `P-off` configuration |
| the same-colour rule "`Idle` without a colour change" | a same-colour pair with an isolated third robot, or a collision |
| the same-colour rule "away" (item O3a) | all-isolated configuration, or a swap, or a same-colour pair, or the pair and the lone robot confined to one column |
| the corner of the `L` shape moves West | swap, collision, an `L` shape whose arms have the same colour, a same-colour pair with an isolated third robot, or (in the readings `tau(gamma) = towards` and `tau(gamma) = perpendicular`) a legal continuation: a straight cluster resp. an `L` shape of the present type (Section 10, item 3) |
| the corner of the `L` shape moves North | swap, collision, or a same-colour pair with an isolated third robot |
| the corner of the `L` shape moves East | collision, all-isolated, or a same-colour pair with an isolated third robot (or a `P`/`I` configuration, see Section 10) |
| the trailer's rule at the retreat is not "towards" | all-isolated configuration, or (in the perpendicular reading) a `P` configuration with a non-rigid pair: the `staircase` (Section 10, item 1) |
| the rule `rho''(c_T)` in round 2 of the side meeting is not "`Idle`" | collision, all-isolated, or the spacing-2 pattern (which dies by a collision in its second cycle) |
| the spacing-3 pattern | the visited set is `R/3` rows and one column: a proper subset when `3 | R` (or `3 | C` for the transpose) |

**9.3 What this adds to the structural report.** The structural report proves that an
algorithm whose execution follows a standard travelling pattern fails when `3 | R` and
`3 | C`, and it identifies the five open items (O1)-(O5). This file closes:

* **(O2)** the exhaustive list of the four shapes (Lemma 3.2) and the
  analysis of the `L` shape (Theorems 5.1, 5.2, Lemma 5.3, Corollary 5.4) and
  of the `I` shape (Theorems 6.1, 6.2), with the obstructions listed in Table 9.1. The
  analysis of the `L` shape is **not** exhaustive: the readings in which the arm `B`
  moves while the corner moves West, and the perpendicular reading of the retreat, lead
  to legal continuations (Section 10, items 1 and 3);
* **(O3a)** completely: the branch "the same-colour rule is `away`" is fatal
  (Theorem 7.2);
* **(O4)** completely for the patterns that survive: the spacing is 3, for both turn
  directions, and never 1 (Theorem 8.2).

**9.4 What is *not* proved.** Statement S of the structural report ("no algorithm
explores a `C x R` torus with `3 | C`, `3 | R`") is **not** proved by this file: the
reduction of *every* algorithm to the standard pattern is still incomplete (Section 10),
and items (O1), (O3b) and (O5) of the structural report are untouched.

---

## 10. The cases I could NOT close, and what would close them

1. **The `staircase` variant of the pair's rules.** Theorem 2 of the structural report
   shows that a rigid pair must have `sigma(c_T) = towards` and `sigma(c_L) = away`, but
   it does not rule out `sigma(c) = perpendicular` for one of the colours. In that case
   the two robots of the pair move as follows: the one with the rule "towards" takes the
   node of its partner, and the other moves sideways, so the pair turns by 90 degrees in
   every round and traces a staircase; the adversary can keep it inside a `2 x 2` block
   (the "bounded `2 x 2` block" of item (O2) of the structural report), unless the third
   robot interferes, in which case the configuration becomes an `I` or an `L` shape.
   *What would close it:* a proof that the `staircase` is always fatal (for instance by
   showing that the third robot always interferes fatally, or that the pair's `2 x 2`
   block cannot be maintained because of the colours). Note that the analysis of
   Sections 5 and 6 covers the `I` and `L` shapes that the staircase may lead to, but
   only for the colour assignments treated there.
2. **The branch `tau(c_L) = perpendicular` at a side meeting** (Theorem 7.1). Then the
   lone robot leaves the line sideways and the pair continues along the column with the
   lone robot one column over. If the pattern keeps the pair on that column, it is fatal
   by Lemma 4.2; but the next side meeting (which occurs when the pair reaches the foot
   of the lone robot's perpendicular) may turn the pair off the column, and we did not
   analyse that chain.
   *What would close it:* the analysis of the `L` shape for the colour assignment in
   which the lone robot's colour is the leader's colour and the lone robot stands on the
   *other* side of the pair's line — that is, Theorem 5.2 applied to the mirror image of
   the meeting of Theorem 6.2 — plus the geometry of the resulting sweep-line spacing.
3. **The `L` branches of Theorem 5.2 that lead to an `I` shape, to a `P` shape with the
   roles reversed, or to a legal continuation of the `L` shape itself** (the cells
   "P-line", "P-off" and "I shape" of the table of
   Section 5.2, and the readings `tau(gamma) = towards` and `tau(gamma) = perpendicular`
   of the corner's West move). These are legal continuations, not fatal configurations, and
   they must be
   analysed further (they are the "entering the pattern" problem of item (O1) of the
   structural report).
   *What would close it:* the analysis of the `I` shape with the lone robot's colour
   equal to the *trailer's* colour (we only did the head-on meeting with the lone robot
   of the leader's colour), and the analysis of the `P` configurations in which the two
   members of the pair have the roles reversed with respect to the colours (i.e. the
   trailer's colour is the leader's colour of the standard chain), and the analysis of
   the two new readings of the corner's West move (a straight cluster, resp. an `L` shape
   of the present type).
4. **The colour-change bits of the rules `tau`, `rho''`, `rho'''` and of the `Idle`
   variant of `pi`.** Observation 2.3 shows that `sigma` and `rho` must not change the
   colour. We did not check the others systematically; in Theorem 7.1 the two tables of
   round 2 are correct for the "no colour change" reading, and the cases in which the
   trailer does not stay at `(x0,0)` may become legal configurations when the bit is on
   (they are listed as "open" in the tables). This is item (O3b) of the structural
   report.
   *What would close it:* a systematic check of the 14 rules with their colour-change
   bits, i.e. the full case analysis on rule tables that item (O2) of the structural
   report asks for.
5. **The head-on meeting with the lone robot of the trailer's colour** (`c_Z = c_T`).
   We did not close it. (It cannot be reached from the standard chain, because the lone
   robot's colour is the leader's colour at every side meeting — Theorem 7.1 — but it
   could be reached from one of the open branches above.)
   *What would close it:* the analysis of Theorem 6.2 with `c_Z = c_T`, in which the
   lone robot's view is V1 with the *other* colour, i.e. the rule `sigma(c_T) = towards`
   sends it into the leader's vacated node, producing a rigid line of three robots
   (which we expect to be fatal, because the visited set would then be contained in one
   row, but we have not proved it).
6. **Items (O1), (O3b) and (O5) of the structural report** (entering the pattern from an
   arbitrary configuration; the colour changes attached to the other rules; the first
   meeting) are out of scope here and untouched.

---

## 11. Computer checks

I ran **one** small script (about 150 lines, a few seconds of CPU on one core; it is not
part of the repository) that implements the model of Section 1 directly: the `D_4` action
on views, the rule table applied content-wise, the enumeration of the frames (so that the
adversary's choices come out of the machinery), and the legality test (collision, swap).
It was used for three checks, and **no output of it is used as a step of any proof**:

1. **The `L` shape with the arms of the same colour** (Theorem 5.1). The script enumerates
   all the one-round outcomes of the `L` shape for the rule assignments
   `sigma(alpha) in {Idle, towards, away, perpendicular}`,
   `rho'(gamma) in {Idle, towards one of the arms, away from both}` and
   `tau(alpha) in {Idle, towards, away, perpendicular}`, and prints the resulting
   configurations. For `sigma(alpha) = away` and `rho'(gamma) = towards one of the arms`
   the two outcomes are exactly the two configurations predicted in the proof: the pair
   `{A,C}` adjacent with the lone robot `B` at perpendicular distance 2 from the pair's
   line (the "confined lone robot" of Lemma 4.1), reached by the two choices of side for
   the corner. For `sigma(alpha) = perpendicular` the two outcomes are the divergent ones
   (all-isolated). The other assignments give a collision or the all-isolated
   configuration, as claimed.
2. **The head-on meeting and the standard pattern** (Theorem 6.2, Theorem 8.1). With the
   rule table of `Algorithm B` (the 9 rules of `search/torus/algB.preset`, which is the
   table displayed in Section 6.3 of the structural report), started from the side-meeting
   configuration `T` (colour 1) at `(x0−1,0)`, `L` (colour 2) at `(x0,0)`, `Z` (colour 2)
   at `(x0,1)`, the trace reproduces the pattern of Theorem 8.1 exactly: round 1 the
   leader retreats South and the lone robot flips, round 2 the leader retreats again and
   the trailer stays (the rule `rho''` is `Idle`), then the pair `{T,Z}` marches North
   along the column while the old leader stays frozen, then the head-on meeting turns the
   pair, and the sweep lines are `0, 6, 3, 0, ...` on the `6 x 9` torus, i.e. **3 apart**,
   the visited set being the rows `≡ 1 (mod 3)` together with the column `0`. Running the
   same trace with the *other* choice of the turn direction gives the same sweep lines.
3. **Item (O3a)** (Theorem 7.2). With the *same* table but with the rule `tau(1)` changed
   from "`Idle` and change the colour" to "`away`", the trace from the side-meeting
   configuration is: round 1: the leader retreats South, the trailer moves East, the lone
   robot flips; round 2: the leader retreats again, the lone robot moves North (the
   "`away`" rule) and the trailer **stays** (the rule `rho''` is `Idle`); the resulting
   three robots are at `(x0,0)`, `(x0,−2)`, `(x0,2)`, whose pairwise distances are
   2, 2 and 4: the **all-isolated configuration**, exactly as Theorem 7.2 predicts. The
   trace then stays frozen (all three robots are pinned), so the visited set is five nodes.

---

## 12. Confidence

* **The model, the view classification (Lemma 2.2), the classification of the shapes
  (Lemma 3.2) and the completeness argument (Remark 3.3):** high confidence (95%). They
  are direct computations, and Lemma 3.2 was checked against the trace of Section 11.
* **The `L`-shape analysis (Theorems 5.1, 5.2, Lemma 5.3, Corollary 5.4):** confidence
  80%. The case analysis is **not** exhaustive for the `L` shape: the corner's move has
  five possibilities and each arm's rule five, and each branch is followed to a
  collision, a
  swap, the all-isolated configuration, a same-colour pair, or a `P`/`I` configuration
  that is explicitly marked as "continue" — but the rule of the second arm was missing in
  two of the four branches of the corner's West move, and the two branches that it adds
  are legal continuations (see the corrections in Section 5.2 and Section 10, item 3).
  The risk is a slip in one of the many
  distance computations; the two most delicate ones (the `sigma(alpha) = away` branch of
  Theorem 5.1 and the "corner moves East" table of Theorem 5.2) were checked with the
  script of Section 11.
* **The `I`-shape analysis (Theorem 6.1) and the head-on meeting (Theorem 6.2):**
  confidence 80%. Theorem 6.1 is a complete case analysis; Theorem 6.2 relies on the
  colour bookkeeping of the meeting and was confirmed by the trace of Section 11.
* **Item (O3a) (Theorem 7.2):** confidence 90% for the conclusion "the branch is
  fatal". The first two rounds of the branch are forced and were confirmed exactly by
  the trace of Section 11 (the all-isolated configuration appears at round 2 when the
  rule `rho''` is `Idle`, as the proof says); the end of the branch is now a single
  argument: at the first head-on meeting the trailer and the lone robot — both of colour
  `c_T`, both seeing exactly one neighbour — both apply `sigma(c_T) = towards` and move
  into the leader's vacated node, so they collide. The residual risk is a slip in the
  colour bookkeeping of that meeting.
* **Item (O4) (Theorem 8.2):** confidence 90%. The computation is elementary geometry and
  it was confirmed by the trace of Section 11 with both choices of the turn direction
  (the sweep lines are `0, 6, 3, 0` in both cases).
* **Statement S in full:** **still not proved.** The reduction of an arbitrary correct
  algorithm to the standard pattern requires the items listed in Section 10; in
  particular the `staircase` variant of the pair's rules (item 1 of Section 10) is a
  genuine hole. I would not claim more than "the report's mechanism is closed for the
  standard chain, the branch (O3a) is dead, and the spacing of the only
  surviving pattern is 3 whatever the turn direction".
