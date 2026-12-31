# Clusters on the torus: item (O1) of `proof/torus-two-colours-structural.md`

> **Refereeing (21 October 2026).** This report was read by a second agent; the review is
> `proof/torus-two-colours-cluster-review.md`, and it is worth reading before using this
> report. The verdict is "correction needed, substantial but local": the classification of
> Section 2 is right and complete, all 144 outcome tags of the two tables are achievable and
> correct, and the hand-off traces reproduce exactly. But the review lists **twelve**
> corrections, of which these matter most:
>
> * one cell of the `B2` table mis-identifies the corner of the successor cluster, and so
>   hands off to a state that is never analysed;
> * hand-off (vi) claims a collision in three rounds that cannot happen (the rule
>   prescribed for the lone robot in round 3 is a `perp` rule, so it may not move onto its
>   neighbour's line); the state is nevertheless fatal, by a four-round cycle that the
>   review gives explicitly;
> * the three "the three robots become pairwise non-adjacent" steps in Lemmas 3.3(a),
>   3.3(b) and 3.4 are false as stated (the conclusions survive, but the arguments have to
>   be redone);
> * **Theorem 2's "at most four rounds" is not established once colour actions are
>   allowed**, and its "single residual case" caveat does not cover this.
>
> Theorem 2 is also used, in its strong form "whatever the colour-change bits", by
> `proof/torus-two-colours-final.md`; that strong form is **not** established by this
> report. It is the hole in the chain, and it is described in
> `proof/torus-two-colours-status.md` §3.

Companion file to `proof/torus-two-colours-structural.md` (the main report) and
`proof/torus-two-colours-structural-review.md` (the referee's report). It does **not**
modify either of them. It addresses **one** of the open items of the main report,
Section 7:

> **(O1) Entering the pattern.** An execution may start in a configuration that is *not* a
> travelling configuration: an `L`-shaped cluster or an `I`-shaped cluster. One must show
> that either such a configuration is fatal, or that the execution reaches a travelling
> configuration in finitely many rounds.

The brief for this file asked for a classification of the configurations of three robots by
their adjacency graph, and for a hand case analysis of the "cluster" types. This file does
that, and it also corrects one point of the brief (Section 2.1, Theorem 1) and one point of
the main report (Lemma 3.4 below).

**Notation.** The algorithm is denoted `Alg`, the robots are denoted `W`, `E`, `M` (the west
end, the east end and the middle robot of a straight cluster) and `W`, `N`, `K` (the west
end, the north end and the corner of a bent cluster), and the outcome tags of Section 2.4
are `x`, `A`, `B`, `B*`, `B+`, `F`, where `A` and `B` mean "Type A" and "Type B" of
Section 2.1 and `F` means "the cluster is frozen".

**What this file establishes.**

* The classification of the configurations of three robots by adjacency graph
  (**Theorem 1**), including the fact that the fourth graph-theoretic type (three pairwise
  adjacent robots) **does not exist** on a torus with `C, R >= 4`, because the torus graph
  is triangle-free. The geometric shape the brief calls "Type D" (three cells of a `2 x 2`
  block) is exactly the "bent" case of Type C; it is analysed here.
* Four general lemmas (**Lemmas 3.1-3.4**) that are used throughout: a rigidly marching
  cluster is fatal; a frozen cluster is fatal; a lone robot at distance `>= 2` from the
  line of an adjacent pair is fatal; a same-coloured adjacent pair is fatal.
* A complete hand case analysis of the four "symmetric" cluster states
  (**Lemmas 5.1-5.4**): a straight or bent cluster in which the two *ends* of the path
  share their colour, or in which all three robots share their colour, is **fatal**.
* A complete hand case analysis of the two "asymmetric" cluster states
  (**Lemmas 5.5-5.6**), i.e. the cases in which the two *adjacent* robots of the path share
  their colour. Each of the `5 x 4 x 4` (bent) and `4 x 4 x 4` (straight) rule assignments
  is analysed by hand, and the analysis closes:

> **Theorem 2 (main result).** Let `Alg` be an algorithm for three robots with two colours
> on a `C x R` torus with `C, R >= 6` (in particular with `3 | C` and `3 | R`), and let a
> *cluster* configuration (a path of three robots: straight or bent) be reached in an
> execution of `Alg`. **Assume that no rule of `Alg` carries a colour change** (the
> regime analysed in Section 5; see the remark below for the other regime). Then the
> adversary has a strategy such that within at most **four
> rounds** one of the following holds:
>
> 1. the three robots become pairwise non-adjacent (Type A) — then `Alg` does not solve PTE
>    (Theorem 1 of the main report);
> 2. two robots collide or swap — then `Alg` is not a legal algorithm;
> 3. the three robots are confined to a finite set of nodes from then on — then `Alg` does
>    not solve PTE;
> 4. the configuration is of **Type B**: an adjacent pair of *differently coloured* robots
>    and a lone robot that lies on the line of the pair or at perpendicular distance `1`
>    from it. This is exactly the "travelling configuration" of Theorem 2 of the main
>    report, to which Theorem 2 (rigid travelling pair) and then Theorems 3-4 (the
>    meeting) apply.
>
> In case 4 the conclusion is *conditional* in one respect: if the adjacent pair has the
> **same** colour, the configuration is fatal by Theorem 2, Part 1 of the main report,
> **unless** the rule for the view "own colour `c`, one neighbour of colour `c`" is
> "`Idle` **and** change the colour" — the open item (O3b) of the main report. The
> analysis below is explicit about this one residual case. (Under the hypothesis above
> the exception cannot occur, since no rule changes a colour; the colours report's
> Lemma B closes it in the regime in which both same-colour rules are "`Idle` and change
> the colour", and the general case is still open: Section 7, item 1.)
>
> **Remark (the regime with colour actions).** If colour actions are allowed, the
> *outcomes* of the analysis are unchanged (Section 6): the successor of a `B+` line, of
> a march and of a frozen state is again one of the states of Sections 5.1-5.6, whose
> analysis continues. The bound "within at most four rounds" is however **not**
> established in that regime: the analysis then has to be iterated, and this report does
> **not** prove that the iteration terminates. The bound of Theorem 2 is therefore stated
> for the regime in which no rule carries a colour change.
>
> > (Correction 10, referee report of 21 October 2026: the "at most four rounds" bound was
> > not established once colour actions are allowed — a frozen state whose colours change
> > may leave the "frozen" regime, and a march whose colours change may land in a state
> > whose own successor is a march again — so the bound is now stated under the hypothesis
> > that no rule carries a colour change, and what remains open is the termination of the
> > iteration in the general regime.)

**What this file does not establish.** It says nothing about the outcome of the Type B
configurations it reaches (that is items (O2)-(O5) of the main report), and in particular
it does **not** prove Statement S of the main report. Section 8 says exactly what is
missing.

**No computer search was used as an argument.** The only computation is a small
checker (`search/torus-two-colours-cluster/check_tables.py`, 200 lines, a few seconds on
one core) that re-does the *arithmetic* (adjacency, distances, collisions, swaps) of each
line of the hand tables of Section 5; it found two slips in my hand tables, which are
corrected below. The argument is the tables and the traces.

---

## 1. The model

Fix `C, R >= 6`. The torus is `T = Z_C x Z_R`; write `v(i,j)` for the node in column `i`
and row `j` (indices mod `C` and mod `R`). The four *directions* are
`E = (1,0)`, `N = (0,1)`, `W = (-1,0)`, `S = (0,-1)`.

**Robots.** There are exactly three robots, each with a light of colour in `{1,2}`. A
*configuration* is a set of three pairs `(p, c)` with distinct nodes `p`, the colour `c`
being the colour of the robot at `p`. Two configurations are *equal* if they have the same
positions and the same colours. *Exclusivity*: no two robots may occupy the same node, and
no two robots may traverse the same edge in opposite directions in the same round ("no
swap"); a configuration or a round that violates either rule is *illegal*.

**Rounds (FSYNC).** In each round, simultaneously for all three robots:

1. *Look.* A robot at `p` sees the **view** `v(p)`: the five nodes `p, p+E, p+N, p+W, p+S`,
   each labelled with the colour of the robot standing there, or `0` ("empty"). The robot
   also sees its own colour. There are no towers and no obstructions.
2. *Compute.* The robot outputs a pair `(d, c')` where `d` is one of `{E,N,W,S,Idle}` and
   `c'` is its new colour. The rule is a *transition function* `T : Views -> {Idle,E,N,W,S}
   x {1,2}`, the same table for all three robots. A robot's decision depends on its view
   only.
3. *Move.* The robot moves one step in direction `d` (or stays if `d = Idle`) and its light
   becomes `c'`.

**Orientation (no chirality, self-inconsistent).** The view a robot perceives is `f(v(p))`
for an element `f` of the dihedral group `D_4` (4 rotations, 4 reflections) of the square,
centred at the robot. The adversary picks `f` **independently for each robot in each
round**. The robot computes `d = T(f(v(p)))` and the **global** move is `f^{-1}(d)`.

**Equivariance.** As in the main report (Lemma 2 there), we may assume that the rule table
is `D_4`-equivariant, i.e. defined on one representative of each `D_4`-orbit of views and
extended by the group action. Then for a global view `v` with stabiliser `Stab(v)`, the set
of global moves the adversary can force is the `Stab(v)`-orbit of the prescribed move; in
particular the move is **forced** if `Stab(v)` is trivial, and otherwise the adversary has
a genuine choice. (We use this only through the concrete table of Lemma 2.1 below.)

**PTE.** `Alg` solves perpetual torus exploration on `T` if in **every** execution of `Alg` on
`T`, every node of `T` is occupied infinitely often. To show that `Alg` does *not* solve PTE
it suffices to exhibit **one** execution in which some node is occupied only finitely
often, or in which the visited set is contained in a proper subset of `T`.

**Initial configurations.** As in the main report, every configuration reachable from an
initial configuration is a legal initial configuration, so an impossibility proof may start
from any reachable configuration.

### 1.1 What is used from the main report

We use, without re-proving them:

* **Theorem 1 (isolation trap)** of the main report: if the three robots are ever pairwise
  non-adjacent, the adversary can keep the visited set inside three rows, so `Alg` does not
  solve PTE. (Its proof needs `C, R >= 5`; we have `C, R >= 6`.)
* **Theorem 2, Part 1** of the main report: in a configuration consisting of an adjacent
  pair `{T,L}` and a lone robot `Z` adjacent to neither, the pair `T, L` cannot have the
  same colour in a correct algorithm: such a pair is fatal. (A caveat about the colour
  action of that rule is recorded in Lemma 3.4 below; the main report's proof of this
  part glosses over it.)
* **Theorem 2, Parts 2-4** of the main report: in such a configuration, a correct algorithm
  has the pair travelling rigidly, the lone robot frozen, and the lone robot on the line of
  the pair or at perpendicular distance `1` from it. We only use the *converse* direction of
  Part 4 (a lone robot at distance `>= 2` is fatal), and we re-prove it, because the
  main report's proof of it uses the rigidity of the pair (Part 3), which is only derived
  under the hypothesis that the pair is rigid in the current round.

### 1.2 The six view types and the adversary's freedom (Lemma 2.1)

We reproduce the classification of view *shapes* that the main report proves in its Lemma 1,
because the case analysis below is organised by it. Write `S` for the set of occupied
neighbours.

| # | occupied neighbours | their colours | `|Stab|` | orbits of the four directions |
|---|---|---|---|---|
| 0 | none | – | 8 | one orbit `{E,N,W,S}` |
| 1 | one, in direction `d` | any | 2 | `{d}`, `{-d}`, `{the two perpendicular}` |
| 2 | opposite (`d`,`-d`) | **different** | 2 | `{d}`, `{-d}`, `{the two perpendicular}` |
| 2 | opposite | **equal** | 4 | one orbit `{E,N,W,S}` |
| 2 | perpendicular | **different** | 1 | all four singletons: **the move is forced** |
| 2 | perpendicular | **equal** | 2 | `{d_1,d_2}`, `{-d_1,-d_2}` |

**Notation for rules.** For a rule we write the *move* first and, when it matters, the
*colour action* (`keep` or `flip`) afterwards; the colour action is discussed in
Section 6.

* a robot with **no** occupied neighbour: the rule prescribes `Idle` (the robot does not
  move) or a move (the adversary then picks any of the four directions);
* a robot with **one** occupied neighbour (in direction `d`): the rule prescribes
  `towards` (the move `d`, forced), `away` (the move `-d`, forced), `perp` (one of the two
  perpendicular directions, the adversary's choice), or `Idle`;
* a robot with **two perpendicular** occupied neighbours of **different** colours: the move
  is **forced**; the rule prescribes `to_self` (towards the neighbour of its own colour),
  `to_other` (towards the other-coloured neighbour), `from_self`, `from_other`, or `Idle`;
* a robot with **two perpendicular** occupied neighbours of the **same** colour: the rule
  prescribes `to_any` (towards one of them, the adversary's choice of which), `from_both`
  (away from both, the adversary's choice of which), or `Idle`;
* a robot with **two opposite** occupied neighbours of **different** colours: the rule
  prescribes `to_self`, `to_other`, `perp`, or `Idle` (the along-line moves are forced);
* a robot with **two opposite** occupied neighbours of the **same** colour: the rule
  prescribes `Idle` or a move (the adversary picks any of the four directions).

### 1.3 A convention about symmetry

The rule table is `D_4`-equivariant, so the *local* analysis of a configuration is
insensitive to the symmetries of the square: a configuration and its image under a
rotation or a reflection of the square have the same analysis, with the rules transported
according to the equivariance. We use this constantly. Two remarks:

* a 90-degree rotation of the square is **not** an automorphism of `Z_C x Z_R` unless
  `C = R`. We therefore use the square symmetries only for *local* statements (which
  configuration type is produced, whether a collision occurs, ...); every *global*
  conclusion we draw (a cluster confined to finitely many nodes; a cluster confined to one
  row) is checked with explicit positions in the actual frame;
* the reflection `(x,y) |-> (-x,y)` **is** an automorphism of `Z_C x Z_R` and interchanges
  the two ends of a straight cluster, so the two colour patterns "the west end and the
  middle share a colour" and "the east end and the middle share a colour" are equivalent;
  we say "the two adjacent robots of the path share a colour" and choose the frame freely.

---

## 2. The classification of the configurations of three robots

### 2.1 The four adjacency graphs

Let `G` be the graph on the three robots in which two robots are joined when they stand on
adjacent nodes. `G` is a graph on three vertices, so it is one of: the empty graph, one
edge, a path of two edges, or a triangle.

**Theorem 1 (the classification).** Let `C, R >= 4`. In every configuration of three
robots on the `C x R` torus the adjacency graph `G` is one of

* **Type A**: the empty graph (the three robots are pairwise non-adjacent);
* **Type B**: exactly one edge (an adjacent pair and a third robot adjacent to neither);
* **Type C**: a path of two edges (the three robots form a connected cluster of three
  nodes). The path is either **straight** (the three robots on one line) or **bent** (they
  occupy three cells of a `2 x 2` block);
* **Type D**: a triangle (three pairwise adjacent robots).

Moreover, **Type D does not occur** when `C, R >= 4`.

*Proof.* The first three assertions are the enumeration of the graphs on three vertices.
For the last: the torus graph is triangle-free. Indeed, the neighbours of `v(0,0)` are
`v(1,0), v(-1,0), v(0,1), v(0,-1)`; two of them are adjacent only if their difference is
`(±1,0)` or `(0,±1)`: `v(1,0)` and `v(0,1)` differ by `(1,-1)` (not adjacent for `C, R >=
4`), `v(1,0)` and `v(-1,0)` differ by `(2,0)` (adjacent only if `C = 3`), and
`v(0,1)`, `v(0,-1)` differ by `(0,2)` (adjacent only if `R = 3`). Hence no triangle
exists, and with it no Type D. ∎

**Correction to the brief.** The brief describes Type D as "all three pairwise adjacent: an
L of three cells of a `2 x 2` block". The two descriptions are inconsistent: three cells
of a `2 x 2` block form a *path*, not a triangle (the two cells at the ends of the L are at
graph distance `2`), so the shape the brief calls "Type D" is exactly the *bent* case of
Type C, and the adjacency-graph type "three pairwise adjacent robots" is empty. Both
readings are covered: the bent cluster is analysed in full in Section 5, and the
impossibility of the triangle is proved above.

### 2.2 The two shapes of Type C

In a Type C configuration the three robots occupy three nodes `p - q - r` of a path, with
`q` the middle of the path. Two shapes occur:

* **straight**: `p, q, r` lie on one line (a row or a column of the torus). Then `p` and
  `r` are at distance `2`, and the *ends* are `p` and `r`.
* **bent**: `p, q, r` occupy three cells of a `2 x 2` block, `q` being the corner of the
  L. Then again `p` and `r` are at distance `2`.

In both shapes we call `p` and `r` the **ends** and `q` the **corner** (in the straight
case the "corner" is the middle robot; it is the only robot that sees two others). The
middle robot sees the two others at *opposite* directions (straight) or at *perpendicular*
directions (bent); each end sees exactly one other robot.

**Observation 2.1 (what each robot sees).**

| shape | the corner sees | an end sees |
|---|---|---|
| straight | two **opposite** occupied neighbours | one occupied neighbour |
| bent | two **perpendicular** occupied neighbours | one occupied neighbour |

In both shapes the two ends are **not** adjacent to each other (their distance is `2`).

### 2.3 The colour patterns

With two colours and three robots, two of them share a colour. In a Type C configuration
there are exactly three colour patterns, up to the symmetry of Section 1.3:

* **all three the same colour**;
* **the two ends have the same colour** (and the corner the other colour);
* **the two adjacent robots of the path have the same colour** (the corner and one end),
  and the other end has the other colour.

We call these **S1/S3/B1/B3** (all same / ends same) and **S2/B2** (adjacent same), the
letter giving the shape. In the straight case the "ends" are the west and east robots and
the "corner" is the middle one; in the bent case we put the *same-coloured* end `W` and the
*other* end `N` at the west and north positions and the corner `K` in between.

The first four patterns are analysed in Section 5.1-5.4, the last two in Sections 5.5-5.6.

### 2.4 The outcome tags used below

| tag | meaning | why it is fatal (or not) |
|---|---|---|
| `x` | a collision or a swap occurs | the algorithm is not legal |
| `A` | the three robots become pairwise non-adjacent | Theorem 1 of the main report |
| `F` | the three robots are confined to a finite set of nodes | the visited set is finite, so PTE fails |
| `B*` | Type B, and the lone robot is at perpendicular distance `>= 2` from the line of the pair | Lemma 3.3 below |
| `B+` | Type B, and the pair has two robots of the same colour | Theorem 2, Part 1 of the main report (Lemma 3.4 below), subject to the caveat of Lemma 3.4 |
| `B` | Type B, the pair differently coloured, the lone robot on the line of the pair or at perpendicular distance `1` | not fatal: the travelling configuration of Theorem 2 of the main report |
| `S2(.)`, `B2(.)` | the configuration becomes another Type C configuration; the argument continues in the state indicated | see Sections 5.5-5.6 |

---

## 3. Four general lemmas

Throughout, `Alg` is an algorithm that is *supposed* to solve PTE, and we exhibit an
execution that refutes it.

### Lemma 3.1 (a rigidly marching cluster is fatal)

*If in an execution of `Alg` the three robots are, from some moment on, translated by the
same non-zero vector in every round, then `Alg` does not solve PTE.*

*Proof.* The vector is one of `(±1,0), (0,±1)`. If it is horizontal, each robot keeps its
row for ever, so the visited set is contained in the union of at most three rows, a proper
subset of `T` (as `R >= 4`). If it is vertical, the visited set is contained in the union
of at most three columns, again a proper subset (`C >= 4`). ∎

### Lemma 3.2 (a frozen cluster is fatal)

*If in an execution of `Alg` the three robots occupy three fixed nodes from some moment on,
then `Alg` does not solve PTE.*

*Proof.* The visited set is contained in those three nodes. ∎

### Lemma 3.3 (a distant lone robot is fatal)

*Let a configuration consist of an adjacent pair `{K,L}` and a lone robot `Z` that is
adjacent to neither. If `Z` is at perpendicular distance `>= 2` from the line of the pair,
then `Alg` does not solve PTE.*

*Proof.* We treat the two colours of the pair.

**(a) The pair has the same colour `c`.** Then `K` and `L` have the same view ("own colour
`c`, one neighbour of colour `c`"), hence the same rule, and it is one of `towards`,
`away`, `perp`, `Idle`. If it is `towards`, they swap: illegal. If it is `away`, they move
apart to distance `2`; `Z`, being at distance `>= 2` from the line, is adjacent to neither,
so the three robots become pairwise non-adjacent: fatal by Theorem 1 of the main report.
If it is `perp`, the adversary lets the pair move to the **same** side, the side **away
from `Z`** (if `Z` is in a row `y >= 2`, both robots move South; if `Z` is in a row
`y <= -2`, both move North). The pair then stays adjacent and translates away from `Z`
for ever, while `Z` is confined to its row (moved East by the adversary if its rule
prescribes a move, frozen otherwise). The visited set is then contained in the two columns
of the pair together with `Z`'s row, a proper subset of `T` (as `C, R >= 4`): fatal.
(Equivalently: the configuration is again one of the hypotheses of this lemma, with the
lone robot at perpendicular distance `>= 2` from the line of the pair, so the argument
repeats round by round. Note that **no** choice of the adversary makes the three robots
pairwise non-adjacent in this case, so the "diverging" choice is not available.)
If it is `Idle` *without* a
colour change, the pair never moves; `Z` is isolated, so if the rule for the view "no
occupied neighbour" prescribes a move, the adversary moves `Z` East in every round (it then
stays in its row and stays at distance `>= 2` from the line of the pair, which does not
move), and if it prescribes `Idle`, `Z` is frozen as well; in both cases the visited set is
contained in two nodes together with one row, a proper subset of `T`. So `Alg` does not solve
PTE.
(The one residual case is that the rule is "`Idle` **and** change the colour": then the
pair changes colour and stays; we come back to this in Lemma 3.4 and in Section 6.)

> (Correction 4, referee report of 21 October 2026: the `perp` reading was argued by
> saying that the "diverging" choice makes the three robots pairwise non-adjacent; in the
> configuration that matters no choice does, so the argument is replaced by the one above
> (the pair translates away from `Z`), and the same repair is applied to Lemma 3.4 below.)

**(b) The pair has two different colours.** Say `K` has colour `c` and `L` colour `c'`.
Then `K`'s view is "own colour `c`, one neighbour of colour `c'`" and `L`'s view is "own
colour `c'`, one neighbour of colour `c`": two *different* view types, hence two
independent rules. Each is one of `towards`, `away`, `perp`, `Idle`. Put the pair at
`K = (0,0)`, `L = (1,0)`; the line of the pair is the row `y = 0` and `Z` is in a row
`y` with `|y| >= 2`. We check the `4 x 4 = 16` combinations of the two rules.

* `(towards, towards)`: `K` moves into `L`'s node and `L` moves into `K`'s node: a swap,
  illegal.
* `(towards, away)`: the pair marches rigidly East along the row `y = 0` for ever
  (Lemma 3.1 applied to the pair). `Z` stays in its row (moved East by the adversary if
  its rule prescribes a move, frozen otherwise) and therefore at distance `>= 2` from the
  line; the visited set is contained in the row `y = 0` together with `Z`'s row: fatal.
* `(towards, perp)`: `K` moves into `L`'s node and `L` moves perpendicular. The segment
  `KL` turns by `90` degrees in every round. The adversary does **not** let the pair drift
  diagonally (which would eventually bring it next to `Z`); it chooses the perpendicular
  direction that makes the pair turn *back*, and then the pair oscillates with period four.
  Explicitly, from `K = (0,0)`, `L = (1,0)`: after one round `K = (1,0)`, `L = (1,1)`;
  after two rounds `K = (1,1)`, `L = (0,1)`; after three rounds `K = (0,1)`, `L = (0,0)`;
  after four rounds `K = (0,0)`, `L = (1,0)`, the initial configuration. The pair
  therefore stays inside the four nodes of one `2 x 2` block. The adversary chooses the
  side of the block that is *away* from `Z`: if `Z` is in a row `y >= 2`, it makes the pair
  oscillate in the block `{(0,0),(1,0),(1,-1),(0,-1)}` (the rows `0` and `-1`), and if `Z`
  is in a row `y <= -2`, in the block of the rows `0` and `1`. (The choice is available:
  the first perpendicular move of `L` is either to `(1,1)` or to `(1,-1)`.) The two
  robots of the pair are then never adjacent to `Z`, their views never change, and the
  oscillation continues for ever. `Z` stays in its row (moved East by the adversary if its
  rule prescribes a move, frozen otherwise). The visited set is finite: fatal.
* `(towards, Idle)`: `K` moves into `L`'s node while `L` stays: a collision, illegal.
* `(away, towards)`: `K` moves to `(-1,0)`, `L` moves into `K`'s old node: the pair now
  marches rigidly West (the roles of the two directions are exchanged in the next round);
  as in `(towards, away)`, fatal.
* `(away, away)`: `K -> (-1,0)`, `L -> (2,0)`: the two robots end up at distance `3` from
  each other, and `Z` is adjacent to neither of them (it is at distance `>= 2` from
  the line): the three robots become pairwise non-adjacent: fatal by Theorem 1 of the main
  report.
* `(away, perp)`: `K -> (-1,0)`, and the adversary lets `L` move to the side **away from
  `Z`** (`L -> (1,-1)` if `Z` is in a row `y >= 2`, and `L -> (1,1)` if `Z` is in a row
  `y <= -2`): the two robots end up at distance `3` and `Z` is adjacent to neither:
  pairwise non-adjacent, fatal. (The other choice of side would put `L` next to `Z` when
  `Z` is in the row `2` and its column is within `1` of `1`; the adversary does not take
  it.)
* `(away, Idle)`: `K -> (-1,0)`, `L` stays at `(1,0)`: the two robots end up at distance
  `2` from each other, and `Z` is adjacent to neither of them (it is at distance `>= 2`
  from the line): pairwise non-adjacent, fatal by Theorem 1 of the main report.
* `(perp, towards)`: symmetric to `(towards, perp)` (the roles of `K` and `L` are
  exchanged), and the same four-round oscillation applies, on the same side of the line:
  the pair stays inside four nodes, and `Z` is never adjacent to it: fatal.
* `(perp, away)`: the adversary lets `K` move to the side **away from `Z`**
  (`K -> (0,-1)` if `Z` is in a row `y >= 2`, and `K -> (0,1)` if `Z` is in a row
  `y <= -2`) and `L -> (2,0)`: the two robots end up at distance `3` and `Z` is adjacent
  to neither: pairwise non-adjacent, fatal.
* `(perp, Idle)`: the adversary lets `K` move to the side **away from `Z`**
  (`K -> (0,-1)` if `Z` is in a row `y >= 2`) and `L` stays at `(1,0)`: the two robots end
  up at distance `2` and `Z` is adjacent to neither: pairwise non-adjacent, fatal.
* `(perp, perp)`: the adversary lets **both** robots move to the **same** side, the side
  **away from `Z`** (`K -> (0,-1)`, `L -> (1,-1)` if `Z` is in a row `y >= 2`): the pair
  stays adjacent, its two view types do not change (the two robots have different
  colours, so they use two different entries, and both keep their rules), and the same
  situation reappears in the next round, with the pair one row further from `Z`. The
  pair therefore translates away from `Z` for ever, `Z` is confined to its row, and the
  visited set is contained in the two columns of the pair together with `Z`'s row: fatal.
  (The *diverging* choice would not do: it makes `K` adjacent to `Z` whenever `Z` is in
  the row `2` and its column is within `1` of `0`.)

> (Correction 5, referee report of 21 October 2026: the readings `(away, away)`,
> `(away, perp)`, `(away, Idle)`, `(perp, away)`, `(perp, Idle)` and `(perp, perp)` were
> argued by saying that the three robots become pairwise non-adjacent; in three of them
> the lone robot may become adjacent to one of the two, and in `(perp, perp)` the
> diverging choice does not work at all, so the adversary's choices are now specified and
> the `(perp, perp)` case is argued by the translation away from `Z`.)

**The multi-round combinations and the colour actions.** The combinations that are argued
over *several* rounds — `(towards, away)`, `(away, towards)`, `(towards, perp)` and
`(perp, towards)` — are closed as follows. A colour change attached to a rule changes the
**table entry** that the
robot which used it applies in the next round, so the argument has to be made round by
round. We close this by induction:

* in each of these combinations the two robots of the pair stay adjacent, and the pair
  stays in the same row (resp. in the same `2 x 2` block) as long as the rules do not
  change; the lone robot `Z` stays in its row and at distance `>= 2` from the line of
  the pair;
* if neither robot changes colour, the two entries of the pair are exactly the entries
  used in the first round, so the same argument applies in the next round: the
  configuration is again an adjacent pair of two different colours plus a lone robot at
  distance `>= 2`, and the `16` combinations apply again;
* if exactly one of them changes colour, the pair becomes *same-coloured*, and the
  situation is that of Lemma 3.3(a) (fatal);
* if both change colour, the two entries are exchanged, so the pair marches in the
  opposite direction (still rigidly, still in the row).

In every case the execution is refuted. The same argument, applied to the single-round
readings, shows that the reading of the pair's rule may change from one round to the next
without endangering the conclusion: at each round the rule is one of `towards` (a swap),
`away` (the pair separates, and `Z` is not adjacent to either), `perp` (the translation
away from `Z`) or `Idle` (the pair freezes and `Z` is confined), all of which are fatal.

> (Correction 6, referee report of 21 October 2026: the report's remark that "everything
> above is a statement about the moves" is true of a single round only; the multi-round
> combinations are closed here by an induction on the rounds that keeps track of the
> colour actions.)

In all cases the execution is refuted. ∎

### Lemma 3.4 (a same-coloured pair is fatal — with one caveat)

*Let a configuration consist of an adjacent pair `{K,L}` of the **same** colour and a lone
robot `Z` adjacent to neither. If the rule for the view "own colour `c`, one neighbour of
colour `c`" is not "`Idle` with a colour change", then `Alg` does not solve PTE.*

*Proof.* As in Lemma 3.3(a): the two robots of the pair have the same view and hence the
same rule; `towards` gives a swap, `away` separates the pair (`Z`, being at perpendicular
distance `>= 2` from the line, is adjacent to neither of the two), `perp` makes the pair
translate away from `Z` while it stays adjacent (Lemma 3.3(a)), and `Idle` without a
colour change freezes the pair (and then `Z` is confined to its row). All four are
fatal.

**Caveat (a gap in the main report).** The main report's Theorem 2, Part 1 asserts the
same conclusion without the caveat, and its proof says: "`m = Idle` (possibly with a colour
change): the pair does not move at all in this round; the views of the two robots do not
change (...)". That is wrong when the rule changes the colour: the view type then changes
from "own colour `c`, one neighbour of colour `c`" to "own colour `c'`, one neighbour of
colour `c`", a *different* table entry, whose rule may prescribe a move. (The two robots
of the pair have the *same* view, hence the same colour action, hence they flip
*simultaneously*: the pair therefore remains *same-coloured* and does not become
differently coloured — this is the correction of Section 6(a) below and of Lemma 2.2 of
`proof/torus-two-colours-branches.md`.) This is precisely the open item (O3b) of the
main report ("the colour changes attached to the *other* rules").

The caveat is **one** of the points at which the analysis of the present file is
conditional, and it is the one that Theorem 2 inherits; the other points are the marches
and the frozen states of Section 6, where a colour change replaces the table entry that a
robot applies in the next round (see Section 6 and the remark after Theorem 2). The
colours report's Lemma B closes the case of this caveat in the regime in which **both**
same-colour rules are "`Idle` and change the colour" (the regime of the standard chain);
the general case — the rule of the other colour being `away` or `perp` — is still open and
is recorded as item 1 of Section 7 below. ∎

---

## 4. The plan of the case analysis

We now analyse the six colour patterns of Section 2.3.

* Sections 5.1-5.4: the four "symmetric" patterns (all three the same colour; the two ends
  the same colour). In these, the two ends have the *same view type* and therefore the
  *same rule*; that is the decisive feature, and each of these four patterns turns out to
  be **fatal**.
* Sections 5.5-5.6: the two "asymmetric" patterns (the corner and one end share their
  colour). Here the two ends have *different* view types and different rules, and the
  analysis is a genuine case analysis on the rule table. The outcome of each case is
  either fatal or the "travelling configuration" of Theorem 2 of the main report.

The analysis is organised as a table of *states*. A state is

> (shape, colour pattern, the rules of the three robots),

where a rule is one of the moves of Section 1.2 (the colour action is added in
Section 6). The states that occur are:

* **S1**: straight, all three the same colour. The two ends share the rule `r` (four
  choices); the middle has rule `m`, which is `Idle` or "any of the four directions"
  (its two neighbours have the same colour, so the adversary picks the direction).
* **S3**: straight, the two ends the same colour, the middle the other. Same structure:
  the ends share the rule `r`, the middle has rule `m` (`Idle` or any direction).
* **B1**: bent, all three the same colour. The ends share the rule `r`; the corner sees
  two perpendicular neighbours of the same colour, so its rule is `to_any`, `from_both` or
  `Idle`.
* **B3**: bent, the two ends the same colour, the corner the other. Same structure as B1.
* **S2**: straight, the corner (the middle robot) and one end share their colour. The
  middle robot sees two opposite neighbours of different colours, so its rule `m` is one of
  `towards_W`, `towards_E`, `perp`, `Idle`; the rule of the *same-coloured* end is `r`
  (one of `towards`, `away`, `perp`, `Idle`) and the rule of the *other* end is `s` (the
  same four values). `4 x 4 x 4 = 64` states, minus the illegal ones.
* **B2**: bent, the corner and one end share their colour. The corner sees two
  perpendicular neighbours of different colours, so its move is **forced** and its rule `m`
  is one of `to_W` (towards the same-coloured end), `to_N` (towards the other end),
  `from_W` (away from the same-coloured end), `from_N` (away from the other end), `Idle`;
  the rule `r` of the same-coloured end `W` and the rule `s` of the other end `N` are again
  in `{towards, away, perp, Idle}`. `5 x 4 x 4 = 80` states, minus the illegal ones.

---

## 5. The case analysis

### 5.1 Lemma 5.1 (a straight cluster with all three robots of the same colour is fatal)

**Lemma 5.1.** Let the three robots stand on the nodes `W = (0,0)`, `M = (1,0)`,
`E = (2,0)` of a row, all of the same colour. Then `Alg` does not solve PTE.

*Proof.* `W` and `E` have the same view (own colour `c`, one neighbour of colour `c` at
`E` resp. at `W`), so they have the same rule `r`; `M` sees two opposite neighbours of the
same colour, so its rule `m` is `Idle` or "any of the four directions".

* `r = towards`: `W` and `E` both move into `M`'s node: a **collision**, illegal.
* `r = away`: `W` goes to `(-1,0)`, `E` goes to `(3,0)`. If `m = Idle`, the three robots
  are at `(-1,0), (1,0), (3,0)`, pairwise at distance `2, 2, 4`: **Type A**, fatal. If
  `m` is a move, the adversary sends `M` to `(1,1)`; the three robots are then at
  `(-1,0), (1,1), (3,0)`, at distances `3, 3, 4`: **Type A**, fatal.
* `r = perp`: `W` goes to `(0,±1)`, `E` goes to `(2,±1)`. If `m = Idle`, the three robots
  are at `(0,±1), (1,0), (2,±1)`, at distances `2, 2` and `2` or `4`: **Type A**, fatal.
  If `m` is a move, the adversary sends `M` to `(1,1)` and `W`, `E` to `(0,-1)`, `(2,-1)`;
  the distances are `3, 3, 2`: **Type A**, fatal.
* `r = Idle`: `W`, `E` stay. If `m = Idle` as well, nothing ever moves: the visited set
  is three nodes, **fatal** (Lemma 3.2). If `m` is a move, the adversary sends `M` to
  `(1,1)` (the two other choices are collisions): the three robots are then at
  `(0,0), (1,1), (2,0)`, pairwise at distance `2`: **Type A**, fatal.

All distances are computed on the torus; the displacements used are at most `4` in each
coordinate, so for `C, R >= 6` they are unaffected by the wrap-around. ∎

### 5.2 Lemma 5.2 (a straight cluster whose two ends share their colour is fatal)

**Lemma 5.2.** Let the three robots stand on `W = (0,0)`, `M = (1,0)`, `E = (2,0)`, with
`W` and `E` of the same colour and `M` of the other colour. Then `Alg` does not solve PTE.

*Proof.* Again `W` and `E` share their rule `r`, and `M`'s rule `m` is `Idle` or "any of
the four directions" (its two neighbours have the same colour). The analysis is *identical*
to that of Lemma 5.1, except that the colour of `M` does not enter the moves at all: the
same four cases (`towards` = collision, `away` = Type A, `perp` = Type A, `Idle` = frozen
or Type A) apply verbatim. ∎

### 5.3 Lemma 5.3 (a bent cluster with all three robots of the same colour is fatal)

**Lemma 5.3.** Let the three robots stand on `W = (0,0)`, `K = (1,0)`, `N = (1,1)`, all of
the same colour. Then `Alg` does not solve PTE.

*Proof.* `W` and `N` have the same view (own colour `c`, one neighbour of colour `c`), so
they share the rule `r`; `K` sees two perpendicular neighbours of the same colour, so its
rule `m` is `to_any` (the adversary picks which neighbour), `from_both` (the adversary
picks which side) or `Idle`.

* `r = towards`: `W` and `N` both move into `K`'s node: a **collision**, illegal.
* `r = away`: `W` goes to `(-1,0)`, `N` goes to `(1,2)`.
  * `m = to_any`: the adversary sends `K` to `(0,0)` (or to `(1,1)`); the configuration is
    then `K = (0,0)`, `W = (-1,0)`, `N = (1,2)`: `K` and `W` are adjacent and have the
    same colour, and their rule is `away`, so in the next round they move apart (to
    `(1,0)` and `(-2,0)`, while `N` moves to `(1,3)`), and the three robots are then at
    distances `3, 3, 6`: pairwise non-adjacent, **fatal** (Lemma 3.3(a) applied to the
    next round; equivalently Theorem 1 of the main report). Symmetrically for
    `K -> (1,1)`.

    > (Correction 11, referee report of 21 October 2026: the third distance was printed
    > as `4`; the positions are `K = (1,0)`, `W = (-2,0)`, `N = (1,3)`, so the third
    > distance is `3 + 3 = 6`. The conclusion is unaffected.)
  * `m = from_both`: the adversary sends `K` to `(2,0)`: the three robots are at
    `(2,0), (-1,0), (1,2)` at distances `3, 3, 4`: **Type A**, fatal. (For `K -> (1,-1)`
    the distances are `3, 3, 4` as well.)
  * `m = Idle`: `K` stays at `(1,0)`; the distances are `2, 2, 4`: **Type A**, fatal.
* `r = perp`: `W` goes to `(0,±1)`, `N` goes to `(±1,1)`.
  * `m = to_any`: the adversary sends `K` to `(0,0)` and lets `W` and `N` move to `(0,-1)`
    and `(0,1)`: the three robots are then at `(0,-1)`, `(0,0)`, `(0,1)`, a *straight*
    cluster, i.e. the `S1` pattern of Lemma 5.1 (all three have the same colour), which
    is **fatal**. A **collision** is reachable as well (let `W -> (0,1)` and
    `N -> (0,1)`), so the tag `x` of the table is right; only the exhibited moves of the
    first version were wrong.

    > (Correction 11, referee report of 21 October 2026: the three moves written here do
    > not collide; they produce the straight cluster of Lemma 5.1. A collision is
    > reachable, so the tag of the cell is unchanged.)
  * `m = from_both`: the adversary sends `K` to `(2,0)`, `W` to `(0,-1)` and `N` to
    `(0,1)`: the distances are `3, 3, 2`: **Type A**, fatal.
  * `m = Idle`: `K` stays; the adversary lets `W` go to `(0,1)` and `N` to `(2,1)`; the
    distances are `2, 2, 2`: **Type A**, fatal.
* `r = Idle`: `W`, `N` stay at `(0,0)`, `(1,1)`.
  * `m = to_any`: `K` moves into `(0,0)` or `(1,1)`: a **collision**, illegal.
  * `m = from_both`: `K` goes to `(2,0)`: the distances are `2, 2, 2`: **Type A**, fatal.
  * `m = Idle`: nothing moves: the visited set is three nodes, **fatal**.

∎

### 5.4 Lemma 5.4 (a bent cluster whose two ends share their colour is fatal)

**Lemma 5.4.** Let the three robots stand on `W = (0,0)`, `K = (1,0)`, `N = (1,1)`, with
`W` and `N` of the same colour and `K` of the other colour. Then `Alg` does not solve PTE.

*Proof.* `W` and `N` share their rule `r`; the corner `K` sees two perpendicular
neighbours of the same colour, so its rule `m` is `to_any`, `from_both` or `Idle`.

* `r = towards`: a **collision** (both ends move into `K`'s node), illegal.
* `r = away`: `W` goes to `(-1,0)`, `N` goes to `(1,2)`.
  * `m = to_any`: the adversary sends `K` to `(0,0)`: the configuration is `K = (0,0)`,
    `W = (-1,0)`, `N = (1,2)`. The pair `{K,W}` is in the row `y = 0` and the lone robot
    `N` is in the row `y = 2`: perpendicular distance `2` from the line of the pair, and
    the pair has different colours: **fatal** by Lemma 3.3(b). For `K -> (1,1)` the
    configuration is `K = (1,1)`, `W = (-1,0)`, `N = (1,2)`: the pair `{K,N}` is in the
    column `x = 1` and the lone robot `W` is in the column `x = -1`: perpendicular distance
    `2`: again **fatal** by Lemma 3.3(b).
  * `m = from_both`: the adversary sends `K` to `(2,0)` (or `(1,-1)`): the three robots
    are at distances `3, 3, 4`: **Type A**, fatal.
  * `m = Idle`: the distances are `2, 2, 4`: **Type A**, fatal.
* `r = perp`: `W` goes to `(0,±1)`, `N` goes to `(±1,1)`.
  * `m = to_any`: the adversary sends `K` to `(0,0)`, `W` to `(0,-1)` and `N` to `(2,1)`:
    the pair `{K,W}` is in the column `x = 0` and the lone robot `N` is in the column
    `x = 2`: perpendicular distance `2`: **fatal** by Lemma 3.3(b). (The choice matters:
    with `W -> (0,1)` instead the lone robot would end up on the line of the pair, and
    the outcome would be the travelling configuration `B` rather than `B*`; the adversary
    takes the choice written here.)

    > (Correction 11, referee report of 21 October 2026: the report did not say which
    > side the adversary takes; the tag `B*` is the one of the stated choice.) For `K -> (1,1)` the
    pair `{K,N}` is in the row `y = 1` and the lone robot `W` is in the row `y = -1`:
    perpendicular distance `2`: **fatal** by Lemma 3.3(b).
  * `m = from_both`: the adversary sends `K` to `(2,0)`, `W` to `(0,-1)`, `N` to `(0,1)`:
    the distances are `3, 3, 2`: **Type A**, fatal.
  * `m = Idle`: the distances are `2, 2, 2` or a collision: **Type A**, fatal.
* `r = Idle`: `W`, `N` stay.
  * `m = to_any`: a **collision**, illegal.
  * `m = from_both`: `K` goes to `(2,0)` (or `(1,-1)`): the distances are `2, 2, 2`:
    **Type A**, fatal.
  * `m = Idle`: nothing moves: **fatal** (Lemma 3.2).

∎

**Remark 5.1 (a remark of the referee, confirmed here).** The referee's note 2.5 in
`torus-two-colours-structural-review.md` observes that "the report's P5 has the lone robot
change colour back to `c_L` while it is alone, which requires the rule for the view 'own
colour `c`, no neighbour' to be '`Idle` **and** change the colour' for `c = c_T` (and to be
'`Idle`' without a change for `c = c_L`)". The present analysis is consistent with that:
in a Type B configuration the lone robot is frozen and the rule for the empty view must be
`Idle` (Theorem 2, Part 4 of the main report); whether it may change the colour is exactly
the open item (O3b).

### 5.5 Lemma 5.5 (the straight cluster whose corner and one end share their colour)

**Lemma 5.5.** Let the three robots stand on `W = (0,0)`, `M = (1,0)`, `E = (2,0)`, with
`W` and `M` of the same colour and `E` of the other colour. Then the adversary has a
strategy that leads, in at most three rounds, to one of: an illegal configuration, a
Type A configuration, a cluster confined to finitely many nodes, or a Type B configuration
of the kind of Theorem 2 of the main report.

*Proof.* `M` sees two opposite neighbours of different colours (the west one has its own
colour, the east one the other), so its rule `m` is one of `towards_W`, `towards_E`,
`perp`, `Idle`; the rule `r` of `W` and the rule `s` of `E` are each one of `towards`,
`away`, `perp`, `Idle`, and they are independent (the two view types differ). We go
through the `4 x 4 x 4` states. The outcomes are listed in the table below; in each line
the adversary chooses the option that gives the best (for it) outcome.

**The rules of the table.** `m` is the rule of the middle robot `M`; `r` is the rule of the
west end `W`; `s` is the rule of the east end `E`.

| `m` | `r` | `s` | outcome |
|---|---|---|---|
| `towards_W` | `towards` | any | `x` (a swap: `M` and `W` exchange nodes) |
| `towards_W` | `away` | `towards` | the cluster marches rigidly West: `F` |
| `towards_W` | `away` | `away` | `B+` (the pair `{M,W}` is same-coloured) |
| `towards_W` | `away` | `perp` | `B+` |
| `towards_W` | `away` | `Idle` | `B+` |
| `towards_W` | `perp` | `towards` | `B2(., perp, towards)` |
| `towards_W` | `perp` | `away` | `B+` |
| `towards_W` | `perp` | `perp` | `B+` |
| `towards_W` | `perp` | `Idle` | `B+` |
| `towards_W` | `Idle` | any | `x` (a collision: `M` moves into `W`'s node) |
| `towards_E` | `towards` | `towards` | `x` (a swap) |
| `towards_E` | `towards` | `away` | the cluster marches rigidly East: `F` |
| `towards_E` | `towards` | `perp` | `B2(., towards, perp)` |
| `towards_E` | `towards` | `Idle` | `x` (a collision) |
| `towards_E` | `away` | `towards` | `x` (a swap) |
| `towards_E` | `away` | `away` | `B` |
| `towards_E` | `away` | `perp` | `B*` |
| `towards_E` | `away` | `Idle` | `x` (a collision) |
| `towards_E` | `perp` | `towards` | `x` (a swap) |
| `towards_E` | `perp` | `away` | `B` |
| `towards_E` | `perp` | `perp` | `B*` |
| `towards_E` | `perp` | `Idle` | `x` (a collision) |
| `towards_E` | `Idle` | `towards` | `x` (a collision) |
| `towards_E` | `Idle` | `away` | `B` |
| `towards_E` | `Idle` | `perp` | `B*` |
| `towards_E` | `Idle` | `Idle` | `x` (a collision) |
| `perp` | `towards` | `towards` | `x` (a collision: `W` and `E` both move into `M`'s old node) |
| `perp` | `towards` | `away` | `B+` |
| `perp` | `towards` | `perp` | `B+` |
| `perp` | `towards` | `Idle` | `B2(., towards, Idle)` |
| `perp` | `away` | `towards` | `B*` |
| `perp` | `away` | `away` | `A` |
| `perp` | `away` | `perp` | `A` |
| `perp` | `away` | `Idle` | `A` |
| `perp` | `perp` | `towards` | `B` (the adversary chooses it among `B`, `C-bent`) |
| `perp` | `perp` | `away` | `A` |
| `perp` | `perp` | `perp` | `A` |
| `perp` | `perp` | `Idle` | `A` |
| `perp` | `Idle` | `towards` | the resulting bent cluster has its two ends of the same colour: **fatal** (Lemma 5.4) |
| `perp` | `Idle` | `away` | `A` |
| `perp` | `Idle` | `perp` | `A` |
| `perp` | `Idle` | `Idle` | `A` |
| `Idle` | `towards` | any | `x` (a collision) |
| `Idle` | `away` | `towards` | `x` (a collision) |
| `Idle` | `away` | `away` | `A` |
| `Idle` | `away` | `perp` | `A` |
| `Idle` | `away` | `Idle` | `B` |
| `Idle` | `perp` | `towards` | `x` (a collision) |
| `Idle` | `perp` | `away` | `A` |
| `Idle` | `perp` | `perp` | `A` |
| `Idle` | `perp` | `Idle` | `B` |
| `Idle` | `Idle` | `towards` | `x` (a collision) |
| `Idle` | `Idle` | `away` | `B+` |
| `Idle` | `Idle` | `perp` | `B+` |
| `Idle` | `Idle` | `Idle` | `F` (the cluster is frozen; see Section 6) |

Here is the verification of the table, line by line (the configurations that occur are
written down; the reader can check the distances, all of which are at most `4`).

*`m = towards_W`* (`M` moves into `W`'s node `(0,0)`; `W` must vacate, so `r != towards`
and `r != Idle`).
  * `r = towards`: a swap, `x`. (For `s = towards` there is *also* a collision between `W`
    and `E`, both of which move into the middle's vacated node `(1,0)`; the tag `x` of the
    table is unchanged.)

    > (Correction 11, referee report of 21 October 2026: the report mentioned only the
    > swap; in the cell `s = towards` the round is also a collision between `W` and `E`.)
  * `r = away`: `W -> (-1,0)`, `M -> (0,0)`.
    + `s = towards`: `E -> (1,0)`; the configuration is `M = (0,0)`, `W = (-1,0)`,
      `E = (1,0)`, i.e. the same straight cluster shifted West by one node, with the same
      three rules (`W` still sees a same-coloured neighbour at `E`, `E` still sees a
      differently coloured neighbour at `W`, `M` still sees one neighbour of each colour in
      opposite directions). So the cluster marches rigidly West for ever: `F`
      (Lemma 3.1).
    + `s = away`: `E -> (3,0)`; the configuration is `M = (0,0)`, `W = (-1,0)`, `E = (3,0)`:
      the pair `{M,W}` is adjacent and same-coloured, `E` is at distance `3` from `M` and
      `4` from `W`: a Type B configuration with a same-coloured pair: `B+`.
    + `s = perp`: `E -> (2,±1)`; the pair `{M,W}` is adjacent and same-coloured, `E` is at
      distance `3` from `M`: `B+`.
    + `s = Idle`: `E` stays at `(2,0)`: the pair `{M,W}` is same-coloured, `E` is at
      distance `2` from `M`: `B+`.
  * `r = perp`: `W -> (0,±1)`.
    + `s = towards`: `E -> (1,0)`; the configuration is `M = (0,0)`, `W = (0,1)` (say),
      `E = (1,0)`: a *bent* cluster with corner `M`; `M` and `W` still share their colour,
      so this is a B2 state with the rule of the same-coloured end `perp` and the rule of
      the other end `towards`; the corner's rule is now the rule for the view "own colour,
      two perpendicular neighbours of different colours", i.e. a *different* table entry
      than the one of the straight middle robot, hence unknown at this point: the state is
      `B2(., perp, towards)`, to be analysed in Section 5.6.
    + `s in {away, perp, Idle}`: the configuration is `M = (0,0)`, `W = (0,1)`,
      `E = (3,0)` (resp. `(2,±1)`, resp. `(2,0)`); the pair `{M,W}` is adjacent and
      same-coloured and `E` is adjacent to neither: `B+`.
  * `r = Idle`: `W` stays at `(0,0)` and `M` moves into it: a collision, `x`.

*`m = towards_E`* (`M` moves into `E`'s node `(2,0)`; `E` must vacate, so `s != towards`
and `s != Idle`).
  * `r = towards`, `s = away`: `W -> (1,0)`, `E -> (3,0)`, `M -> (2,0)`: the same straight
    cluster shifted East by one node, with the same rules: the cluster marches rigidly
    East: `F`.
  * `r = towards`, `s = perp`: `W -> (1,0)`, `E -> (2,±1)`, `M -> (2,0)`: a bent cluster
    with corner `M`: `B2(., towards, perp)`.
  * `r = towards`, `s = towards`: a swap, `x`. `r = towards`, `s = Idle`: a collision, `x`.
  * `r = away`: `W -> (-1,0)`.
    + `s = away`: `E -> (3,0)`, `M -> (2,0)`: the pair `{M,E}` (different colours) is
      adjacent in the row `y = 0`, and the lone robot `W` is at `(-1,0)`, on the line:
      `B`.
    + `s = perp`: `E -> (2,1)` (the adversary picks), `M -> (2,0)`: the pair `{M,E}` is in
      the column `x = 2`, and the lone robot `W` is at `(-1,0)`, at perpendicular distance
      `3` from that column: `B*` (Lemma 3.3).
    + `s = towards`: a swap, `x`.
  * `r = perp`: `W -> (0,±1)`.
    + `s = away`: `E -> (3,0)`, `M -> (2,0)`: the pair `{M,E}` is in the row `y = 0` and
      the lone robot `W` is at `(0,±1)`, at perpendicular distance `1`: `B`.
    + `s = perp`: `E -> (2,-1)` (the adversary picks), `M -> (2,0)`: the pair `{M,E}` is in
      the column `x = 2` and the lone robot `W` is at `(0,-1)`, at perpendicular distance
      `2`: `B*`.
    + `s = towards`: a swap, `x`.
  * `r = Idle`: `W` stays at `(0,0)`.
    + `s = away`: `E -> (3,0)`, `M -> (2,0)`: the pair `{M,E}` is in the row `y = 0`, the
      lone robot `W` is at `(0,0)`, on the line: `B`.
    + `s = perp`: `E -> (2,-1)`, `M -> (2,0)`: the pair `{M,E}` is in the column `x = 2`,
      the lone robot `W` is at `(0,0)`, at perpendicular distance `2`: `B*`.
    + `s = towards`: a collision, `x`.

*`m = perp`* (`M` moves to `(1,1)` or `(1,-1)`; the adversary picks).
  * `r = towards`: `W -> (1,0)`.
    + `s = towards`: `E -> (1,0)`: a collision with `W`, `x`.
    + `s = away`: `E -> (3,0)`; the configuration is `M = (1,1)`, `W = (1,0)`,
      `E = (3,0)`: the pair `{W,M}` is adjacent and same-coloured, `E` is at distance `3`
      from `M`: `B+`.
    + `s = perp`: the adversary lets `M` go North and `E` go South: the configuration is
      `M = (1,1)`, `W = (1,0)`, `E = (2,-1)`: the pair `{W,M}` is same-coloured: `B+`.
    + `s = Idle`: `E` stays at `(2,0)`; the configuration is `M = (1,1)`, `W = (1,0)`,
      `E = (2,0)`: a bent cluster with corner `W`, whose ends `M` (colour `c`) and `E`
      (colour `c'`) do *not* share their colour: this is a B2 state with the rule of the
      same-coloured end `towards` and of the other end `Idle`: `B2(., towards, Idle)`.
  * `r = away`: `W -> (-1,0)`.
    + `s = towards`: `E -> (1,0)`; the configuration is `M = (1,1)`, `E = (1,0)`,
      `W = (-1,0)`: the pair `{M,E}` is in the column `x = 1` and the lone robot `W` is at
      `(-1,0)`, at perpendicular distance `2`: `B*`.
    + `s = away`, `s = perp`, `s = Idle`: the three robots are at pairwise distances
      `3, 3, 4` (or `3, 3, 3`): **Type A**, `A`.
  * `r = perp`: `W -> (0,±1)`.
    + `s = towards`: `E -> (1,0)`; the adversary lets `M` go North and `W` go South: the
      configuration is `M = (1,1)`, `W = (0,-1)`, `E = (1,0)`: the pair `{M,E}` is
      differently coloured and adjacent, in the column `x = 1`, and the lone robot `W` is
      at `(0,-1)`, at perpendicular distance `1` from that column: `B`.
    + `s = away`, `s = perp`, `s = Idle`: pairwise distances `3, 3, 4` or `3, 2, 3`: **Type
      A**, `A`.
  * `r = Idle`: `W` stays at `(0,0)`.
    + `s = towards`: `E -> (1,0)`; the configuration is `M = (1,1)`, `W = (0,0)`,
      `E = (1,0)`: a bent cluster with corner `E`; the *ends* `M` and `W` share their
      colour `c`: by Lemma 5.4 (bent, the ends the same colour) the configuration is
      **fatal**.
    + `s = away`, `s = perp`, `s = Idle`: pairwise distances `2, 3, 3` or `2, 2, 2`: **Type
      A**, `A`. (The report lists only the play that the adversary takes; the other plays
      of the adversary in the cell `s = perp` -- namely `M -> (1,1)` with `E -> (2,1)`, and
      `M -> (1,-1)` with `E -> (2,-1)` -- give a Type B configuration, i.e. the travelling
      configuration `B`, and are not listed here. The tag `A` of the table is right,
      because the adversary takes the Type A play.)

      > (Correction 11, referee report of 21 October 2026: the report listed only the
      > "good" play; the other plays of the adversary in these two cells are not fatal,
      > and the tags of the table are unchanged.)

*`m = Idle`* (`M` stays at `(1,0)`).
  * `r = towards` or `s = towards`: the moving end enters `M`'s node: a **collision**.
  * `r = away`:
    + `s = away`: `W -> (-1,0)`, `E -> (3,0)`: pairwise distances `2, 2, 4`: **Type A**.
    + `s = perp`: `W -> (-1,0)`, `E -> (2,1)`: distances `2, 2, 4`: **Type A**.
    + `s = Idle`: `W -> (-1,0)`, `E` stays at `(2,0)`: the pair `{M,E}` is adjacent and
      differently coloured, the lone robot `W` is at `(-1,0)`, on the line: `B`.
  * `r = perp`:
    + `s = away`: `W -> (0,1)`, `E -> (3,0)`: distances `2, 2, 4`: **Type A**.
    + `s = perp`: `W -> (0,1)`, `E -> (2,1)`: distances `2, 2, 2`: **Type A**.
    + `s = Idle`: `W -> (0,1)`, `E` stays: the pair `{M,E}` is adjacent, the lone robot
      `W` is at `(0,1)`, at perpendicular distance `1`: `B`.
  * `r = Idle`:
    + `s = away`: `W` stays, `E -> (3,0)`: the pair `{M,W}` is adjacent and same-coloured:
      `B+`.
    + `s = perp`: `E -> (2,1)`: the pair `{M,W}` is same-coloured: `B+`.
    + `s = Idle`: nothing moves: the cluster is frozen: `F` (Section 6 discusses the
      colour actions).

This completes the table of Lemma 5.5, **provided** the three hand-off states
`B2(., perp, towards)`, `B2(., towards, perp)` and `B2(., towards, Idle)` are closed; that
is done in Section 5.6 (and Section 6 for the colour actions). ∎

### 5.6 Lemma 5.6 (the bent cluster whose corner and one end share their colour)

**Lemma 5.6.** Let the three robots stand on `W = (0,0)`, `K = (1,0)`, `N = (1,1)`, with
`W` and `K` of the same colour and `N` of the other colour. Then the adversary has a
strategy that leads, in at most three rounds, to one of: an illegal configuration, a Type A
configuration, a cluster confined to finitely many nodes, or a Type B configuration of the
kind of Theorem 2 of the main report.

*Proof.* `K` sees two perpendicular neighbours of different colours (the west one has its
own colour, the north one the other), so its move is **forced** and its rule `m` is one of
`to_W`, `to_N`, `from_W`, `from_N`, `Idle`. The rule `r` of the same-coloured end `W` and
the rule `s` of the other end `N` are each one of `towards`, `away`, `perp`, `Idle`, and
they are independent. We go through the `5 x 4 x 4` states.

**The rules of the table.** `m` is the rule of the corner `K`; `r` is the rule of the
same-coloured end `W`; `s` is the rule of the other end `N`.

| `m` | `r` | `s` | outcome |
|---|---|---|---|
| `to_W` | `towards` | any | `x` (a swap: `K` moves into `W`'s node and `W` into `K`'s) |
| `to_W` | `away` | `towards` | `S2(., away, towards)` |
| `to_W` | `away` | `away` | `B+` |
| `to_W` | `away` | `perp` | `B+` |
| `to_W` | `away` | `Idle` | `B+` |
| `to_W` | `perp` | `towards` | `B2(to_W, perp, towards)` (a 4-round cycle: `F`) |
| `to_W` | `perp` | `away` | `B+` |
| `to_W` | `perp` | `perp` | `x` (a collision) |
| `to_W` | `perp` | `Idle` | `B+` |
| `to_W` | `Idle` | any | `x` (a collision) |
| `to_N` | `towards` | `towards` | `x` (a swap) |
| `to_N` | `towards` | `away` | `S2(., towards, away)` |
| `to_N` | `towards` | `perp` | `B2(to_N, towards, perp)` (`F`: a 4-round cycle) |
| `to_N` | `towards` | `Idle` | `x` (a collision) |
| `to_N` | `away` | `towards` | `x` (a swap) |
| `to_N` | `away` | `away` | `B*` |
| `to_N` | `away` | `perp` | `B` |
| `to_N` | `away` | `Idle` | `x` (a collision) |
| `to_N` | `perp` | `towards` | `x` (a swap) |
| `to_N` | `perp` | `away` | `B` |
| `to_N` | `perp` | `perp` | `B*` (or `x`) |
| `to_N` | `perp` | `Idle` | `x` (a collision) |
| `to_N` | `Idle` | `towards` | `x` (a collision) |
| `to_N` | `Idle` | `away` | `B` |
| `to_N` | `Idle` | `perp` | `B` |
| `to_N` | `Idle` | `Idle` | `x` (a collision) |
| `from_W` | `towards` | `towards` | `x` (a collision: `W` and `N` both move into `K`'s old node) |
| `from_W` | `towards` | `away` | `B+` |
| `from_W` | `towards` | `perp` | `B+` |
| `from_W` | `towards` | `Idle` | `B2(from_W, towards, Idle)` (a 2-round cycle: `F`) |
| `from_W` | `away` | `towards` | `B` |
| `from_W` | `away` | `away` | `A` |
| `from_W` | `away` | `perp` | `A` |
| `from_W` | `away` | `Idle` | `A` |
| `from_W` | `perp` | `towards` | `B` |
| `from_W` | `perp` | `away` | `A` |
| `from_W` | `perp` | `perp` | `A` |
| `from_W` | `perp` | `Idle` | `A` |
| `from_W` | `Idle` | `towards` | the resulting straight cluster has its two ends of the same colour: **fatal** (Lemma 5.2) |
| `from_W` | `Idle` | `away` | `A` |
| `from_W` | `Idle` | `perp` | `B*` |
| `from_W` | `Idle` | `Idle` | `A` |
| `from_N` | `towards` | `towards` | `x` (a collision) |
| `from_N` | `towards` | `away` | `B+` |
| `from_N` | `towards` | `perp` | `B+` |
| `from_N` | `towards` | `Idle` | `S2(., towards, Idle)` (a 2-round cycle: `F`) |
| `from_N` | `away` | `towards` | `B*` |
| `from_N` | `away` | `away` | `A` |
| `from_N` | `away` | `perp` | `A` |
| `from_N` | `away` | `Idle` | `A` |
| `from_N` | `perp` | `towards` | `B` |
| `from_N` | `perp` | `away` | `A` |
| `from_N` | `perp` | `perp` | `A` |
| `from_N` | `perp` | `Idle` | `B*` |
| `from_N` | `Idle` | `towards` | the resulting bent cluster has its two ends of the same colour: **fatal** (Lemma 5.4) |
| `from_N` | `Idle` | `away` | `A` |
| `from_N` | `Idle` | `perp` | `A` |
| `from_N` | `Idle` | `Idle` | `A` |
| `Idle` | `towards` | any | `x` (a collision) |
| `Idle` | `away` | `towards` | `x` (a collision) |
| `Idle` | `away` | `away` | `A` |
| `Idle` | `away` | `perp` | `A` |
| `Idle` | `away` | `Idle` | `B*` |
| `Idle` | `perp` | `towards` | `x` (a collision) |
| `Idle` | `perp` | `away` | `A` |
| `Idle` | `perp` | `perp` | `A` |
| `Idle` | `perp` | `Idle` | the resulting bent cluster has its two ends of the same colour: **fatal** (Lemma 5.4) |
| `Idle` | `Idle` | `towards` | `x` (a collision) |
| `Idle` | `Idle` | `away` | `B+` |
| `Idle` | `Idle` | `perp` | `B+` (or Lemma 5.4) |
| `Idle` | `Idle` | `Idle` | `F` (the cluster is frozen) |

Here is the verification. We write `W = (0,0)`, `K = (1,0)`, `N = (1,1)`.

*`m = to_W`* (`K` moves into `W`'s node `(0,0)`; `W` must vacate, so `r != towards` and
`r != Idle`).
  * `r = towards`: a swap, `x`.
  * `r = away`: `W -> (-1,0)`, `K -> (0,0)`.
    + `s = towards`: `N -> (1,0)`; the configuration is `K = (0,0)`, `W = (-1,0)`,
      `N = (1,0)`: a *straight* cluster with middle `K` (colour `c`), the west end `W`
      (colour `c`) and the east end `N` (colour `c'`): an S2 state with the rules
      `r = away` (west end) and `s = towards` (east end), and the middle's rule is the
      rule for the view "own colour, two opposite neighbours of different colours", a
      *different* table entry than the corner's: `S2(., away, towards)`, analysed in
      Section 5.5 (the middle's rule there is unknown, and the table of Lemma 5.5 covers
      the four possibilities).
    + `s = away`: `N -> (1,2)`; the configuration is `K = (0,0)`, `W = (-1,0)`,
      `N = (1,2)`: the pair `{K,W}` is adjacent and same-coloured, and the lone robot `N`
      is at perpendicular distance `2` from the row `y = 0`: `B+` (and by Lemma 3.3(a)
      also fatal, since the pair's rule is `away`).
    + `s = perp`: `N -> (2,1)` (the adversary's choice); the pair `{K,W}` is same-coloured,
      the lone robot `N` is at distance `1` from the row `y = 0`: `B+`.
    + `s = Idle`: `N` stays at `(1,1)`; the pair `{K,W}` is same-coloured, the lone robot
      `N` is at distance `1`: `B+`.
  * `r = perp`: `W -> (0,1)` (the adversary's choice) or `(0,-1)`.
    + `s = towards`: `N -> (1,0)`; the configuration is `K = (0,0)`, `W = (0,1)`,
      `N = (1,0)`: a bent cluster with corner `K`; `K` and `W` share their colour, so this
      is the B2 state `B2(to_W, perp, towards)` (the corner's rule is the same table entry
      as before, `m = to_W`).
    + `s = away`: `N -> (1,2)`; the pair `{K,W}` is same-coloured, the lone robot `N` is at
      distance `2` from the row `y = 0`: `B+`.
    + `s = perp`: `N -> (2,1)`; the pair `{K,W}` is same-coloured, the lone robot is at
      distance `1`: `B+`. (The other choice of the adversary, `N -> (0,1)`, is a collision:
      `x`.)
    + `s = Idle`: `N` stays at `(1,1)`; the configuration is `K = (0,0)`, `W = (0,1)`,
      `N = (1,1)`: a bent cluster whose **corner is `W`** (colour `c`; its rule is still
      `to_W`, i.e. towards its same-coloured neighbour), whose same-coloured end is `K`
      (rule `perp`) and whose other end is `N` (rule `Idle`): a B2 state, *not* the B3
      pattern of Lemma 5.4. It is nevertheless fatal, in one further round: the corner
      `W` moves into the node of its same-coloured neighbour `K` (`W -> (0,0)`), `K` moves
      perpendicular to the line `KW` (the column `x = 0`), i.e. `K -> (1,0)` or
      `K -> (-1,0)`, and `N` stays at `(1,1)`; the adversary takes `K -> (-1,0)`, and the
      result is `W = (0,0)`, `K = (-1,0)`, `N = (1,1)`: the pair `{W,K}` is adjacent and
      same-coloured and `N` is adjacent to neither: a Type B configuration with a
      same-coloured pair, `B+`, **fatal** by Lemma 3.4. (The other choice `K -> (1,0)`
      gives the initial configuration again, and the adversary prefers the first.) So the
      cell is closed in **two** rounds.

      > (Correction 1, referee report of 21 October 2026: the report identified `N` as the
      > corner of the successor and applied Lemma 5.4; the corner is in fact `W`, so the
      > successor is a B2 state, and the cell is closed in two rounds, the second of which
      > ends in the same-coloured pair `B+` of Lemma 3.4.)
  * `r = Idle`: `W` stays and `K` moves into it: a collision, `x`.

*`m = to_N`* (`K` moves into `N`'s node `(1,1)`; `N` must vacate, so `s != towards` and
`s != Idle`).
  * `r = towards`: `W -> (1,0)`.
    + `s = towards`: a swap, `x`.
    + `s = away`: `N -> (1,2)`; the configuration is `K = (1,1)`, `W = (1,0)`,
      `N = (1,2)`: a *straight* (vertical) cluster with middle `K` (colour `c`), the
      "west" end `W` (colour `c`, rule `towards`) and the "east" end `N` (colour `c'`,
      rule `away`): by the symmetry of Section 1.3 this is the S2 state
      `S2(., towards, away)`, analysed in Section 5.5.
    + `s = perp`: `N -> (2,1)` (the adversary's choice); the configuration is `K = (1,1)`,
      `W = (1,0)`, `N = (2,1)`: a bent cluster with corner `K`: the B2 state
      `B2(to_N, towards, perp)`.
  * `r = away`: `W -> (-1,0)`.
    + `s = towards`: a swap, `x`.
    + `s = away`: `N -> (1,2)`; the configuration is `K = (1,1)`, `W = (-1,0)`,
      `N = (1,2)`: the pair `{K,N}` is adjacent and differently coloured and lies in the
      column `x = 1`; the lone robot `W` is at `(-1,0)`, at perpendicular distance `2` from
      that column: `B*` (Lemma 3.3(b)).
    + `s = perp`: `N -> (2,1)`; the pair `{K,N}` is in the row `y = 1`; the lone robot `W`
      is at `(-1,0)`, at perpendicular distance `1` from that row: `B`.
    + `s = Idle`: a collision, `x`.
  * `r = perp`: `W -> (0,1)` (the adversary's choice) or `(0,-1)`.
    + `s = towards`: a swap, `x`.
    + `s = away`: `N -> (1,2)`; the configuration is `K = (1,1)`, `W = (0,1)`,
      `N = (1,2)`: the pair `{K,N}` is adjacent and differently coloured, in the column
      `x = 1`; the lone robot `W` is at `(0,1)`, at perpendicular distance `1`: `B`.
    + `s = perp`: `W` and `N` each move sideways. The four combinations are:
      (i) `W -> (0,-1)`, `N -> (2,1)`: the configuration is `W = (0,-1)`, `K = (1,1)`,
      `N = (2,1)`: the pair `{K,N}` is in the row `y = 1` and the lone robot `W` is at
      perpendicular distance `2` from it: `B*` (Lemma 3.3(b));
      (ii) `W -> (0,-1)`, `N -> (0,1)`: the pair `{K,N}` is in the row `y = 1` and `W` is
      at perpendicular distance `2`: again `B*`;
      (iii) `W -> (0,1)`, `N -> (0,1)`: a **collision**, `x`;
      (iv) `W -> (0,1)`, `N -> (2,1)`: the configuration is `W = (0,1)`, `K = (1,1)`,
      `N = (2,1)`: a *straight* cluster in the row `y = 1`, whose middle is `K` (colour
      `c`) and whose same-coloured end is `W` (rule `perp`): the state
      `S2(., perp, perp)`, which is closed by the table of Lemma 5.5 (the row
      `m = perp`, `r = perp`, `s = perp` gives `A`).
      So the outcome of the cell is `B*` (or `x`), as the table says.

      > (Correction 2, referee report of 21 October 2026: the verification paragraph
      > claimed a Type B configuration with the pair in a column; with the two moves
      > written there the three robots are in fact a straight cluster in a row, and the
      > cell's four outcomes are the ones listed above.)
    + `s = Idle`: a collision, `x`.
  * `r = Idle`: `W` stays at `(0,0)`.
    + `s = towards`: a collision, `x`.
    + `s = away`: `N -> (1,2)`; the configuration is `K = (1,1)`, `W = (0,0)`,
      `N = (1,2)`: the pair `{K,N}` is adjacent and differently coloured, in the column
      `x = 1`; the lone robot `W` is at `(0,0)`, at perpendicular distance `1`: `B`.
    + `s = perp`: `N -> (2,1)`; the pair `{K,N}` is in the column `x = 1`; the lone robot
      `W` is at `(0,0)`, at perpendicular distance `1`: `B`.
    + `s = Idle`: a collision, `x`.

*`m = from_W`* (`K` moves to `(2,0)`, away from `W`; nobody has to vacate).
  * `r = towards` and `s = towards`: `W -> (1,0)` and `N -> (1,0)`: a collision, `x`.
  * `r = towards`:
    + `s = away`: `W -> (1,0)`, `N -> (1,2)`, `K -> (2,0)`: the configuration is
      `K = (2,0)`, `W = (1,0)`, `N = (1,2)`: the pair `{K,W}` is adjacent and same-coloured;
      the lone robot `N` is at perpendicular distance `2` from the row `y = 0`: `B+`.
    + `s = perp`: `N -> (0,1)` (the adversary's choice); the configuration is `K = (2,0)`,
      `W = (1,0)`, `N = (0,1)`: the pair `{K,W}` is same-coloured, the lone robot `N` is
      at distance `1`: `B+`.
    + `s = Idle`: `N` stays at `(1,1)`; the configuration is `K = (2,0)`, `W = (1,0)`,
      `N = (1,1)`: a bent cluster with corner `W` (colour `c`) whose ends `K` (colour `c`)
      and `N` (colour `c'`) do not share their colour: the B2 state
      `B2(from_W, towards, Idle)`.
  * `r = away`: `W -> (-1,0)`.
    + `s = towards`: `N -> (1,0)`; the configuration is `K = (2,0)`, `W = (-1,0)`,
      `N = (1,0)`: the pair `{K,N}` is adjacent and differently coloured, in the row
      `y = 0`; the lone robot `W` is at `(-1,0)`, on the line: `B`.
    + `s = away`: `N -> (1,2)`; the configuration is `K = (2,0)`, `W = (-1,0)`,
      `N = (1,2)`: pairwise distances `3, 3, 4`: **Type A**, `A`.
    + `s = perp`: `N -> (2,1)`; the configuration is `K = (2,0)`, `W = (-1,0)`,
      `N = (2,1)`: the pair `{K,N}` is adjacent and differently coloured, in the column
      `x = 2`; the lone robot `W` is at `(-1,0)`, at perpendicular distance `3`: `B*`.
    + `s = Idle`: `N` stays at `(1,1)`; the distances are `3, 2, 3`: **Type A**, `A`.
  * `r = perp`: `W -> (0,1)` (the adversary's choice).
    + `s = towards`: `N -> (1,0)`; the configuration is `K = (2,0)`, `W = (0,1)`,
      `N = (1,0)`: the pair `{K,N}` is adjacent and differently coloured, in the row
      `y = 0`; the lone robot `W` is at `(0,1)`, at perpendicular distance `1`: `B`.
    + `s = away`: `N -> (1,2)`; the distances are `3, 3, 2`: **Type A**, `A`.
    + `s = perp`: `N -> (2,1)`; the configuration is `K = (2,0)`, `W = (0,1)`,
      `N = (2,1)`: the pair `{K,N}` is adjacent and differently coloured, in the column
      `x = 2`; the lone robot `W` is at `(0,1)`, at perpendicular distance `2`: `B*`.
      (The other choice, `N -> (0,1)`, is a collision.)
    + `s = Idle`: `N` stays at `(1,1)`; the configuration is `K = (2,0)`, `W = (0,1)`,
      `N = (1,1)`: the pair `{W,N}` is adjacent and differently coloured, in the row
      `y = 1`; the lone robot `K` is at `(2,0)`, at perpendicular distance `1`: `B`.

      > (Correction 11, referee report of 21 October 2026: the pair was written `{A,B}`,
      > a leftover from the author's script; in this report's notation the pair is
      > `{W,N}`.)
  * `r = Idle`: `W` stays at `(0,0)`.
    + `s = towards`: `N -> (1,0)`; the configuration is `K = (2,0)`, `W = (0,0)`,
      `N = (1,0)`: a straight cluster with middle `N` (colour `c'`) and ends `W` and `K`,
      both of colour `c`: **fatal** by Lemma 5.2.
    + `s = away`: `N -> (1,2)`; the distances are `2, 3, 3`: **Type A**, `A`.
    + `s = perp`: `N -> (2,1)`; the configuration is `K = (2,0)`, `W = (0,0)`,
      `N = (2,1)`: the pair `{K,N}` is adjacent and differently coloured, in the column
      `x = 2`; the lone robot `W` is at `(0,0)`, at perpendicular distance `2`: `B*`.
    + `s = Idle`: `N` stays at `(1,1)`; the distances are `2, 2, 2`: **Type A**, `A`.

*`m = from_N`* (`K` moves to `(1,-1)`, away from `N`; nobody has to vacate).
  * `r = towards` and `s = towards`: a collision, `x`.
  * `r = towards`: `W -> (1,0)`.
    + `s = away`: `N -> (1,2)`; the configuration is `K = (1,-1)`, `W = (1,0)`,
      `N = (1,2)`: the pair `{K,W}` is adjacent and same-coloured, in the column `x = 1`;
      the lone robot `N` is at `(1,2)`, on that line: `B+`.
    + `s = perp`: `N -> (2,1)`; the pair `{K,W}` is same-coloured, the lone robot `N` is at
      distance `1` from the column `x = 1`: `B+`.
    + `s = Idle`: `N` stays at `(1,1)`; the configuration is `K = (1,-1)`, `W = (1,0)`,
      `N = (1,1)`: a straight (vertical) cluster with middle `W` (colour `c`) and ends
      `K` (colour `c`, rule `towards`) and `N` (colour `c'`, rule `Idle`): the S2 state
      `S2(., towards, Idle)`, analysed in Section 5.5.
  * `r = away`: `W -> (-1,0)`.
    + `s = towards`: `N -> (1,0)`; the configuration is `K = (1,-1)`, `W = (-1,0)`,
      `N = (1,0)`: the pair `{K,N}` is adjacent and differently coloured, in the column
      `x = 1`; the lone robot `W` is at `(-1,0)`, at perpendicular distance `2`: `B*`.
    + `s = away`: `N -> (1,2)`; the distances are `3, 3, 4`: **Type A**, `A`.
    + `s = perp`: `N -> (2,1)`; the distances are `3, 3, 4`: **Type A**, `A`.
    + `s = Idle`: `N` stays at `(1,1)`; the distances are `3, 2, 3`: **Type A**, `A`.
  * `r = perp`: `W -> (0,1)` (the adversary's choice).
    + `s = towards`: `N -> (1,0)`; the configuration is `K = (1,-1)`, `W = (0,1)`,
      `N = (1,0)`: the pair `{K,N}` is adjacent and differently coloured, in the column
      `x = 1`; the lone robot `W` is at `(0,1)`, at distance `1`: `B`.
    + `s = away`: `N -> (1,2)`; the distances are `3, 3, 2`: **Type A**, `A`.
    + `s = perp`: `N -> (2,1)`; the distances are `3, 3, 2`: **Type A**, `A`.
    + `s = Idle`: `N` stays at `(1,1)`; the configuration is `K = (1,-1)`, `W = (0,1)`,
      `N = (1,1)`: the pair `{W,N}` is adjacent and differently coloured, in the row
      `y = 1`; the lone robot `K` is at `(1,-1)`, at perpendicular distance `2`: `B*`.

      > (Correction 11, referee report of 21 October 2026: the pair was written `{A,B}`,
      > a leftover from the author's script; in this report's notation the pair is
      > `{W,N}`.)
  * `r = Idle`: `W` stays at `(0,0)`.
    + `s = towards`: `N -> (1,0)`; the configuration is `K = (1,-1)`, `W = (0,0)`,
      `N = (1,0)`: a bent cluster with corner `N` (colour `c'`) whose ends `K` (colour
      `c`) and `W` (colour `c`) share their colour: **fatal** by Lemma 5.4.
    + `s = away`: `N -> (1,2)`; the distances are `2, 3, 3`: **Type A**, `A`.
    + `s = perp`: `N -> (2,1)`; the distances are `2, 3, 3`: **Type A**, `A`.

      > (Correction 11, referee report of 21 October 2026: the third distance was printed
      > as `4`; the positions are `K = (1,-1)`, `W = (0,0)`, `N = (2,1)`, so the distances
      > are `2, 3, 3`. The conclusion (Type A) is unaffected.)
    + `s = Idle`: `N` stays at `(1,1)`; the distances are `2, 2, 2`: **Type A**, `A`.

*`m = Idle`* (`K` stays at `(1,0)`; then `r != towards` and `s != towards`, otherwise a
collision).
  * `r = away`: `W -> (-1,0)`.
    + `s = towards`: a collision, `x`.
    + `s = away`: `N -> (1,2)`; the distances are `2, 2, 4`: **Type A**, `A`.
    + `s = perp`: `N -> (2,1)`; the distances are `2, 2, 4`: **Type A**, `A`.
    + `s = Idle`: `N` stays at `(1,1)`; the configuration is `K = (1,0)`, `W = (-1,0)`,
      `N = (1,1)`: the pair `{K,N}` is adjacent and differently coloured, in the column
      `x = 1`; the lone robot `W` is at `(-1,0)`, at perpendicular distance `2`: `B*`.
  * `r = perp`: `W -> (0,1)` (the adversary's choice).
    + `s = towards`: a collision, `x`.
    + `s = away`: `N -> (1,2)`; the distances are `2, 2, 2`: **Type A**, `A`.
    + `s = perp`: `N -> (2,1)`; the distances are `2, 2, 2`: **Type A**, `A`.
    + `s = Idle`: `N` stays at `(1,1)`; the configuration is `K = (1,0)`, `W = (0,1)`,
      `N = (1,1)`: a bent cluster with corner `N` whose ends share their colour: **fatal**
      by Lemma 5.4. (The other choice, `W -> (0,-1)`, gives a Type B configuration with
      the pair `{K,N}` and the lone robot at distance `1`; the adversary prefers the
      former.)
  * `r = Idle`: `W` stays at `(0,0)`.
    + `s = towards`: a collision, `x`.
    + `s = away`: `N -> (1,2)`; the configuration is `K = (1,0)`, `W = (0,0)`,
      `N = (1,2)`: the pair `{K,W}` is adjacent and same-coloured, the lone robot `N` is at
      perpendicular distance `2` from the row `y = 0`: `B+`.
    + `s = perp`: `N -> (2,1)`; the pair `{K,W}` is same-coloured, the lone robot is at
      distance `1`: `B+`. (The other choice, `N -> (0,1)`, gives the configuration
      `K = (1,0)`, `W = (0,0)`, `N = (0,1)`, whose corner is `W` and whose ends `K`
      (colour `c`) and `N` (colour `c'`) do *not* share their colour: a B2 state, not the
      B3 pattern of Lemma 5.4. The adversary takes the `B+` outcome above, which is fatal
      by Lemma 3.4.)

      > (Correction 1, referee report of 21 October 2026: the same corner/ends confusion
      > as in the cell `to_W`/`perp`/`Idle` above; the tag `B+` of the cell is right, but
      > the justification is not Lemma 5.4.)
    + `s = Idle`: nothing moves: the cluster is frozen: `F`.

This completes the table of Lemma 5.6, **provided** the hand-off states are closed:
`S2(., away, towards)`, `S2(., towards, away)`, `S2(., towards, Idle)`, `B2(to_W, perp,
towards)`, `B2(to_N, towards, perp)`, `B2(from_W, towards, Idle)`, and the states
`B2(., perp, towards)`, `B2(., towards, perp)`, `B2(., towards, Idle)` that occur in
Lemma 5.5. These are closed in Section 5.7. ∎

### 5.7 The hand-off states

Six states are referred to above; they are the only places where the analysis of one
pattern refers to another. We close them here.

**(i) `S2(., away, towards)` and `S2(., towards, away)`** (Lemma 5.6, `m = to_W`,
`r = away`, `s = towards`; and its mirror). The straight cluster has the middle of colour
`c`, the west end of colour `c` with rule `away`, the east end of colour `c'` with rule
`towards`, and an *unknown* rule for the middle (a different table entry). In the table of
Lemma 5.5 these are the lines with `r = away`, `s = towards`: the middle's rule `towards_W`
gives the rigid Westward march (`F`), the rule `towards_E` gives `x` (a swap: the middle
moves into the east end's node and the east end moves into the middle's old node), the rule
`perp` gives `B*` (the pair `{M,E}` is in the column `x = 1` and the lone robot `W` is at
perpendicular distance `2` from it, as the verification of Lemma 5.5 says), and the rule
`Idle` gives `x` (a collision: the east
end moves into the middle's node while the middle stays). The mirror state
`S2(., towards, away)` gives, in the same order: `x` (a swap), the rigid Eastward march
(`F`), `B+` (the pair `{W,M}` is same-coloured) and `x` (a collision). So both states are
closed: either the cluster marches rigidly (and is confined to one row, `F`) or the
outcome is fatal or is a Type B configuration of the required kind.

> (Correction 11, referee report of 21 October 2026: the `perp` reading was described with
> the pair in the column `x = 2` and the lone robot at distance `3`; the pair is in the
> column `x = 1` and the lone robot is at perpendicular distance `2`, as the verification
> of Lemma 5.5 says. The tag `B*` is unchanged.)

**(ii) `S2(., towards, Idle)`** (Lemma 5.6, `m = from_N`, `r = towards`, `s = Idle`).
The straight cluster has the middle of colour `c`, the end of colour `c` with rule
`towards`, the other end of colour `c'` with rule `Idle`, and an unknown rule for the
middle. In the table of Lemma 5.5 these are the lines with `r = towards`, `s = Idle`:
`m = towards_W` gives `x` (a swap), `m = towards_E` gives `x` (a collision), `m = perp`
gives the hand-off `B2(., towards, Idle)`, and `m = Idle` gives `x` (a collision). So this
state is closed if `B2(., towards, Idle)` is; we do that next.

**(iii) `B2(., towards, Idle)`** (Lemma 5.5, `m = perp`, `r = towards`, `s = Idle`). The
bent cluster has the corner of colour `c` (with an unknown rule, a different table entry),
the same-coloured end with rule `towards` and the other end with rule `Idle`. By the table
of Lemma 5.6 (the corner's rule is one of the five) this is the family
`B2(to_W, towards, Idle)`, `B2(to_N, towards, Idle)`, `B2(from_W, towards, Idle)`,
`B2(from_N, towards, Idle)`, `B2(Idle, towards, Idle)`. The first is illegal (a **swap**:
the corner moves into the same-coloured end's node while the end moves into the corner's
node), the second and the last are illegal (a **collision**: the corner moves into the
idle end's node, resp. the same-coloured end moves into the corner's node while the
corner stays); the
third is the 2-round cycle of (iv) below; the fourth is the state `S2(., towards, Idle)`
of (ii), which is closed by (ii)+(iii) — the two states are each other's successors, and
the corresponding two configurations are the same up to the swap of the roles of the
corner and of the same-coloured end. We verify that pair of states explicitly.

> (Correction 11, referee report of 21 October 2026: the illegality of the cell
> `B2(to_W, towards, Idle)` was described as a collision; it is a swap. The conclusion
> (the state is illegal) is unchanged.)

*State `B2(from_N, towards, Idle)`.* Corner `K = (1,0)` (colour `c`), same-coloured end
`W = (0,0)` (rule `towards`), other end `N = (1,1)` (rule `Idle`); the corner's rule is
`from_N`, i.e. `K` moves to `(1,-1)`. Round 1: `K -> (1,-1)`, `W -> (1,0)` (into `K`'s
old node), `N` stays at `(1,1)`. The configuration is now the *vertical* straight cluster
`K = (1,-1)`, `W = (1,0)`, `N = (1,1)`, whose middle is `W` (colour `c`): this is the S2
state with the same-coloured end `K` (rule `towards`, the rule for the view "own colour
`c`, one neighbour of colour `c`"), the other end `N` (rule `Idle`), and an unknown rule
for the middle `W` (the entry for the view "own colour, two opposite neighbours of
different colours").

*State `S2(., towards, Idle)`.* Middle `W = (1,0)` (colour `c`), same-coloured end
`K = (1,-1)` (rule `towards`), other end `N = (1,1)` (rule `Idle`).
* if the middle's rule is `towards` (towards its same-coloured end `K`): `W -> (1,-1) =
  K`'s node, while `K -> (1,0) = W`'s old node: a **swap**, `x`.
* if the middle's rule is `towards` the other end `N`: `W -> (1,1) = N`'s node, while `N`
  stays: a **collision**, `x`.
* if the middle's rule is `Idle`: `W` stays and `K -> (1,0) = W`'s node: a **collision**,
  `x`.
* if the middle's rule is `perp`: `W -> (0,0)` or `(2,0)`; `K -> (1,0)`; `N` stays at
  `(1,1)`. The configuration is `W = (0,0)`, `K = (1,0)`, `N = (1,1)`: a bent cluster with
  corner `K` (colour `c`), the same-coloured end `W` (colour `c`, rule: `W` sees only `K`,
  of its own colour, so the rule is the one for the view "own colour `c`, one neighbour of
  colour `c`", i.e. `towards`), and the other end `N` (rule `Idle`). The corner's rule is
  the entry for the view "own colour `c`, two perpendicular neighbours of different
  colours", which is the *same* entry as in the state `B2(from_N, towards, Idle)` (the
  colours of the two neighbours are `c` and `c'` and the corner's own colour is `c` in both
  cases), so the successor state is again `B2(from_N, towards, Idle)`, and the
  *positions* have returned to those of round 1 of that state. Hence the two states
  `B2(from_N, towards, Idle)` and `S2(., towards, Idle)` form a cycle of length `2` in
  which the positions of the three robots repeat: the cluster is confined to at most six
  nodes, so `F` (Lemma 3.2) — unless a colour action breaks the cycle, see Section 6.

**(iv) `B2(from_W, towards, Idle)`** (Lemma 5.6, `m = from_W`, `r = towards`,
`s = Idle`). Corner `K = (1,0)` (colour `c`, rule `from_W`), same-coloured end `W = (0,0)`
(rule `towards`), other end `N = (1,1)` (rule `Idle`). Round 1: `K -> (2,0)` (away from
`W`), `W -> (1,0)` (into `K`'s old node), `N` stays at `(1,1)`. The configuration is now
`K = (2,0)`, `W = (1,0)`, `N = (1,1)`: a bent cluster whose corner is `W` (colour `c`),
whose same-coloured end is `K` (colour `c`, rule `towards`) and whose other end is `N`
(colour `c'`, rule `Idle`); the corner's rule is again the entry for the view "own colour
`c`, two perpendicular neighbours of different colours" — the same entry as before. Round 2:
the corner `W` moves away from its same-coloured end `K` (which is at `(2,0)`, i.e. East
of `W`): `W -> (0,0)`; `K -> (1,0)` (into `W`'s old node, since `K`'s rule is `towards`);
`N` stays at `(1,1)`. The configuration is `W = (0,0)`, `K = (1,0)`, `N = (1,1)`: this is
exactly the initial configuration of the state (the corner is again `K` at `(1,0)`, the
same-coloured end again `W` at `(0,0)`, the other end again `N` at `(1,1)`), and the same
three rules apply to it. Hence the positions repeat after two rounds: the cluster is
confined to at most six nodes, `F`.

**(v) `B2(to_W, perp, towards)`** (Lemma 5.6, `m = to_W`, `r = perp`, `s = towards`).
Corner `K = (1,0)` (colour `c`, rule `to_W`), same-coloured end `W = (0,0)` (rule `perp`),
other end `N = (1,1)` (rule `towards`). Round 1: `K -> (0,0)` (into `W`'s node); `W` must
vacate: its rule is `perp`, so the adversary lets `W -> (0,1)`; `N -> (1,0)` (into `K`'s old
node). The configuration is `K = (0,0)`, `W = (0,1)`, `N = (1,0)`: a bent cluster with
corner `K` and the same-coloured end `W`; the corner's rule is the same entry as before
(`to_W`). Round 2: `K -> (0,1)` (into `W`'s node); `W -> (1,1)` (perpendicular, the
adversary's choice); `N -> (0,0)` (into `K`'s old node). The configuration is `K = (0,1)`,
`W = (1,1)`, `N = (0,0)`. Round 3: `K -> (1,1)`; `W -> (1,0)`; `N -> (0,1)`: the
configuration is `K = (1,1)`, `W = (1,0)`, `N = (0,1)`. Round 4: `K -> (1,0)`; `W -> (0,0)`
(the adversary's choice); `N -> (1,1)`: the configuration is `K = (1,0)`, `W = (0,0)`,
`N = (1,1)` — the initial configuration of the state. The positions repeat after four
rounds: the cluster is confined to at most six nodes, `F`.

**(vi) `B2(to_N, towards, perp)`** (Lemma 5.6, `m = to_N`, `r = towards`, `s = perp`).
Corner `K = (1,0)` (colour `c`, rule `to_N`), same-coloured end `W = (0,0)` (rule
`towards`), other end `N = (1,1)` (rule `perp`). Round 1: `K -> (1,1)` (into `N`'s node);
`N` must vacate: the adversary lets `N -> (0,1)`; `W -> (1,0)` (into `K`'s old node). The
configuration is `K = (1,1)`, `W = (1,0)`, `N = (0,1)`. Round 2: the corner `K` moves
towards its other end `N` (which is West of `K`): `K -> (0,1)`; `N` must vacate: the
adversary lets `N -> (0,0)`; `W -> (1,1)` (into `K`'s old node). The configuration is
`K = (0,1)`, `W = (1,1)`, `N = (0,0)`. Round 3: `K -> (0,0)` (towards `N`, which is South
of `K`); `W -> (0,1)` (into `K`'s old node); `N` must vacate sideways, and the adversary
lets `N -> (1,0)` (perpendicular, East: the move `N -> (0,1)` is **not** available to
`N`, because `N` sees `K` to the North and its rule is `perp`). The configuration is
`K = (0,0)`, `W = (0,1)`, `N = (1,0)`. Round 4: `K -> (1,0)` (towards `N`, which is East
of `K`); `W -> (0,0)` (into `K`'s old node); `N -> (1,1)` (perpendicular, North). The
configuration is `K = (1,0)`, `W = (0,0)`, `N = (1,1)` — the initial configuration of the
state. The positions repeat after four rounds, and the cluster is confined to the four
nodes of one `2 x 2` block: `F` (Lemma 3.2).

> (Correction 3, referee report of 21 October 2026: the report claimed a collision in
> three rounds, but the move prescribed for the lone robot in round 3 (`N -> (0,1)`) is
> illegal, because `N`'s rule is `perp` and it sees `K` to the North; the state is fatal
> all the same, by the four-round cycle given here, so the outcome tag is `F`.)

**(vii) `B2(., perp, towards)` and `B2(., towards, perp)`** (from Lemma 5.5). These are
the B2 states whose corner's rule is an *unknown* entry (the entry for the view "own
colour `c`, two perpendicular neighbours of different colours"); they are the families
`B2(to_W, perp, towards)`, `B2(to_N, perp, towards)`, `B2(from_W, perp, towards)`,
`B2(from_N, perp, towards)`, `B2(Idle, perp, towards)` and the corresponding `towards, perp`
families. Every member of these families appears in the table of Lemma 5.6, and each of
them is fatal or a Type B configuration of the required kind:

* `B2(to_W, perp, towards)`: the 4-round cycle of (v): `F`.
* `B2(to_N, perp, towards)`: by the table of Lemma 5.6 (`m = to_N`, `r = perp`,
  `s = towards`) the outcome is `x` (a swap): fatal.
* `B2(from_W, perp, towards)`: by the table (`m = from_W`, `r = perp`, `s = towards`) the
  outcome is `B`: a Type B configuration of the required kind (the pair `{K,N}` is
  differently coloured and the lone robot `W` is at perpendicular distance `1` from the
  row of the pair).
* `B2(from_N, perp, towards)`: by the table (`m = from_N`, `r = perp`, `s = towards`) the
  outcome is `B`: likewise.
* `B2(Idle, perp, towards)`: by the table (`m = Idle`, `r = perp`, `s = towards`) the
  outcome is `x` (a collision): fatal.
* `B2(to_W, towards, perp)`: by the table (`m = to_W`, `r = towards`, ...) a swap: fatal.
* `B2(to_N, towards, perp)`: the 4-round cycle of (vi): `F`.
* `B2(from_W, towards, perp)`: by the table (`m = from_W`, `r = towards`, `s = perp`) the
  outcome is `B+` (a Type B configuration with a same-coloured pair): fatal by Lemma 3.4
  (the pair's rule is `towards`, i.e. a swap), except in the residual case of Section 6.
* `B2(from_N, towards, perp)`: by the table (`m = from_N`, `r = towards`, `s = perp`) the
  outcome is `B+`: same.
* `B2(Idle, towards, perp)`: by the table (`m = Idle`, `r = towards`, ...) a collision:
  fatal.

This closes all hand-offs. ∎

---

## 6. The colour actions

Everything above is a statement about the *moves*; the moves do not depend on the colour
action attached to a rule. This is true of a **single** round: the arguments that run over
several rounds (Lemmas 3.3 and 3.4, and the marches and cycles of Section 5.7) are closed
round by round, as the induction in Lemma 3.3(b) shows. The colour action matters
whenever the analysis continues into a second round, i.e. in the lines whose outcome is
`F` (a march or a cycle) and in the lines whose outcome is `B+` (a same-coloured pair).

**(a) The `B+` lines.** A `B+` outcome is a Type B configuration whose pair has two robots
of the same colour. In a Type B configuration the pair's two robots are each adjacent to
the other one and to *neither* the third robot; hence both of them see exactly one
occupied neighbour, of the robot's own colour, i.e. they have the *same* view type and the
*same* rule. Lemma 3.4 applies: the configuration is fatal unless the rule for that view
type is "`Idle` **and** change the colour".

Suppose first that we are **not** in that exceptional case. Then the pair's rule is one of
`towards` (a swap: illegal), `perp` (the adversary moves the pair to the side away from
`Z`, so that it stays adjacent and translates for ever, while `Z` is confined to its row:
the visited set is contained in the two columns of the pair together with one row, a
proper subset of `T`: fatal) or `away` (the pair separates; the successor is the
all-isolated configuration — fatal by Theorem 1 of the main report — **unless** the lone
robot `Z` happens to be adjacent to one of the two after the move. In that case the
successor is again a Type B configuration, whose adjacent pair is `{A,Z}` or `{B,Z}`, and
the analysis continues with the *new* pair: if the new pair is same-coloured, Lemma 3.3(a)
applies (provided the third robot is at perpendicular distance `>= 2` from the line of the
new pair), and if it is differently coloured, Lemma 3.3(b) applies (under the same
provision). The case in which the third robot is *on* the line of the new pair is the
open recursion of item (O3b) below: the rules of the new pair are unknown, so the
configuration has to be analysed anew, and this file does not do that.)

The exceptional case ("`Idle` **and** change the colour") is the residual of item (O3b),
and it is where this file is conditional. In it the pair stays in place and *both* of its
robots change colour, because they have the same view and therefore apply the same rule.
So the pair is still a **same-coloured** pair -- it does not become differently coloured --
and the third robot `Z` is isolated. The configuration is therefore again a Type B
configuration with a same-coloured pair, and the same argument applies to the next round
*with the rule of the new colour* (`tau(c')`), which need not be `Idle`: this is the gap
that the referee report identifies (Errors 7 and 8). The colours report's Lemma B closes
the case in the regime in which **both** same-colour rules are "`Idle` and change the
colour" (the regime of the standard chain): the pair then oscillates in colour in place,
and `Z` is confined to two nodes chosen so that neither of them is adjacent to the pair
(Lemma B's argument: one chooses a direction `d` such that neither `z` nor `z+d` is
adjacent to a member of the pair, and lets `Z` oscillate between the two nodes; such a
direction always exists, because the only nodes all four of whose neighbours are adjacent
to the pair are the two nodes of the pair themselves). The general case -- the rule of the
other colour being `away` or `perp` -- is **open**: see Section 7, item 1, and the referee
report.

> (Correction 8, referee report of 21 October 2026: "the pair never moves" after the flip
> is not justified (the pair then applies the rule of the *new* colour), and "move `Z` East
> so that `Z` stays at distance `>= 2` from the pair" is false in general (in a Type B
> configuration the lone robot may be on the line of the pair); the argument above replaces
> both, and the conclusion of the file is now the conditional one of Theorem 2.)
>
> (Correction 7, referee report of 21 October 2026: the report claimed here that the `B+`
> lines are "fatal outright", while Lemma 3.4 and Theorem 2 kept a caveat; the caveat is
> now stated consistently in Theorem 2, in Lemma 3.4 and in Section 7, item 1, and the
> colours report's Lemma B is cited for the regime in which it is settled.)

**(b) The `F` lines.** There are seven of them: two marches, three cycles and two frozen
states.

* **The two marches** (`m = towards_W`, `r = away`, `s = towards` and its mirror
  `m = towards_E`, `r = towards`, `s = away` in the S2 state). Here the three robots
  translate rigidly, and the *positions* of the successor configuration are the same shape,
  so the analysis of the same state applies again. The colours of the state are: the middle
  and the west end of colour `c`, the east end of colour `c'`. If the colour action of one
  of the three rules changes a colour, the successor configuration has a different colour
  pattern, and we are in one of the following situations:
  * the west end changes colour: the two ends then have the same colour and the middle
    differs: the S3 state, which is **fatal** (Lemma 5.2);
  * the east end changes colour: all three have the same colour: the S1 state, **fatal**
    (Lemma 5.1);
  * the middle changes colour: the middle and the east end now share their colour, so the
    successor is again an S2 state (the mirror image of the one of Lemma 5.5). Its three
    rules may now be attached to *new* table entries (the neighbours' colours changed), so
    they are unknown; but the table of Lemma 5.5 is indexed by the *roles* of the three
    rules and covers all `4 x 4 x 4` assignments, so the successor is again either a
    march, a fatal outcome, or a Type B configuration of the required kind. If it is a
    march, that march is horizontal (the two march lines of the table consist of
    horizontal moves only), so the cluster stays in its row.
  * if several colours change at once, the successor is again an S1, an S3 or an S2 state
    (the shape is unchanged, only the colours move), and the same conclusion holds.
  In short: the march either continues (the cluster is confined to one row for ever: `F`)
  or the successor state is fatal or is the travelling configuration.

* **The three cycles** (states (iii), (iv), (v) of Section 5.7). In each of them the two
  same-coloured robots exchange their roles from one round to the next; the rules involved
  are the rule for the view "own colour `c`, one neighbour of colour `c`" (the rule of the
  same-coloured end) and the rule for the view "own colour `c`, two perpendicular (resp.
  opposite) neighbours of different colours" (the rule of the corner, resp. of the middle
  of the straight cluster). We check the three possible colour actions in each cycle.
  Recall that the tables of Lemma 5.5 and Lemma 5.6 are indexed by the *roles* of the
  three rules and not by the table entries, so they apply to any successor state of the
  same colour pattern, whatever the entries are.

  * **State (iii)**, the pair of states `B2(from_N, towards, Idle)` and
    `S2(., towards, Idle)`, whose colours are: the corner (resp. the middle) and the
    same-coloured end of colour `c`, the other end of colour `c'`.
    - the corner (resp. the middle) changes colour: in the bent state the successor is the
      straight cluster whose two ends both have the corner's new colour: the S3 state,
      **fatal** (Lemma 5.2); in the straight state the successor is again an S2 state (the
      middle and one end now share their colour), with possibly new table entries: by the
      table of Lemma 5.5 it is fatal, or a Type B configuration of the required kind, or a
      march (and then the cluster stays in its row).
    - the same-coloured end changes colour: in the bent state the successor is the bent
      cluster whose corner and one end share their colour, i.e. a B2 state with possibly
      new table entries: by the table of Lemma 5.6 it is fatal or a Type B configuration of
      the required kind; in the straight state the successor is the straight cluster whose
      two ends share their colour: the S3 state, **fatal**.
    - the other end changes colour: in the bent state the successor is a cluster in which
      all three robots have the same colour: **fatal** (Lemma 5.3 or Lemma 5.1, according
      to the shape); in the straight state, the same.
  * **State (iv)**, the state `B2(from_W, towards, Idle)`, whose colours are: the corner
    and the same-coloured end of colour `c`, the other end of colour `c'`.
    - the corner changes colour: the successor is the bent cluster whose two ends both
      have the corner's new colour: the B3 state, **fatal** (Lemma 5.4);
    - the same-coloured end changes colour: the successor is again a B2 state (the corner
      and one end share their colour) with possibly new table entries: by the table of
      Lemma 5.6 it is fatal or a Type B configuration of the required kind;
    - the other end changes colour: all three robots have the same colour: **fatal**.
  * **State (v)**, the state `B2(to_W, perp, towards)`, whose colours are: the corner and
    the same-coloured end of colour `c`, the other end of colour `c'`.
    - the corner changes colour: the successor is again a B2 state (the corner and one end
      share their colour) with possibly new table entries: by the table of Lemma 5.6 it is
      fatal or a Type B configuration of the required kind;
    - the same-coloured end changes colour: the successor is the bent cluster whose two
      ends both have the end's new colour: the B3 state, **fatal** (Lemma 5.4);
    - the other end changes colour: all three robots have the same colour: **fatal**.

  So the cycles are closed as well: either the cycle continues (the cluster is confined to
  finitely many nodes: `F`) or the successor state is fatal or is the travelling
  configuration.

* **The two frozen states** (the S2 state `m = Idle`, `r = Idle`, `s = Idle` and the B2
  state `m = Idle`, `r = Idle`, `s = Idle`). Here nothing moves in the current round.
  There are two branches, which are **not** exclusive:
  - **(a) the colours change and the new entry of some robot prescribes a move.** The
    successor configuration is then one of the S1, S3, S2 or B2 states analysed above (a
    colour change turns one of the three colour patterns into another), and the analysis
    continues there. The round count then grows, which is why the bound of Theorem 2 is
    stated for the regime in which no rule carries a colour change.
  - **(b) no robot moves.** The colour configuration (three bits) takes only finitely many
    values, and the view of a robot is determined by the positions and by the colours, so
    the colour configuration evolves deterministically on a finite set: it is eventually
    periodic, and the adversary repeats the cycle. The positions never change, so the
    visited set is three nodes: `F`.

  > (Correction 9, referee report of 21 October 2026: the original version treated "the
  > colours keep changing" and "the positions do not change" as one branch; a colour
  > change may give a robot a moving rule, in which case the cluster is no longer frozen
  > and the successor is one of the states of Sections 5.1-5.6. The two branches are now
  > separated.)

---

## 7. The list of the cases that could not be closed, and why

1. **The colour action of the same-colour rule ("`Idle` and change the colour").** This is
   the residual case of Theorem 2 (case 4) and of Lemma 3.4: it is exactly the
   open item **(O3b)** of the main report ("the colour changes attached to the *other*
   rules"), and it is also the gap in the proof of Theorem 2, Part 1 of the main report
   that we recorded in Lemma 3.4. The colours report's **Lemma B** closes it in the regime
   in which **both** same-colour rules are "`Idle` and change the colour" (the regime of
   the standard chain): the pair then oscillates in colour in place and the third robot is
   confined to two nodes. *What would close it in general:* the four-case analysis of the
   rule of the **other** colour (the same-colour rule `tau(c')` of the colour the pair
   takes after the flip), namely: `Idle` (with or without a flip) — the pair never moves
   and the third robot is confined, as in Lemma B; `towards` — the pair swaps, illegal;
   `away` — the pair separates, and unless the third robot happens to become adjacent to
   one of the two (in which case Lemma 3.3(a) or 3.3(b) applies to the *new* pair) the
   three robots become pairwise non-adjacent; `perp` — the adversary moves the pair to the
   same side, so that it stays adjacent and translates, and the visited set is two columns
   and one row. This is the repair proposed by the referee report of 21 October 2026
   (Errors 7 and 8); it is **not** carried out here, and the residual therefore remains
   open. Note that this is a single table entry per colour pair, so it is a small,
   separate case analysis.

   The other points at which the analysis of this file is conditional are the marches and
   the frozen states of Section 6, where a colour change replaces the table entry that a
   robot applies in the next round: the *outcomes* of the analysis are unaffected
   (Section 6), but the bound "within at most four rounds" of Theorem 2 is stated for the
   regime in which no rule carries a colour change, and the termination of the iteration
   in the general regime is open (the remark after Theorem 2).

   A third point is the *recursion* of Section 6(a): in the reading `away` of the
   same-colour rule, the lone robot may become adjacent to one of the two members of the
   pair, so that the successor is a Type B configuration with a **new** pair, whose rules
   are unknown. The analysis of the new configuration is not finished here (it is the gap
   G1 of the referee report of 21 October 2026, and it is the same statement that the
   branches report's Lemma 2.2 was meant to supply).

2. **The outcome of the Type B configurations that the analysis reaches.** The present file
   only proves that the cluster configurations are fatal or lead to a Type B configuration
   with the *shape* required by Theorem 2 of the main report (a differently coloured pair,
   the lone robot on the line of the pair or at distance `1` from it). It does **not**
   prove that the pair then travels rigidly, nor what happens at the first meeting. Those
   are items **(O2)** (the exhaustive list of meeting outcomes), **(O3)** (the colours of the
   lone robot at every meeting) and **(O4)** (the direction of the turns) of the main
   report. *What would close them:* the finite case analysis on the rule table that the
   main report describes in Section 7.

3. **The initial configuration.** The present file does not use the "adjacent-pair lemma"
   of the round-2 report (that some reachable configuration has an adjacent pair). It does
   not need it: it applies to any Type C configuration that is ever reached. Item **(O5)**
   of the main report is therefore still open in the sense that it is not addressed here.

4. **The small sides.** Everything above is proved for `C, R >= 6`; the distances used in
   the tables are at most `4` in each coordinate, so the wrap-around does not interfere for
   `C, R >= 6` (the checker of Section 9 confirms that the classification of the outcomes
   is the same on `6 x 6`, `9 x 9` and `12 x 12`). For `C = 4` or `R = 4` the analysis
   would have to be redone; this is irrelevant for Statement S, which forces
   `C, R >= 6` when `3 | C` and `3 | R`.

5. **What is *not* claimed.** In particular we do **not** claim that a Type C configuration
   is always fatal: the tables show that in several states the adversary's best move leaves
   a Type B configuration (the travelling configuration), which is exactly what we are
   allowed to conclude.

---

## 8. What this gives for Statement S, and what it does not

**Statement S** of the main report is: if `3 | C` and `3 | R`, then no algorithm with three
robots and two colours solves PTE on the `C x R` torus.

**What this file gives.**

* Item **(O1)** of the main report is closed *for the cluster configurations*: a
  configuration in which the three robots form a cluster (a path of three robots, straight
  or bent — which includes the shape the brief calls "Type D") is either fatal, or the
  execution leaves it within at most four rounds and reaches the travelling configuration
  of Theorem 2 of the main report (in the regime in which no rule carries a colour change;
  in the general regime the outcomes are the same, but the round bound is not established:
  the remark after Theorem 2). In particular, a correct algorithm can never spend an
  unbounded time in a cluster: it either dies or it is reduced to a pair plus a frozen
  landmark.
* The four "symmetric" cluster patterns (all three the same colour, or the two ends the
  same colour) are **fatal in every case**, in both shapes. So in a correct algorithm, the
  two robots that are furthest apart in a cluster (the two ends) must always have
  *different* colours.
* The last remaining shape of cluster, in which the corner and one end share their colour,
  is not fatal in general: it can lead to the travelling configuration. This is consistent
  with the known algorithm B of the round-2 report, whose initial configuration is a
  straight cluster `1,2,2` (the middle and one end share a colour) and whose first two
  rounds take it through a bent cluster to a travelling configuration — exactly the path
  the tables of Sections 5.5-5.6 describe.

**What this file does not give.** Statement S is still open, and the gap is unchanged in
kind: after (O1), the execution is in a Type B configuration, and the remaining items
(O2)-(O5) of the main report — the exhaustive analysis of the meetings, the colours of the
lone robot, the direction of the turns, the initial configuration — are still open. The
present file contributes one of them (O1), with the residual conditional case of item 1 of
Section 7 and with the round bound of Theorem 2 stated for the regime in which no rule
carries a colour change.

---

## 9. The computer check (not a proof)

The tables of Sections 5.1-5.6 are hand-derived. To check the *arithmetic* of every line
(the adjacency relations, the distances, the collisions and the swaps), the file
`search/torus-two-colours-cluster/check_tables.py` re-computes, for each state, the type of
the configuration that each admissible combination of the adversary's choices produces.
The script is about 200 lines and runs in a second; it was run on the `6 x 6`, `9 x 9` and
`12 x 12` tori and gives the same classification on all three (the outcomes only depend on
distances up to `4`, so this is expected). It found two slips in my hand tables, both
corrected above:

* the S2 state `m = towards_E`, `r = perp`, `s = Idle`: I had written `B*` (a Type B
  configuration with the lone robot at distance `>= 2` from the line of the pair); the
  correct outcome is a **collision** (`E` stays at `(2,0)` while `M` moves into it);
* the B2 state `m = to_N`, `r = perp`, `s = away`: I had written `B*`; the correct outcome
  is `B` (the pair `{K,N}` lies in the column `x = 1` and the lone robot `W` is at
  perpendicular distance `1`, not `2`, from that column).

Two further scripts in the same directory compare the tables *as written in the report*
with the checker's output: `compare_tables.py` holds an independent copy of the two tables
and compares it with the checker (0 mismatches over the 144 states), and
`check_report_tables.py` parses the markdown of the two tables out of this file and
compares the 87 explicitly listed rows with the checker (0 mismatches; the remaining rows
are the "any" shorthand, which is checked by `compare_tables.py`). The script's output for
every state is listed in `out_6x6.txt`, `out_9x9.txt`, `out_12x12.txt` in the same
directory. The scripts check the arithmetic of the tables; they do **not** prove them, and
no part of the argument above depends on them.

---

## 10. Confidence

* **Model, the view classification (Lemma 2.1), the configuration classification
  (Theorem 1):** high confidence (95%). The configuration classification is a two-line
  argument (the torus graph is triangle-free for `C, R >= 4`), and it corrects the brief's
  description of Type D.
* **Lemmas 3.1-3.4:** high confidence (90%). Lemma 3.3(b) rests on the observation that the
  two robots of a differently coloured pair have *different* view types and hence
  independent rules, and on the explicit enumeration of the `16` combinations of those two
  rules; the two "turning" combinations `(towards, perp)` and `(perp, towards)` are handled
  by a four-round oscillation of the pair inside one `2 x 2` block (chosen on the side of
  the line that is away from the lone robot), which I checked by hand and which is the part
  I would re-check first. Lemma 3.4 records a gap in the main report rather than closing
  it.
* **Lemmas 5.1-5.4 (the four symmetric patterns are fatal):** high confidence (90%). They
  are short, and the checker confirms every line.
* **Lemmas 5.5-5.6 (the two asymmetric patterns) and the hand-offs of Section 5.7:**
  confidence 80-85%. Every line of the two tables was checked arithmetically by the
  script, and every hand-off was traced by hand with explicit positions; the risk is in
  the *reasoning* about the hand-offs (the "same table entry" claims, i.e. that the
  successor state uses the same rule for the corner) rather than in the arithmetic.
* **Theorem 2 as a whole:** about 80%. It is conditional on the residual case of
  Section 7, item 1 ("`Idle` with a colour change"), which is the open item (O3b) of the
  main report and not something this file can settle, and the round bound is stated for the
  regime in which no rule carries a colour change (the remark after Theorem 2).
* **The two `F` rows of the table of Lemma 5.5** (the rigid marches): the referee checked
  them independently and found them correct, i.e. the successor of the state is the same
  state translated by one node and the same three table entries apply.

  > (Correction 12, referee report of 21 October 2026: nothing to correct — the two `F`
  > rows are genuine rigid marches; the referee re-verified them, and the report's
  > Section 10 already flagged this kind of step as the risky one.)
* **Statement S:** **still not proved.** This file removes one of the five open items of
  the main report (O1) and leaves the other four untouched.
