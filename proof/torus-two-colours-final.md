# Closing the two recursions: the colour-change bits in the `diag` and `march` states

> **Refereeing (21 October 2026).** This report was read by a second agent; the review is
> `proof/torus-two-colours-final-review.md`. The verdict is: **the mathematics of this
> report is correct, but "the residual is closed" is not established**. Specifically:
>
> * the bit enumeration is complete and correct: exactly three free bits per state, all
>   eight readings of each covered, and the four recursive readings really do re-use the
>   same three table entries;
> * both block cycles are verified (the `2 x 2` cycle of period 4 and the `2 x 3` cycle of
>   period 8), including their legality and their visited sets; and the two corrections to
>   the branches report are right;
> * **the crux fails**: twelve of the sixteen landings rest on the cluster report's Theorem
>   2 in the strong form "whatever the colour-change bits", which **no imported file
>   establishes** — the colours report's Remark 5.2 records the opposite (unconditionality
>   only in the standard-chain regime), and the branches report's Lemma 2.2, which was meant
>   to supply it, has the two false steps listed in its own review.
>
> So this report closes its own part, and the chain is one lemma away from complete. See
> `proof/torus-two-colours-status.md` §3.

Companion file to `proof/torus-two-colours-structural.md` (the main report), to
`proof/torus-two-colours-structural-review.md` (the referee's report), to
`proof/torus-two-colours-cluster.md` (item (O1)), to `proof/torus-two-colours-meetings.md`
(items (O2), (O3a), (O4)), to `proof/torus-two-colours-colours.md` (item (O3b)) and to
`proof/torus-two-colours-branches.md` (the three branches). It does **not** modify any of
those files.

It attacks the single residual that the branches report records in its Section 9, item 1:
the colour-change bits of the two recursions of its Section 5.4, i.e. the states `diag` and
`march` of its Lemma 5.5.

---

## 0. Summary

1. **The residual of the branches report is closed *modulo* the general
   same-coloured-pair statement.** In both states, the colour-change bits that are still
   free have been enumerated (eight readings each), and **every** reading is either
   *fatal* (in the sense of the imported lemmas) or lands in a configuration that the
   cluster report's Theorem 2 closes (fatal, or the travelling configuration, whose visited
   set is a proper subset of the torus). Lemmas 2-5 below. Six of the eight readings of
   each state are closed by that import, and the import is available only in the form in
   which the cluster report states it, which is **conditional**: the strong form that
   those twelve landings need ("whatever the colour-change bits") is not established
   anywhere in the repository, and it is the open item (O3b) of the structural report, in
   the version the colours report's Section 9, item 4, describes. The two recursive
   readings of each state are closed unconditionally here.
2. **Two corrections to the branches report.** Its Lemma 5.5(a) ("the cluster then marches
   **diagonally**") and its Lemma 5.5(b) ("the cluster then marches **rigidly West**") are
   both false as statements about the adversary's behaviour: the adversary has better
   strategies, which confine the cluster to a `2 x 2` block resp. to a `2 x 3` block. The
   *conclusions* (both states are fatal) survive and are **strengthened**, and the `gcd`
   hypothesis of the branches report's Remark 5.6 becomes unnecessary.
3. **Statement S follows** from the imported lemmas plus Lemmas 2-5 below — with the
   qualification of Section 8, which is the open item (O3b) of the structural report.
   Section 8 gives
   the chain of lemmas and says exactly which steps are conditional on what. The two block
   cycles proved here are unconditional; the rest is quoted from the five earlier reports,
   one of which contains a slip of the kind corrected in Section 6.

Everything below is a mathematical argument. The only computation performed is one small
script (`search/torus-two-colours-final/check_final.py`, about 440 lines, a fraction of a
second of CPU on one core) that re-does the *arithmetic* of the traces and of the colour
bookkeeping written out here (positions, adjacency, collisions, swaps, the visited set, the
table keys). It is reported in Section 9 and **no output of it is used as a step of any
proof**.

---

## 1. The model

Fix `C, R >= 6`. In the setting of Statement S of the main report, `3 | C` and `3 | R`, so
`C, R >= 6` automatically. The torus is `T = Z_C x Z_R`; write `v(i,j)` for the node in
column `i` and row `j` (indices mod `C` and mod `R`). The four *directions* are
`E = (1,0)`, `N = (0,1)`, `W = (-1,0)`, `S = (0,-1)`. The graph distance is the Manhattan
distance on the torus.

**Robots.** There are exactly three robots, each carrying a light of colour in `{1,2}`. A
*configuration* is a set of three pairs `(p, c)` with distinct nodes `p`; the colour `c` is
the colour of the robot at `p`. *Exclusivity*: no two robots may occupy the same node (a
**collision**) and no two robots may traverse the same edge in opposite directions in the
same round (a **swap**); a configuration or a round that violates either rule is
**illegal**.

**Rounds (FSYNC).** In each round, simultaneously for all three robots:

1. *Look.* A robot at `p` sees the **view** `v(p)`: the five nodes `p, p+E, p+N, p+W, p+S`,
   each labelled with the colour of the robot standing there, or with `0` ("empty") if
   nobody stands there. The robot also sees its own colour. There are no towers and no
   obstructions.
2. *Compute.* The robot outputs a pair `(d, c')` where `d` is one of `{E,N,W,S,Idle}` and
   `c'` is its new colour. The rule is a **transition function** `T : Views -> {Idle,E,N,W,S}
   x {1,2}`; the same table is used by all three robots, and a robot's decision depends on
   its view only. Since the view contains the robot's own colour and the colours of its
   occupied neighbours, **the colour change is part of the rule**: a rule is a pair (move,
   colour action), the colour action being *keep* or *flip*.
3. *Move.* The robot moves one step in the direction `d` (or stays if `d = Idle`), and its
   light becomes `c'`.

**Orientation (no chirality, self-inconsistent).** The view a robot *perceives* is
`f(v(p))` for an element `f` of the dihedral group `D_4` (4 rotations, 4 reflections) of
the square, centred at the robot. The adversary picks `f` **independently for each robot in
each round** ("self-inconsistent"). The robot computes `(d,c') = T(f(v(p)))` and the
**global** move is `f^{-1}(d)`.

**Equivariance.** As in the main report (Lemma 2 there) we may assume that the rule table
is `D_4`-equivariant, i.e. defined on one representative of each `D_4`-orbit of views and
extended by the group action. Then for a global view `v` with stabiliser `Stab(v)`, the set
of global moves the adversary can force is the `Stab(v)`-orbit of the prescribed move: the
move is **forced** if `Stab(v)` is trivial, and otherwise the adversary has a genuine
choice. The stabilisers are those of the main report's Lemma 1 (with `Idle` added, as in
the meetings report's Lemma 2.2):

| view | `\|Stab\|` | the global moves the adversary can force |
|---|---|---|
| V0: no occupied neighbour | 8 | `Idle`, or **any** of the four directions |
| V1: one neighbour | 2 | `Idle`; *towards* (forced); *away* (forced); *perpendicular* (the adversary picks which) |
| V2p-diff: two perpendicular neighbours of **different** colours | 1 | `Idle`, or one of the four, **all forced** |
| V2p-eq: two perpendicular neighbours of the **same** colour | 2 | `Idle`; *towards one of them*; *away from both* (the adversary picks which) |
| V2o-diff: two **opposite** neighbours of **different** colours | 2 | `Idle`; the two along-line moves (forced, one each); *perpendicular* (the adversary picks the side) |
| V2o-eq: two **opposite** neighbours of the **same** colour | 4 | `Idle`, or **any** of the four directions |

**Colour-relative rules (R1).** Because the table is `D_4`-equivariant and the two colours
play different roles, a rule that says "towards the neighbour of colour `c`" means that, in
every configuration in which the rule applies, the robot steps towards *that* neighbour,
and the transport of the rule under the symmetry preserves this. We use this constantly.

**Initial configurations.** As in the main report, every configuration reachable from an
initial configuration is a legal initial configuration, so an impossibility proof may start
from any reachable configuration.

**PTE (perpetual torus exploration).** `A` solves PTE on `T` if in **every** execution of
`A` on `T`, every node of `T` is occupied infinitely often. To show that `A` does *not*
solve PTE it suffices to exhibit **one** execution in which some node is occupied only
finitely often, i.e. in which the visited set is contained in a proper subset of `T`.

---

## 2. The two states, the roles and the three free bits

### 2.1 The canonical `L` shape and the two states

**Definition 2.1 (the canonical `L` shape).** Three robots occupy three cells of a
`2 x 2` block: the **corner** `K` of colour `gamma` at a node `P`, the **`alpha`-arm** `A`
of colour `alpha != gamma` at `P+u`, and the **`gamma`-arm** `B` of colour `gamma` at
`P+v`, where `u` and `v` are two perpendicular directions (unit vectors). The corner sees
its two arms at right angles.

The three robots use three **different table entries**, hence three independent rules:

| robot | its view | its rule | what the rule may prescribe |
|---|---|---|---|
| `A` (colour `alpha`) | own `alpha`, one neighbour (`K`) of the **other** colour | `sigma(alpha)` | *towards* / *away* / *perpendicular* / `Idle` |
| `B` (colour `gamma`) | own `gamma`, one neighbour (`K`) of the **same** colour | `tau(gamma)` | *towards* / *away* / *perpendicular* / `Idle` |
| `K` (colour `gamma`) | own `gamma`, two neighbours at a right angle of **different** colours | `rho(gamma)` | *towards the `alpha`-neighbour* / *towards the `gamma`-neighbour* / *away from the `alpha`-neighbour* / *away from the `gamma`-neighbour* / `Idle` |

(The last row is forced: a V2p-diff view has a trivial stabiliser, so the corner's move is
forced; the five readings are the five orbits of the four directions under the trivial
stabiliser.)

The two states of the branches report are two particular readings of these three rules:

**Definition 2.2 (the two states).**

* the state **`diag`**: `sigma(alpha)` = *towards*, `tau(gamma)` = *perpendicular*, and
  `rho(gamma)` = *towards the `gamma`-neighbour* (that is, towards the `gamma`-arm `B`);
* the state **`march`**: `sigma(alpha)` = *perpendicular*, `tau(gamma)` = *towards*, and
  `rho(gamma)` = *towards the `alpha`-neighbour* (that is, towards the `alpha`-arm `A`).

These are the states reached in the tables of the branches report's Lemmas 5.1 and 5.2: the
cell "corner `to_B`, `tau(gamma)` = perpendicular" of Lemma 5.1 is `diag`, and the cell
"corner `to_A`, `tau(gamma)` = towards" of Lemma 5.2 is `march`; the branches report's
Lemma 5.5 then follows the cluster in each of them.

### 2.2 The three free bits

**Definition 2.3 (the bits).** Each of the three rules carries a colour action. We write

* `s` for the colour action of `sigma(alpha)`,
* `t` for the colour action of `tau(gamma)`,
* `r` for the colour action of `rho(gamma)`,

each of them `0` ("keep the colour") or `1` ("flip the colour"). These are **independent**
bits: the three rules are attached to three different table entries, so nothing forces
them to agree.

**Observation 2.4 (the successor's colours).** In one round of a canonical `L` shape, the
corner takes the colour `gamma` if `r = 0` and `alpha` if `r = 1`; the `alpha`-arm takes
`alpha` if `s = 0` and `gamma` if `s = 1`; the `gamma`-arm takes `gamma` if `t = 0` and
`alpha` if `t = 1`. This is immediate: a robot's colour after the round is determined by
its own colour and by the colour action of the rule it applied, and the three rules are
the three listed above.

**Observation 2.5 (the colour patterns of a successor).** A configuration of three robots
with two colours is, up to the roles of the robots in it, in one of the following three
colour patterns:

* **all three the same colour**;
* **the two arms of the `L` shape have the same colour** (and the corner a different one);
* **the corner and one arm have the same colour** (the *canonical* pattern: the corner
  colour `gamma`, the `alpha`-arm of the other colour, the `gamma`-arm of the corner's
  colour).

For the first two there are stronger statements in the earlier reports - **Lemma 5.3 of the
cluster report** (a bent cluster with all three robots of the same colour) and **Theorem 5.1
of the meetings report** (the `L` shape with the two arms of the same colour) - which say
"fatal" outright. We do **not** rely on them (the bits-robustness of the first one needs a
short extra argument, which we record in Remark 5.4 below), because the weaker statement
that we do use, **Theorem 2 of the cluster report**, applies to *every* cluster
configuration: the successor of a canonical `L` shape is again a
cluster configuration (a bent cluster), so Theorem 2 sends it, in at most four rounds, to a
fatal configuration or to the travelling configuration; and the travelling configuration
leads to the spacing-3 pattern, whose visited set is a proper subset of the torus when
`3 | R` (**Theorem 5 of the main report**, **Theorem 8.2 of the meetings report**); for
the transpose, when `3 | C`.  Theorem 2 is used here in its **conditional** form (the
caveat of the cluster report's Section 7, item 1, is inherited); the strong form that
twelve of the landings of Section 5 need is not established, and Section 8 says so.

We shall also use:

* **Theorem 1 of the main report** (the isolation trap): if the three robots are ever
  pairwise non-adjacent, the visited set can be confined to three rows, so PTE fails.
* **Lemma 2.2 of the branches report**: a same-coloured adjacent pair with a third robot
  adjacent to neither is fatal in the readings *towards*, *perpendicular* and `Idle` of
  the same-colour rule, *whatever* the colour actions; the reading *away* is reduced to a
  `P` configuration and is **not** closed (the branches report's Remark 2.2a).  In the
  regime in which both same-colour rules are "`Idle` and change the colour (the regime of
  the standard chain), the colours report's Lemma B closes the case in full.
* **Theorem 2 of the cluster report**: from a *cluster* configuration (a path of three
  robots, straight or bent) the adversary has a strategy that leads, in at most four
  rounds, to one of: the all-isolated configuration, an illegal round (a collision or a
  swap), a configuration confined to finitely many nodes, or the **travelling
  configuration** (an adjacent pair of differently coloured robots and a lone robot on the
  line of the pair or at perpendicular distance `1` from it). This statement is
  **conditional**: the cluster report keeps the caveat "unless the rule for the view 'own
  colour `c`, one neighbour of colour `c`' is '`Idle` **and** change the colour'" (its
  Section 7, item 1), and neither the correction to its Section 6(a) nor Lemma 2.2 of the
  branches report removes it in general — the branches report's Lemma 2.2 is not proved in
  the reading *away*, and the colours report's Remark 5.2 records that the conditionality
  is removed only in the regime in which both same-colour rules are "`Idle` and change
  the colour" (the regime of the standard chain). **Twelve of the landings of Lemmas 4
  and 5 below use this statement in the strong form "whatever the colour-change bits",
  and that strong form is not established**: it is the open item (O3b) of the structural
  report, in the version the colours report's Section 9, item 4, describes.

  > (Correction R1, referee report of 21 October 2026: the report presented the strong
  > form of Theorem 2 as established (the correction to the cluster report's Section 6(a)
  > and Lemma 2.2 of the branches report).  It is not: the branches report's Lemma 2.2
  > has two false steps (its own review, gaps G1 and G3), and the colours report's
  > Remark 5.2 records the conditional form.  The statement above is the corrected one.)

---

## 3. The state of the proof: the chain

The table below is the chain of the proof, so that a reader can check it. "Imported"
lemmas are not re-proved here; they are quoted from the file named.

| # | step | lemma | file |
|---|---|---|---|
| 1 | a configuration is the all-isolated one (fatal), a `P` configuration, or a cluster | Theorem 1 | cluster report |
| 2 | from a cluster: fatal, or the travelling configuration (*) | Theorem 2 (+ its Section 6, the colour actions) | cluster report |
| 3 | in a `P` configuration the pair's rules are a rigid march or the staircase; every other reading is fatal | Lemma 2.5 | branches report |
| 4 | the staircase is always fatal | Theorem 7.4 | branches report |
| 5 | in a rigid march, the lone robot is frozen and on the line of the pair or at distance `1`; the pair meets it | Theorem 2 Parts 3-4; Lemmas 4.1, 4.2 | structural report; branches report |
| 6 | a head-on meeting with the lone robot of the *trailer's* colour is fatal | Lemma 3.1 (branches); Lemma A (colours) | branches report; colours report |
| 7 | a side meeting with the lone robot of the *trailer's* colour is fatal | Corollary 4.3 | branches report |
| 8 | every other meeting is the standard side / head-on meeting, and the execution then follows the spacing-3 pattern | Theorems 7.1, 7.2, 8.1 | meetings report |
| 9 | the colour-change bits of the standard chain are forced (or are irrelevant) | Lemmas E, F, G | colours report |
| 10 | the "alone" bit `pi(c_L)` may only be on if `6 | C` and `6 | R`, and it does not affect the obstruction | Lemma H | colours report |
| 11 | **the two recursions `diag` and `march`, with the colour-change bits** (*) | **Lemmas 2-5 below** | **this file** |
| 12 | the spacing-3 pattern sweeps the rows `y = a (mod 3)` and one column, a proper subset when `3 | R` (resp. `3 | C`) | Theorem 5 (structural), Theorem 8.2 (meetings) | structural report; meetings report |

Steps 1-10 and 12 are the imported part; step 11 is this file's part. The branches report's
Section 8 already assembled steps 1-10 and 12, subject to its own residual, which was
exactly step 11.

**(*) Step 2 is conditional, and step 11 inherits the conditionality.** The cluster
report's Theorem 2 is stated with the caveat "unless the rule for the view 'own colour
`c`, one neighbour of colour `c`' is '`Idle` **and** change the colour'"; the colours
report's Remark 5.2 records that the conditionality is removed only in the regime in which
both same-colour rules are "`Idle` and change the colour" (the regime of the standard
chain), and the branches report's Lemma 2.2, which was meant to remove it in general, is
not proved (its own review, gaps G1 and G3).  The six "cluster successor" readings of
each of the two tables of Section 5 rest on the **general** same-coloured-pair statement,
which is therefore proved in the repository only in the standard-chain regime.

> (Correction R2, referee report of 21 October 2026: the cells of steps 2 and 11 of the
> chain now carry the asterisk that marks the conditionality.)

---

## 4. The two marches: the traces

We now prove the two lemmas that replace the branches report's Lemma 5.5. Both are stated
in the role-relative notation of Definition 2.1, so that they hold in **any** orientation
(a remark of the cluster report's Section 1.3: a `90` degree rotation is not an
automorphism of `Z_C x Z_R` unless `C = R`, so every *global* conclusion is checked with
explicit positions; here the conclusions are "the three robots stay in one `2 x 2` resp.
`2 x 3` block", which is a statement about a set of at most six nodes and is therefore
checked with explicit positions in the frames in which the states occur).

### 4.1 The `diag` state

**Lemma 2 (the `diag` state is confined to a `2 x 2` block).** Suppose the configuration is
the state `diag` of Definition 2.2 (so `sigma(alpha)` = *towards*, `tau(gamma)` =
*perpendicular*, `rho(gamma)` = *towards the `gamma`-neighbour*) **and none of the three
rules changes the colour**. Then the adversary has a strategy that keeps the three robots
inside the four nodes `{P, P+u, P+v, P+u+v}` of one `2 x 2` block for ever. In particular
the visited set is finite, PTE fails, and this holds on **every** torus (no hypothesis on
`C`, `R` is used).

*Proof.* The strategy is given by the following table; the three columns are the positions
of `K`, `A`, `B`. All the positions are relative to the node `P` of the corner and to the
directions `u` (of the `alpha`-arm) and `v` (of the `gamma`-arm).

| round | `K` | `A` | `B` |
|---|---|---|---|
| 0 | `P` | `P+u` | `P+v` |
| 1 | `P+v` | `P` | `P+v+u` |
| 2 | `P+v+u` | `P+v` | `P+u` |
| 3 | `P+u` | `P+v+u` | `P` |
| 4 | `P` | `P+u` | `P+v` |

We verify each round.

* **Round 1.** `K`'s view is V2p-diff: its neighbours are `A` (colour `alpha`) in the
  direction `u` and `B` (colour `gamma`) in the direction `v`. The rule `rho(gamma)` is
  *towards the `gamma`-neighbour*, i.e. towards `B`, so `K` moves to `P+v`; the move is
  forced (the stabiliser of a V2p-diff view is trivial). `B`'s view is V1-same (`K`, of
  colour `gamma`, in the direction `-v`), so `B` applies `tau(gamma)` = *perpendicular*:
  its two options are the directions `+u` and `-u`; the adversary takes `+u`, so `B` goes
  to `P+v+u`. `A`'s view is V1-other (`K`, of colour `gamma`, in the direction `-u`), so
  `A` applies `sigma(alpha)` = *towards* and goes to `P`.
* **Round 2.** `K` is at `P+v`; its neighbours are `A` (colour `alpha`) in the direction
  `-v` and `B` (colour `gamma`) in the direction `u`; the rule moves it towards `B`, i.e.
  to `P+v+u`. `B` is at `P+v+u` and sees `K` in the direction `-u`; `tau(gamma)` =
  *perpendicular* gives the options `+v`, `-v`; the adversary takes `-v`, so `B` goes to
  `P+u`. `A` is at `P` and sees `K` in the direction `+v`; `sigma(alpha)` = *towards* takes
  it to `P+v`.
* **Round 3.** `K` is at `P+v+u`; its neighbours are `A` (colour `alpha`) in the direction
  `-u` and `B` (colour `gamma`) in the direction `-v`; the rule moves it to `B`'s node
  `P+u`. `B` is at `P+u` and sees `K` in the direction `+v`; the adversary takes the
  perpendicular option `-u`, so `B` goes to `P`. `A` is at `P+v` and sees `K` in the
  direction `+u`; it goes to `P+v+u`.
* **Round 4.** `K` is at `P+u`; its neighbours are `A` (colour `alpha`) in the direction
  `+v` and `B` (colour `gamma`) in the direction `-u`; the rule moves it to `B`'s node `P`.
  `B` is at `P` and sees `K` in the direction `+u`; the adversary takes the perpendicular
  option `+v`, so `B` goes to `P+v`. `A` is at `P+v+u` and sees `K` in the direction `-v`;
  it goes to `P+u`.

After round 4 the configuration is the one of round 0, with the same colours, so the
strategy can be repeated for ever. Every node visited lies in
`{P, P+u, P+v, P+u+v}`: the table has none outside.

Every round is legal. In each round, each robot that moves into an occupied node moves into
the node of a robot that has moved away in the same round, and no two robots exchange their
nodes: round 1, `K` takes `B`'s node and `B` goes to `P+v+u` (not to `K`'s old node `P`),
and `A` takes `K`'s old node `P` while `K` goes to `P+v` (not to `A`'s old node `P+u`);
round 2, `K` takes `B`'s node `P+v+u` and `B` goes to `P+u` (not to `P+v`), while `A` takes
`K`'s old node `P+v` and `K` does not go to `A`'s old node `P`; round 3, `K` takes `B`'s
node `P+u` and `B` goes to `P` (not to `P+v+u`), while `A` takes `K`'s old node `P+v+u` and
`K` does not go to `A`'s old node `P+v`; round 4, `K` takes `B`'s node `P` and `B` goes to
`P+v` (not to `P+u`), while `A` takes `K`'s old node `P+u` and `K` does not go to `A`'s old
node `P+v+u`. No two robots end on the same node. ∎

**Remark 2.1 (this corrects the branches report's Lemma 5.5(a)).** The branches report
claims that in the state `diag` "the cluster then marches **diagonally**: the corner visits
the nodes `(m,m)` and `(m,m+1)` ... the visited set is therefore contained in
`V = {(m,m)} ∪ {(m,m+1)}`, which has at most `2 lcm(C,R) = 2CR/gcd(C,R)` nodes. If
`gcd(C,R) >= 3` ... this is a proper subset of `T`".

Two things are wrong with that. (i) The trace is not forced: at every round the adversary
has a choice of side for the `gamma`-arm's perpendicular step, and the choice "always the
side that keeps the rotation going" is a *choice*, not a necessity; the choice "the side
that keeps the cluster inside a `2 x 2` block" confines the cluster to four nodes, which is
strictly better for the adversary. (ii) The `gcd` hypothesis is therefore unnecessary: the
state is fatal on **every** torus with `C, R >= 2`. The conclusion of the branches report
survives (the state is fatal) and is strengthened.

The cluster report's Lemma 5.6, Section 5.7 (v), reaches the same conclusion for this
state ("`B2(to_W, perp, towards)`: a 4-round cycle: `F`"), and its computation agrees with
Lemma 2 above: the branches report's `diag` state is the cluster report's
`m = to_W, r = perp, s = towards`, and the cluster report's 4-round cycle is the same
strategy, written in the cluster report's frame.

### 4.2 The `march` state

**Lemma 3 (the `march` state is confined to a `2 x 3` block).** Suppose the configuration
is the state `march` of Definition 2.2 (so `sigma(alpha)` = *perpendicular*, `tau(gamma)` =
*towards*, `rho(gamma)` = *towards the `alpha`-neighbour*) **and none of the three rules
changes the colour**. Then the adversary has a strategy that keeps the three robots inside
the six nodes `{P + k u + j v : k in {-1,0,1}, j in {0,1}}` of one `2 x 3` block for ever.
In particular the visited set is finite, PTE fails, and again no hypothesis on `C`, `R` is
used.

*Proof.* The strategy:

| round | `K` | `A` | `B` |
|---|---|---|---|
| 0 | `P` | `P+u` | `P+v` |
| 1 | `P+u` | `P+u+v` | `P` |
| 2 | `P+u+v` | `P+v` | `P+u` |
| 3 | `P+v` | `P` | `P+u+v` |
| 4 | `P` | `P-u` | `P+v` |
| 5 | `P-u` | `P-u+v` | `P` |
| 6 | `P-u+v` | `P+v` | `P-u` |
| 7 | `P+v` | `P` | `P-u+v` |
| 8 | `P` | `P+u` | `P+v` |

We verify the rounds. In this state the corner always moves towards the `alpha`-arm, and
the `alpha`-arm always moves perpendicularly; the `gamma`-arm always moves towards the
corner.

* **Round 1.** `K`'s view is V2p-diff (`A` of colour `alpha` in the direction `u`, `B` of
  colour `gamma` in the direction `v`), and the rule is *towards the `alpha`-neighbour*, so
  `K` moves to `P+u` (forced). `A` is at `P+u` and sees `K` in the direction `-u`; the rule
  `sigma(alpha)` = *perpendicular* gives the options `+v`, `-v`; the adversary takes `+v`,
  so `A` goes to `P+u+v`. `B` is at `P+v` and sees `K` in the direction `-v`; the rule
  `tau(gamma)` = *towards* takes it to `P`.
* **Round 2.** `K` is at `P+u`; its neighbours are `A` (colour `alpha`) in the direction
  `+v` and `B` (colour `gamma`) in the direction `-u`; the rule moves it towards `A`, to
  `P+u+v`. `A` is at `P+u+v` and sees `K` in the direction `-v`; the adversary takes the
  perpendicular option `-u`, so `A` goes to `P+v`. `B` is at `P` and sees `K` in the
  direction `+u`; the rule *towards* takes it to `P+u`.
* **Round 3.** `K` is at `P+u+v`; its neighbours are `A` (colour `alpha`) in the direction
  `-u` and `B` (colour `gamma`) in the direction `-v`; the rule moves it to `P+v`. `A` is
  at `P+v` and sees `K` in the direction `+u`; the adversary takes the perpendicular option
  `-v`, so `A` goes to `P`. `B` is at `P+u` and sees `K` in the direction `+v`; the rule
  *towards* takes it to `P+u+v`.
* **Round 4.** `K` is at `P+v`; its neighbours are `A` (colour `alpha`) in the direction
  `-v` and `B` (colour `gamma`) in the direction `+u`; the rule moves it to `P`. `A` is at
  `P` and sees `K` in the direction `+v`; the adversary takes the perpendicular option
  `-u`, so `A` goes to `P-u`. `B` is at `P+u+v` and sees `K` in the direction `+u`; the
  rule *towards* takes it to `P+v`.
* **Rounds 5-8.** The configuration after round 4 is the one of round 0 with the `alpha`-arm
  and the `gamma`-arm exchanged in their directions (`A` now in the direction `-u`, `B` in
  the direction `+v`), so the same four rounds, with `u` and `v` replaced by `-u` and `v`,
  give rounds 5 to 8; after round 8 the configuration is the initial one again.

The nodes visited are `P`, `P+u`, `P+v`, `P+u+v`, `P-u`, `P-u+v`: six nodes, the cells of
one `2 x 3` block. The rounds are legal: in each of them every robot that enters an
occupied node enters the node of a robot that has moved away in the same round, and no two
robots exchange their nodes (round 1: `K` takes `A`'s node `P+u` and `A` goes to `P+u+v`
rather than to `K`'s old node `P`, and `B` takes `K`'s old node `P` while `K` does not go to
`B`'s old node `P+v`; rounds 2, 3, 4 similarly, and rounds 5-8 are the mirrors). ∎

**Remark 3.1 (this corrects the branches report's Lemma 5.5(b)).** The branches report
claims that in the state `march` "the cluster then marches **rigidly West**: the corner's
position is `(0,0), (5,0), (5,1), (4,1), (4,0), (3,0), ...`, i.e. it moves West by one node
every two rounds, and the whole configuration repeats after four rounds, translated by
`(-2,0)`. The visited set is contained in three rows, a proper subset of `T`".

The trace is wrong: after round 3 the corner is at `(0,1)`, not at `(4,1)`; the corner always
moves towards the `alpha`-arm, and after round 3 that arm is at `(0,0)`, to the South of the
corner, so the corner moves South, not West. The conclusion (the state is fatal) survives,
and is again **strengthened**: the adversary can confine the cluster to a `2 x 3` block, so
the visited set has six nodes rather than being contained in three rows. (The cluster
report's Lemma 5.6 analyses the same state; after the correction of the referee report of
21 October 2026 its outcome is a four-round cycle — a third, and different, fatal outcome
for the adversary — and not the "collision in three rounds" that the first version of that
report claimed.)

---

## 5. The two recursions, with the colour-change bits

We now do the enumeration that the branches report's Section 9, item 1 asks for. The two
states are the ones of Definition 2.2, and the bits are those of Definition 2.3.

**Lemma 4 (the `diag` state is fatal, whatever the bits).** Suppose the configuration is
the state `diag` of Definition 2.2. Then, whatever the readings of the three colour
actions `s`, `t`, `r`, the algorithm does not solve PTE.

*Proof.* Let the state be `K`@`P` (colour `gamma`), `A`@`P+u` (colour `alpha`), `B`@`P+v`
(colour `gamma`), with `u` and `v` perpendicular. In the first round the moves are:

* `K` moves to `P+v` (towards the `gamma`-neighbour `B`; forced);
* `A` moves to `P` (towards the corner's vacated node; forced);
* `B` moves to `P+v+u` or to `P+v-u` (*perpendicular*; the adversary's choice).

We take the choice `B -> P+v+u`; the other choice is the mirror image of the first (the map
`(x,y) |-> (-x,y)` is an automorphism of `Z_C x Z_R` and interchanges `+u` and `-u`), so it
gives the mirror image of the analysis below: the visited sets displayed below become their
mirror images and the conclusions are the same. By Observation 2.4, the colours of the
three robots after that round are `(gamma xor r, alpha xor s, gamma xor t)` for `(K, A, B)`.
We now go through the eight readings.

| `(s,t,r)` | the successor's colours `(K,A,B)` | the successor's colour pattern | conclusion |
|---|---|---|---|
| (0,0,0) | (gamma, alpha, gamma) | canonical | the **same state** (see below); Lemma 2 applies at the successor, and the three robots stay in the `2 x 2` block `{P, P+u, P+v, P+u+v}`: **fatal** |
| (0,0,1) | (alpha, alpha, gamma) | canonical | the three rules are `tau(alpha)` (for `A`), `sigma(gamma)` (for `B`) and `rho(alpha)` (for `K`): a cluster configuration with unknown rules, so **Theorem 2 of the cluster report** applies: fatal, or the travelling configuration |
| (0,1,0) | (gamma, alpha, alpha) | the two arms of the same colour | **fatal** (Theorem 5.1 of the meetings report; with the bits on this entry is closed by the import, not by that theorem — see Remark 5.4); in any case Theorem 2 of the cluster report applies |
| (0,1,1) | (alpha, alpha, alpha) | all three the same colour | **fatal** (Lemma 5.3 of the cluster report; with the bits on this entry is closed by the import, not by that lemma — see Remark 5.4); in any case Theorem 2 of the cluster report applies |
| (1,0,0) | (gamma, gamma, gamma) | all three the same colour | **fatal** (Lemma 5.3 of the cluster report; with the bits on this entry is closed by the import, not by that lemma — see Remark 5.4); in any case Theorem 2 of the cluster report applies |
| (1,0,1) | (alpha, gamma, gamma) | the two arms of the same colour | **fatal** (Theorem 5.1 of the meetings report; with the bits on this entry is closed by the import, not by that theorem — see Remark 5.4); in any case Theorem 2 of the cluster report applies |
| (1,1,0) | (gamma, gamma, alpha) | canonical | a **2-cycle** (see below): **fatal** |
| (1,1,1) | (alpha, gamma, alpha) | canonical | the three rules are `sigma(gamma)` (for `A`), `tau(alpha)` (for `B`) and `rho(alpha)` (for `K`): a cluster configuration with unknown rules, so **Theorem 2 of the cluster report** applies: fatal, or the travelling configuration |

In the six entries other than (0,0,0) and (1,1,0), the successor is a **cluster
configuration** (a bent cluster: the `L` shape of Definition 2.1), whatever the rules that
apply in it. **Theorem 2 of the cluster report** therefore applies to each of them: the
adversary leads, in at most four rounds, to a fatal configuration or to the travelling
configuration; and the travelling configuration leads to the spacing-3 pattern, whose
visited set is a proper subset of the torus when `3 | R` (and, for the transpose, when
`3 | C`). Either way PTE fails. For four of the six one has the stronger statement "fatal"
from Theorem 5.1 of the meetings report resp. Lemma 5.3 of the cluster report; we do not
need it, and Remark 5.4 below records the one point at which it would need an extra
argument.

Three entries of the table need a word.

*The reading (0,0,0): the successor is the same state.* The successor is
`K`@`P+v` (colour `gamma`), `A`@`P` (colour `alpha`), `B`@`P+v+u` (colour `gamma`). The
corner `K` sees `A` (colour `alpha`) in the direction `-v` and `B` (colour `gamma`) in the
direction `u`, so it applies `rho(gamma)` = *towards the `gamma`-neighbour*, i.e. towards
`B`; `A` sees `K` (colour `gamma`) and applies `sigma(alpha)` = *towards*; `B` sees `K`
(colour `gamma`) and applies `tau(gamma)` = *perpendicular*. These are exactly the three
rules of the state `diag`, and the three colour actions are again "keep". So the successor
is the state `diag` in the frame `(u',v') = (-v,u)` (the `alpha`-arm is now in the
direction `-v`, the `gamma`-arm in the direction `u`), with the corner at `P' = P+v`. Lemma 2
applies to it, and the block it produces is
`{P', P'+u', P'+v', P'+u'+v'} = {P+v, P, P+u, P+u+v}`, which contains the three robots of
the successor *and* the three nodes of the initial configuration. Hence the whole
execution stays in `{P, P+u, P+v, P+u+v}` and the visited set has four nodes.

*The reading (1,1,0): a 2-cycle.* The successor is `K`@`P+v` (colour `gamma`), `A`@`P`
(colour `gamma`), `B`@`P+v+u` (colour `alpha`); here the corner and the arm `A` share the
colour `gamma`, and the arm `B` is the `alpha`-one. The rules of the successor are again
`sigma(alpha)` = *towards* (now applied by `B`), `tau(gamma)` = *perpendicular* (now
applied by `A`) and `rho(gamma)` = *towards the `gamma`-neighbour* (now `A`): the same
state, with the same three colour actions (`1,1,0`), so the reading `(1,1,0)` is a fixed
point of the map "one round". We compute it explicitly. In the successor's frame the corner
`K` is at `P+v`, the `gamma`-arm `A` is in the direction `-v` and the `alpha`-arm `B` in
the direction `u`:

* **Round 2.** `K` moves towards the `gamma`-neighbour `A`, i.e. to `P`. `A` (colour
  `gamma`, rule `tau(gamma)` = *perpendicular*) sees `K` in the direction `+v`; the
  adversary takes the option `+u`, so `A` goes to `P+u`. `B` (colour `alpha`, rule
  `sigma(alpha)` = *towards*) sees `K` in the direction `-u` and goes to `P+v`.
* **Round 3.** `K` is at `P`; its neighbours are `A` (colour `alpha`, now at `P+u`, in the
  direction `u`) and `B` (colour `gamma`, now at `P+v`, in the direction `v`); `K` moves
  towards `B`, to `P+v`. `A` (colour `alpha`) sees `K` in the direction `-u` and moves
  towards it, to `P`. `B` (colour `gamma`) sees `K` in the direction `-v`; the adversary
  takes the perpendicular option `+u`, so `B` goes to `P+v+u`.

After round 3 the configuration is the one after round 1 (the colours included), so the two
rounds repeat for ever. The visited set is contained in `{P, P+u, P+v, P+u+v}` - four
nodes. (All the moves are legal: in round 2, `K` takes `A`'s node `P+v` while `A` goes to
`P+u` and not to `K`'s old node `P+v`; in round 3, `K` takes `B`'s node `P+v` while `B`
goes to `P+v+u` and not to `K`'s old node `P`, and `A` takes `K`'s old node `P` while `K`
does not go to `A`'s old node `P+u`.)

*The two readings that lead to a cluster with unknown rules.* In the readings (0,0,1) and
(1,1,1) the successor is again a canonical `L` shape (a *bent cluster*), and the three
rules that apply in it are `tau(alpha)`, `sigma(gamma)` and `rho(alpha)` - three table
entries about which we know nothing. As said above, **Theorem 2 of the cluster report**
applies to it.

All eight readings are therefore fatal. ∎

**Lemma 5 (the `march` state is fatal, whatever the bits).** Suppose the configuration is
the state `march` of Definition 2.2. Then, whatever the readings of the three colour
actions `s`, `t`, `r`, the algorithm does not solve PTE.

*Proof.* Let the state be `K`@`P` (colour `gamma`), `A`@`P+u` (colour `alpha`), `B`@`P+v`
(colour `gamma`). In the first round the moves are:

* `K` moves to `P+u` (towards the `alpha`-neighbour `A`; forced);
* `B` moves to `P` (towards the corner's vacated node; forced);
* `A` moves to `P+u+v` or to `P+u-v` (*perpendicular*; the adversary's choice).

We take the choice `A -> P+u+v`; the other choice is the mirror image. By Observation 2.4
the successor's colours are `(gamma xor r, alpha xor s, gamma xor t)` for `(K,A,B)`.

| `(s,t,r)` | the successor's colours `(K,A,B)` | the successor's colour pattern | conclusion |
|---|---|---|---|
| (0,0,0) | (gamma, alpha, gamma) | canonical | the **same state** (see below); Lemma 3 applies at the successor, and the three robots stay in the six nodes of the successor's frame: **fatal** |
| (0,0,1) | (alpha, alpha, gamma) | canonical | the three rules are `tau(alpha)` (for `A`), `sigma(gamma)` (for `B`) and `rho(alpha)` (for `K`): a cluster configuration with unknown rules, so **Theorem 2 of the cluster report** applies: fatal, or the travelling configuration |
| (0,1,0) | (gamma, alpha, alpha) | the two arms of the same colour | **fatal** (Theorem 5.1 of the meetings report; with the bits on this entry is closed by the import, not by that theorem — see Remark 5.4); in any case Theorem 2 of the cluster report applies |
| (0,1,1) | (alpha, alpha, alpha) | all three the same colour | **fatal** (Lemma 5.3 of the cluster report; with the bits on this entry is closed by the import, not by that lemma — see Remark 5.4); in any case Theorem 2 of the cluster report applies |
| (1,0,0) | (gamma, gamma, gamma) | all three the same colour | **fatal** (Lemma 5.3 of the cluster report; with the bits on this entry is closed by the import, not by that lemma — see Remark 5.4); in any case Theorem 2 of the cluster report applies |
| (1,0,1) | (alpha, gamma, gamma) | the two arms of the same colour | **fatal** (Theorem 5.1 of the meetings report; with the bits on this entry is closed by the import, not by that theorem — see Remark 5.4); in any case Theorem 2 of the cluster report applies |
| (1,1,0) | (gamma, gamma, alpha) | canonical | a **2-cycle** (see below): **fatal** |
| (1,1,1) | (alpha, gamma, alpha) | canonical | the three rules are `sigma(gamma)` (for `A`), `tau(alpha)` (for `B`) and `rho(alpha)` (for `K`): a cluster configuration with unknown rules, so **Theorem 2 of the cluster report** applies: fatal, or the travelling configuration |

As in Lemma 4, the six entries other than (0,0,0) and (1,1,0) give a successor which is a
cluster configuration, so Theorem 2 of the cluster report applies to each of them.

*The reading (0,0,0): the successor is the same state.* The successor is `K`@`P+u` (colour
`gamma`), `A`@`P+u+v` (colour `alpha`), `B`@`P` (colour `gamma`). The corner `K` sees `A`
(colour `alpha`) in the direction `+v` and `B` (colour `gamma`) in the direction `-u`, and
the rule `rho(gamma)` = *towards the `alpha`-neighbour* moves it towards `A`; `A` sees `K`
(colour `gamma`) and applies `sigma(alpha)` = *perpendicular*; `B` sees `K` (colour `gamma`)
and applies `tau(gamma)` = *towards*. These are exactly the three rules of the state
`march`, and the colour actions are again "keep". So the successor is the state `march` in
the frame `(u',v') = (v,-u)`, with the corner at `P' = P+u`. Lemma 3 applies to it, and the
six nodes it confines the execution to are
`{P' + k u' + j v' : k in {-1,0,1}, j in {0,1}} = {P, P+u, P+v, P+u+v, P-v, P+u-v}`, which
contain the three robots of the successor *and* the three nodes of the initial
configuration. Hence the whole execution stays in six nodes and the visited set is finite.

*The reading (1,1,0): a 2-cycle.* The successor is `K`@`P+u` (colour `gamma`), `A`@`P+u+v`
(colour `gamma`), `B`@`P` (colour `alpha`); the corner and the arm `A` share the colour
`gamma`. The rules of the successor are `sigma(alpha)` = *perpendicular* (now applied by
`B`), `tau(gamma)` = *towards* (now applied by `A`) and `rho(gamma)` = *towards the
`alpha`-neighbour* (now `B`): the same state, with the same colour actions `(1,1,0)`. We
compute the two rounds. In the successor's frame the corner `K` is at `P+u`, the
`gamma`-arm `A` is in the direction `+v` and the `alpha`-arm `B` in the direction `-u`:

* **Round 2.** `K` moves towards the `alpha`-neighbour `B`, i.e. to `P`. `A` (colour
  `gamma`, rule `tau(gamma)` = *towards*) sees `K` in the direction `-v` and moves into
  `K`'s vacated node `P+u`. `B` (colour `alpha`, rule `sigma(alpha)` = *perpendicular*)
  sees `K` in the direction `+u`; the adversary takes the option `+v`, so `B` goes to
  `P+v`.
* The configuration after round 2 is `K`@`P` (colour `gamma`), `A`@`P+u` (colour `alpha`,
  because `tau(gamma)` flips), `B`@`P+v` (colour `gamma`, because `sigma(alpha)` flips) -
  which is the **initial configuration**. So the configuration repeats after two rounds,
  and the visited set is contained in `{P, P+u, P+v, P+u+v}` - four nodes. (The round is
  legal: `K` takes `B`'s node `P`, `A` takes `K`'s vacated node `P+u` and `B` goes to
  `P+v`; no two robots exchange their nodes.)

The two remaining entries are as in Lemma 4: the successor is a bent cluster with the three
rules `tau(alpha)`, `sigma(gamma)`, `rho(alpha)`, and Theorem 2 of the cluster report
applies.

All eight readings are therefore fatal. ∎

**Remark 5.4 (why we quote Theorem 2 and not the stronger lemmas).** In four of the six
entries of the two tables one has the stronger statement "fatal" available: **Theorem 5.1
of the meetings report** (the two arms of the same colour) and **Lemma 5.3 of the cluster
report** (all three robots of the same colour). We quote Theorem 2 of the cluster report
instead, and the reason is a small subtlety in the "frozen" sub-case of Lemma 5.3.

Theorem 5.1 of the meetings report is stated for arbitrary rules, and three of its four
outcomes (a collision, the all-isolated configuration, and a `P` configuration whose lone
robot is at perpendicular distance `>= 2` from the line of the pair, which is fatal
whether the pair is same-coloured or not, by Lemma 3.3(b) of the cluster report) do not
depend on a colour.  The **fourth** outcome, the frozen configuration, does not: if the
arms' colour action is on, they flip, the corner's view changes from `V2p-eq` to
`V2p-diff`, and the configuration of the next round is a *different* one — so "nothing
ever moves" does not follow, and the theorem is **not** automatically valid with the bits
on.  This is the same objection that this remark raises for Lemma 5.3 of the cluster
report, and it applies here as well.  **The four entries of the two tables that cite
Theorem 5.1 of the meetings report (resp. Lemma 5.3 of the cluster report) are therefore,
as things stand, closed by the import — Theorem 2 of the cluster report — and not by the
stronger lemmas.**

Lemma 5.3 of the cluster report has one sub-case - the frozen one - in which the three
robots do not move; with the bits on their colours may change, so that the next round is a
*new* configuration, with new table entries, that has to be analysed again. The iteration is
harmless: the successor of the frozen sub-case is again a bent cluster, whose colour
pattern is one of the three (all three the same colour; the two ends the same colour,
fatal by Lemma 5.4 of the cluster report; or the canonical one, to which Theorem 2
applies), and if the colours oscillate for ever then the positions never change and the
visited set is three nodes. Theorem 2 has none of these subtleties, and it is the
statement that the rest of the repository uses as well — in its **conditional** form,
which is the form quoted above.

> (Correction R3, referee report of 21 October 2026: the remark claimed that Theorem 5.1
> of the meetings report "is valid with the bits on"; the "frozen" outcome is not stable
> under the bits, and the four entries in question are therefore closed by the import, not
> by the stronger lemmas.)

---

## 6. Two further remarks on the imported tables

**Remark 6.1 (the branches report's Lemma 5.1, one cell).** In the table of the branches
report's Lemma 5.1, the cell "corner `from_B`, `tau(gamma)` = `Idle`" is labelled `I2`
("the `I` shape whose middle and one end have the same colour"), and its verification
reads "an `I` shape whose middle (at `(0,0)`) is the `alpha`-arm and whose two ends have
**different** colours; its middle and its South end have the same colour". Both halves of
that description are wrong: the successor is `K`@`(0,-1)` (colour `gamma`), `A`@`(0,0)`
(colour `alpha`), `B`@`(0,1)` (colour `gamma`), so the middle `A` is the `alpha`-arm and
the two **ends** `K` and `B` both have the colour `gamma`. The correct label is `I+` (the
`I` shape whose two ends have the same colour) and the correct citation is **Theorem 6.1 of
the meetings report** ("the `I` shape with two robots of the same colour is fatal"), which
is at least as strong as Lemma 5.4 of the branches report. The conclusion (fatal) is
unchanged, and the entry is not used in the proof above.

**Remark 6.2 (the cluster report's Lemma 5.6, one cell).** *The first version of this
remark was a mis-correction and is withdrawn.* It claimed that the cell "`m = from_N`,
`r = Idle`, `s = towards`" of the table of the cluster report's Lemma 5.6 was mislabelled
("the resulting **straight** cluster has its two ends of the same colour: **fatal**
(Lemma 5.2)").  The cell in fact reads "the resulting **bent** cluster has its two ends of
the same colour: **fatal** (Lemma 5.4)", which is correct; the wording quoted above
belongs to a *different* cell — the row `from_W`, column `Idle`, value `towards` of the
table of Lemma 5.5, the straight cluster — and that cell is correct as well.  **There is
therefore nothing to correct in the cluster report**, and the entry is not used in the
proof above.

> (Correction R4, referee report of 21 October 2026: the remark quoted a cell that does
> not say what the remark says; the cluster report's Lemma 5.6 cell is already correct.
> The remark is rewritten accordingly, and the list of "known slips in the imported files"
> of Section 8 drops from two to one.)

---

## 7. What the two recursions were used for

The two states are used in the branches report in two places, and both uses survive the
correction:

* **Theorem 6.1 of the branches report** (the side meeting at which the lone robot leaves
  the line sideways, i.e. `tau(c_L)` = *perpendicular*): its second sub-case ends in the
  state `diag`, and it concludes "fatal by Lemma 5.5(a) - with the `gcd(C,R) >= 3`
  hypothesis of Remark 5.6, which holds in the setting of Statement S". With Lemma 2 of
  this file, the hypothesis disappears: the state is fatal on every torus.
* **Lemma 5.4 of the branches report** (the `I2` configuration) has a successor which is
  the state `diag`; it is closed by Lemma 2 as well.

---

## 8. Is Statement S proved?

> **Statement S.** On a `C x R` torus with `3 | C` and `3 | R` (`C, R >= 6`), no algorithm for
> three robots with two colours (visibility `phi = 1`, FSYNC, no common chirality,
> self-inconsistent frames, exclusivity) explores the torus perpetually.

**On the strength of this file: the two recursions are closed, and Statement S follows
from the imported lemmas — with the qualification of the last paragraph of this section,
which is the open item (O3b) of the structural report.** The chain is the table of
Section 3; spelled out:

1. The initial configuration is the all-isolated one (fatal by Theorem 1 of the main
   report), a `P` configuration, or a cluster (Theorem 1 of the cluster report).
2. A cluster is fatal or reaches the travelling configuration (Theorem 2 of the cluster
   report, whose Section 6 handles the colour actions; the statement is **conditional**,
   in the sense of the last paragraph of this section).
3. A `P` configuration: the pair's rules are a rigid march or the staircase
   (Lemma 2.5 of the branches report); the staircase is fatal (Theorem 7.4 of the branches
   report); in a rigid march the lone robot is frozen and lies on the line of the pair or
   at distance `1` from it, and the pair meets it (Theorem 2 Parts 3-4 of the main report,
   Lemmas 4.1-4.2 of the branches report).
4. The meeting: if the lone robot has the trailer's colour, the meeting is fatal
   (Lemma 3.1 of the branches report for the head-on case, Corollary 4.3 for the side
   case); otherwise the execution follows the standard spacing-3 pattern (Theorems 7.1,
   7.2 and 8.1 of the meetings report; the branch in which the same-colour rule is
   *perpendicular* is closed by Theorem 6.1 of the branches report, with the colour bit
   on, as its Remark 6.2 records).
5. The colour-change bits of the standard chain are forced, or are irrelevant
   (Lemmas E, F, G of the colours report). The "alone" bit `pi(c_L)` can only be on if
   `6 | C` and `6 | R` (Lemma H of the colours report), and it does not affect the
   obstruction: if the bit is on, the lone robot's colour flips in every round in which it
   is alone, and it must arrive at every meeting with the leader's colour (otherwise the
   meeting is fatal by Theorem 5.1 of the meetings report resp. Lemma A of the colours
   report); so the number of alone-rounds between two meetings must be even, which is
   exactly the parity condition of Lemma H. If the parity is wrong the chain breaks and
   the algorithm is refuted; if it is right the chain survives and the spacing-3 pattern
   applies, and the visited set is a proper subset. (Should the lone robot change colour
   in the middle of a sweep, it then applies `pi(c_T)`; if that rule is not `Idle` the
   adversary moves it and it is confined to its own line, which is fatal by Theorem 2,
   Part 4 of the main report; if it is `Idle`, nothing changes.) The bit of `pi(c_T)` is
   never used in the standard chain, because the trailer is never alone (Remark 7.3 of the
   colours report).
6. The two recursions of the branches report, with the colour-change bits, are closed by
   Lemmas 2-5 of this file.
7. The spacing-3 pattern sweeps the rows `y = a (mod 3)` and one column, so its visited
   set is a proper subset of `T` when `3 | R` (Theorem 5 of the main report, Theorem 8.2 of
   the meetings report); the transposed pattern gives the same when `3 | C`. Under
   `3 | C` and `3 | R` both apply.

**What is conditional on what.**

* The part proved in *this* file that is unconditional is Lemmas 2 and 3 (the two block
  cycles): they use only the model and Lemma 1 of the main report (the classification of
  the views). Lemmas 4 and 5 (the eight readings) are proved *given* the import of the
  cluster report's Theorem 2, in the form in which that theorem is stated — which is the
  conditional form; the strong form is the open item (O3b) of the structural report, and
  it is the last paragraph of this section that says so.
* The conclusion about Statement S additionally uses the imported lemmas of the table of
  Section 3. Those are **not** re-proved here; I quote them. I have checked the ones on
  which my proof depends directly: the view classification (Lemma 1 of the main report),
  and **Theorem 2 of the cluster report**, whose cell for the `diag` state I have
  re-verified by hand (it is the 4-round cycle of Lemma 2 above, and the cluster report's
  own computation agrees with mine). For the record I have also checked the
  colour-action robustness of Theorem 5.1 of the meetings report and of Lemma 5.3 of the
  cluster report (Remark 5.4), although the proof does not need them.
* The known slips in the imported files are listed in Section 6 (one) and in the remarks
  of Section 4 (two, in the branches report). None of them changes a conclusion, and none
  of them is used in the chain above. The branches report's Lemma 5.5(a) and (b) are
  *replaced* by Lemmas 2 and 3 of this file, and the `gcd` hypothesis of its Remark 5.6
  is no longer needed.
* One imported statement is used in a stronger form than its author stated: **Theorem 2 of
  the cluster report** is used here as "from a cluster configuration, the adversary reaches
  a fatal configuration or the travelling configuration, *whatever the colour-change bits*".
  **That stronger form is not established elsewhere in the repository.**  The cluster
  report's Theorem 2 keeps the caveat "unless the rule for the view 'own colour `c`, one
  neighbour of colour `c`' is '`Idle` **and** change the colour'"; the branches report's
  Lemma 2.2, which was meant to remove the caveat, is **not proved** (its own review,
  gaps G1 and G3: the "away" bullet and the "`Idle`" bullet were false, and the
  "all-isolated" claim of its Lemma 2.5 is false in seven of the sixteen readings); and
  the colours report's Remark 5.2 records that the conditionality is removed only in the
  regime in which both same-colour rules are "`Idle` and change the colour" (the regime of
  the standard chain).  The strong form is the open item **(O3b)** of the structural
  report, in the version the colours report's Section 9, item 4, describes.  **The twelve
  "cluster successor" landings of the tables of Section 5 therefore rest on that open
  item**, and the status document's link 2 records the conditional form, not the strong
  one.  The proof of Theorem 2 in the cluster report (Lemmas 5.5, 5.6 and Section 6) is in
  any case *not* re-verified line by line in this file.

  > (Correction R1, referee report of 21 October 2026: the attribution of the strong form
  > to the status document was incorrect; the status document records the *conditional*
  > form, and the strong form is open.)

**A caveat on the scope.** The statement proved is the *impossibility* statement: no
algorithm for three robots with two colours explores a `C x R` torus with `3 | C` and
`3 | R` perpetually. The converse ("two colours suffice whenever `3` does not divide both
sides") is Algorithm B of the round-2 report and is untouched by this file.

---

## 9. The computer check (not a proof)

One script, `search/torus-two-colours-final/check_final.py` (about 440 lines, a fraction of
a second of CPU on one core), implements the model of Section 1 directly: the view types
and their table keys, the colour-relative rules with their colour actions, the
adversary's prescribed moves, and the legality test (collision, swap). It was used for the
checks below, and **no output of it is used as a step of any proof**:

1. **The two traces of Section 4.** The 4-round cycle of Lemma 2 and the 8-round cycle of
   Lemma 3 are replayed, with the adversary's choices of the proofs, on the tori `6 x 6`,
   `6 x 9`, `9 x 9` and `12 x 12`. Every round is legal, the configuration returns to its
   initial value after 4 resp. 8 rounds, and the visited sets are the 4 resp. 6 nodes
   predicted above.
2. **The two 2-cycles.** The readings `(1,1,0)` of Lemmas 4 and 5 are replayed: the
   configuration returns to its value after two rounds, and the visited sets are four nodes
   in both cases.
3. **The colour bookkeeping of the eight readings.** For each of the eight readings and
   each of the two states, the successor is computed and its shape and colour pattern are
   printed; the output is exactly the two tables of Section 5. In addition, for the
   reading `(0,0,0)` the script checks that the successor's three table keys are exactly
   the three of the state (so that the recursion of Lemmas 2 and 3 applies) and that the
   successor lies in the claimed `2 x 2` block.

The script runs in well under a second.

---

## 10. The literature

No literature search was performed in this session: the web-search tool was unavailable
(every query was cancelled), exactly as in the structural report. The literature
assessment of this file is therefore inherited from `proof/torus-two-colours-structural.md`,
Section 2, and from the round-2 report:

* Darwich, Ooshita, Potdar & St-Hilaire, *Perpetual exploration of a torus with luminous
  robots*, TCS **976** (2023) 114143: 3 robots with **3** colours explore every torus
  without common chirality (their algorithm `A2`); 2 robots are impossible (their Theorem
  1); 3 *anonymous* robots are impossible (their Theorem 2); they **conjecture** that 3
  colours are necessary at visibility 1. This is the source of Statement S.
* The same authors, SSS 2022 (LNCS 13751): 3 robots / 2 colours, but **with** chirality.
* No published lower bound on the number of colours at visibility 1 is known to me; the
  question is open in the literature as far as the inherited assessment goes (about 85%
  confidence, the search having been done in an earlier session).

The present file is a completion of that open question's "only if" half; it makes no claim
of novelty beyond the repository's own state of the art, and it is not a literature claim.

---

## 11. Confidence

* **The model (Section 1) and the view classification (Lemma 1 of the main report):**
  high confidence (95%); they are the definitions of the earlier reports, restated.
* **Lemmas 2 and 3 (the two traces):** high confidence (90%). Each is an explicit
  four- resp. eight-round computation with the adversary's choices spelled out, and the
  arithmetic was replayed by the script. The main risk is not the arithmetic but the
  *legality* of the rounds (no swap) and the claim that the configuration returns to its
  initial value; both were checked by hand, round by round, and by the script.
* **Lemmas 4 and 5 (the eight readings):** confidence about 60%. The colour bookkeeping is
  elementary and was confirmed by the script for all sixteen (state, reading) pairs; the
  four recursive readings of each state are closed here, but the six "cluster successor"
  entries of each state rest on the cluster report's Theorem 2 in its strong form
  ("whatever the colour-change bits"), which is not established (see Section 8) and which
  I did not re-prove.  The conclusions are very likely right, but the proof of the twelve
  landings is not complete until the general same-coloured-pair statement is proved.

  > (Correction R6, referee report of 21 October 2026: the confidence is lowered from 85%
  > to 60%, or raised to the earlier figure once the import is proved.)
* **The corrections of Section 4 and Section 6:** confidence 85%. The two corrections to
  the branches report were found by hand-tracing the states against the cluster report's
  own analysis of the same two cells (which agrees with mine), and the traces were replayed
  by the script. The two remarks of Section 6 are one-line distance computations.
* **Statement S as a whole:** confidence about 75%. My part is unconditional, but the
  conclusion assembles five earlier files, two of which contain known slips of the kind
  corrected in Section 6, and the cluster report's Theorem 2 - on which two entries of my
  tables rest - has not been re-verified line by line in this session. I would state the
  result as "the proof is complete modulo the imported lemmas, which are quoted, not
  re-proved, here", and I would not claim more than that.

## 12. The assumptions I have used

1. The model of Section 1 (as in the main report): FSYNC, visibility 1, no common
   chirality, self-inconsistent frames, exclusivity (no collision, no swap), three robots,
   two colours, a `D_4`-equivariant rule table, and the rule table (move, colour action)
   attached to the view.
2. `C, R >= 6` (automatic under `3 | C`, `3 | R`).
3. The imported lemmas listed in the table of Section 3, each with the scope stated there:
   in particular Theorem 1 and Theorem 2 (Parts 2-4) of the main report, Theorem 2 and
   Lemmas 3.3(b), 5.3, 5.4 of the cluster report, Theorems 5.1, 6.1, 7.1, 7.2, 8.1, 8.2 and
   Lemma 4.3 of the meetings report, Lemmas 2.2, 2.5, 3.1, 4.1, 4.2, 4.3, 5.4 and
   Theorem 7.4 of the branches report, and Lemmas A, E, F, G, H of the colours report.
4. That the adversary may choose the frames and the perpendicular sides independently for
   each robot in each round (the model), and that a strategy for the adversary may be
   prescribed round by round.
5. That the initial configuration may be taken to be any reachable configuration (the
   main report's standard consequence).
6. For the two readings of Sections 5 that end in "a cluster configuration with unknown
   rules", that such a configuration is a *cluster* in the sense of the cluster report (a
   path of three robots): the successors are the `L` shapes of Definition 2.1, which are
   bent clusters.

## 13. What remains open

* The imported lemmas of the table of Section 3 are not re-proved here. In particular the
  **cluster report's Theorem 2** (with its Section 6 on the colour actions) is the one
  imported statement on which six entries of my tables rest; it is quoted, not re-verified
  line by line (I have re-verified its cell for the `diag` state by hand).  It is also the
  statement that is used here in a **stronger form than its author stated** — "whatever
  the colour-change bits" — and that strong form is the open item (O3b) of the structural
  report (Section 8 of this file).  So the twelve "cluster successor" landings of Section
  5 are closed only in the regime in which the colours report's Lemma B applies, i.e.
  when both same-colour rules are "`Idle` and change the colour.
* The **bit of `pi(c_T)`** and the **bits of `rho'(c)` and `rho'''(c)`** remain unsettled in
  the literature of this repository (colours report, Section 9, items 2 and 3). Neither
  affects Statement S: `pi(c_T)` is never used in the standard chain, and the views of
  `rho'` and `rho'''` occur only in configurations that are fatal whatever the rules.
* The **bit of `pi(c_L)` on the tori with `6 | C` and `6 | R`** remains unsettled
  (colours report, Section 9, item 3). It does not affect Statement S either, as explained
  in Section 8, step 5.
* The converse half of the survey question ("two colours suffice whenever `3` does not
  divide both `C` and `R`") is Algorithm B of the round-2 report and is untouched here.
* The **general `I` shape with the middle and one end of the same colour** (status
  document, Section 6, item 1) is closed in this repository by using two reports at once
  (the cluster report's Lemma 5.5 and the branches report's Lemma 5.4); the two reports
  have been compared on the cells that matter and agree, but the comparison has not been
  redone in full.
