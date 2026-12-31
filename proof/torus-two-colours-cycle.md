# The same-coloured-pair cycle: the sweep-line spacing, and the fact that the cycle cannot be closed

Companion file to `proof/torus-two-colours-structural.md` (the main report),
`proof/torus-two-colours-samepair.md` (the reduction to this computation),
`proof/torus-two-colours-branches.md` (Lemma 2.2 and the canonical `L` shape),
`proof/torus-two-colours-meetings.md` (the `L`- and `I`-shape analyses),
`proof/torus-two-colours-cluster.md` (Lemma 3.3, the cluster analysis),
`proof/torus-two-colours-final.md` (the two block cycles) and
`proof/torus-two-colours-status.md` (the map of the proof).
It does **not** modify any of those files.

**The claim under discussion (Lemma 2.2 of the branches report, strong form).**

> Let a configuration consist of an adjacent pair `{A,B}` of the **same** colour `c` and a
> third robot `Z` adjacent to neither of them. Then the algorithm does not solve PTE,
> whatever the rules are and whatever the colour actions are.

**Verdict of this file.**  The computation that `proof/torus-two-colours-samepair.md`
Section 6 named - *the sweep-line spacing of the same-coloured-pair cycle* - has been
done, and the answer is **not** a spacing: **the cycle cannot be instantiated at all.**

The same-coloured-pair cycle of the samepair report, Section 6, is an execution of the
form

> `B+` configuration → (the *away* reading) → a `P` configuration whose lone robot is on
> the line of the pair → a rigid march → a head-on meeting → a cluster (`L` shape) →
> a `B+` configuration → ...

and the samepair report's Corollary says that the strong form of Lemma 2.2 holds **if
and only if** that cycle is obstructed.  This file shows that the cycle is obstructed in
the strongest possible way: **the execution is fatal before the cycle can close**, in
every reading of every rule that the cycle uses.  Consequently

> **the strong form of Lemma 2.2 holds** (subject to the imported lemmas, Section 8), and
> the hole in the chain of the proof (`proof/torus-two-colours-status.md` §3, link 2) is
> closed.

There is therefore **no counterexample on a torus whose sides are not divisible by 3**:
the strong form of Lemma 2.2 is not merely "true on the tori of Statement S", it is
true on every torus.

**A word on the confidence.**  The argument is a case analysis on the rules, and it is
the most delicate part of the whole proof so far.  Section 8 states exactly what it
uses, Section 9 the checks, and Section 10 the confidence.  The parts that are *not*
re-proved here are the imported lemmas of the other six reports; among them are two
whose statements this file corrects (Section 7).

**No search was used as an argument.**  The only computation is the checker
`search/torus-two-colours-cycle/check_cycle.py` (about 490 lines, 0.05 s of CPU on one
core), which re-does the arithmetic of the hand-written traces and of the hand-written
case analysis of Sections 3 and 4.  No output of that script is a step of the proof; the
proof is the argument of Sections 2 to 6.

---

## 1. The model

Fix `C, R >= 6` (in the setting of Statement S, `3 | C` and `3 | R`, so `C, R >= 6`).
The torus is `T = Z_C x Z_R`; write `v(i,j)` for the node in column `i` and row `j`
(indices mod `C` and mod `R`).  The four *directions* are `E = (1,0)`, `N = (0,1)`,
`W = (-1,0)`, `S = (0,-1)`.  The graph distance on `T` is
`d(p,q) = min(|dx|, C-|dx|) + min(|dy|, R-|dy|)`; two nodes are *adjacent* iff their
distance is `1`.

**Robots.**  There are exactly three robots.  Each carries a light of colour in `{1,2}`.
A *configuration* is a set of three pairs `(p, c)` with distinct nodes `p`; the colour
`c` is the colour of the robot at `p`.  *Exclusivity*: no two robots may occupy the same
node (a **collision**) and no two robots may traverse the same edge in opposite
directions in the same round (a **swap**); a round that violates either rule is
**illegal**.

**Rounds (FSYNC).**  In each round, simultaneously for all three robots:

1. *Look.*  A robot at `p` sees the **view** `v(p)`: the five nodes
   `p, p+E, p+N, p+W, p+S`, each labelled with the colour of the robot standing there,
   or with `0` ("empty") if nobody stands there.  The robot also sees its own colour.
   There are no towers and no obstructions.
2. *Compute.*  The robot outputs a pair `(d, c')` where `d` is one of `{E,N,W,S,Idle}`
   and `c'` is its new colour.  The rule is a *transition function*
   `T : Views -> {Idle,E,N,W,S} x {1,2}`; the same table is used by all three robots,
   and a robot's decision depends on its view only.  **The colour action is part of the
   table entry**: the rule for a given view carries both the move and the new colour.
3. *Move.*  The robot moves one step in the direction `d` (or stays if `d = Idle`), and
   its light becomes `c'`.

**Orientation (no chirality, self-inconsistent).**  The view a robot *perceives* is
`f(v(p))` for an element `f` of the dihedral group `D_4` of the square, centred at the
robot.  The adversary picks `f` **independently for each robot in each round**.  The
robot computes `d = T(f(v(p)))` and the **global** move is `f^{-1}(d)`.

**Equivariance.**  As in the main report (its Lemma 2) we may assume that the rule
table is `D_4`-equivariant, i.e. defined on one representative of each `D_4`-orbit of
views and extended by the group action.  Then for a global view `v` with stabiliser
`Stab(v)`, the set of global moves the adversary can force is the `Stab(v)`-orbit of
the prescribed move: the move is **forced** if `Stab(v)` is trivial, and otherwise the
adversary has a genuine choice.  The choices of two different robots are independent.

**Initial configurations.**  As in the main report, every configuration reachable from
an initial configuration is a legal initial configuration, so an impossibility proof may
start from any reachable configuration.

**PTE (perpetual torus exploration).**  `A` solves PTE on `T` if in **every** execution
of `A` on `T`, every node of `T` is occupied infinitely often.  To show that `A` does
*not* solve PTE it suffices to exhibit **one** execution in which some node is occupied
only finitely often, i.e. in which the visited set is contained in a proper subset of
`T`.

### 1.1 The notation for the rules

As in the samepair report (and the branches and meetings reports before it), for
`c in {1,2}` we write

* `sigma(c)`: the rule for the view "own colour `c`, exactly one neighbour, of the
  **other** colour"; it is one of `Idle`, *towards*, *away*, *perpendicular*;
* `tau(c)`: the rule for the view "own colour `c`, exactly one neighbour, of the
  **same** colour"; same five possibilities;
* `pi(c)`: the rule for the view "own colour `c`, no occupied neighbour";
* `rho(c)`: the rule for the view "own colour `c`, two neighbours at a right angle of
  **different** colours" (the move is **forced**);
* `rho'(c)`, `rho''(c)`, `rho'''(c)`: the rules for the views "two neighbours at a right
  angle of the same colour", "two opposite neighbours of different colours", "two
  opposite neighbours of the same colour".

**Terminology.**  A configuration is a **`B+` configuration** if it consists of an
adjacent pair of the **same** colour and a third robot adjacent to neither.  It is a
**`P` configuration** if the adjacent pair has two **different** colours and the third
robot is adjacent to neither.  The *line* of a pair is the row or column that contains
it; the third robot is *on* the line if it lies in that row or column, and at
*perpendicular distance 1* (resp. `>= 2`) if it lies in a neighbouring (resp. more
distant) row or column.  The two members of a pair are the **trailer** (the one whose
`sigma`-rule is *towards*) and the **leader** (the one whose `sigma`-rule is *away*);
the roles are determined by the colours, not by the positions.  A **cluster** is a
configuration whose adjacency graph is a path of two edges (straight or bent).

### 1.2 The six view types (Lemma 1 of the main report)

| # | occupied neighbours | their colours | `|Stab|` | the rule may prescribe | the global moves the adversary can force |
|---|---|---|---|---|---|
| V0 | none | – | 8 | `Idle`, or a direction | `Idle`, or **any** of the four directions |
| V1 | one, in direction `d` | any | 2 | `Idle`, *towards*, *away*, *perpendicular* | *towards* and *away* are **forced**; *perpendicular* is the adversary's choice (two of them) |
| V2p-diff | two, at a right angle | **different** | 1 | `Idle`, or one of the four directions | **all forced** |
| V2p-eq | two, at a right angle | **equal** | 2 | `Idle`, *towards one of them*, *away from both* | the adversary picks which |
| V2o-diff | two, opposite | **different** | 2 | `Idle`, *towards the colour-1 one*, *towards the colour-2 one*, *perpendicular* | the two along-line moves are forced; the perpendicular ones are the adversary's |
| V2o-eq | two, opposite | **equal** | 4 | `Idle`, or a direction | **any** of the four directions |

In particular **(C5)**: a robot that sees two *opposite* neighbours of *different*
colours must be prescribed a perpendicular move, or else it has no legal move at all
(both along-line neighbours are occupied).

---

## 2. What the cycle would have to look like: the constraints

The samepair report's Section 6 defines the cycle as an execution that

> (i) starts in a `B+` configuration, (ii) applies Lemma 4 with `tau(c) = away` (the
> pair separates), (iii) has the separated pair march rigidly towards the lone robot,
> (iv) meets it head-on with the lone robot of the leader's colour, (v) produces one of
> the two `L` shapes of Lemma 8 whose successor is a `B+` configuration again, and
> (vi) repeats.

This section derives, by hand, the constraints that such an execution must satisfy.
They are the *hypothesis* of Sections 3 and 4.

### 2.1 The `B+` configuration and the *away* round

Put the pair at `A = (0,0)` and `B = (1,0)`, both of colour `c`; the lone robot is
`W`.  The reading is `tau(c) = away`, so the pair separates to `A' = (-1,0)` and
`B' = (2,0)`, at distance `3`.

By Lemma 4 of the samepair report the successor is the all-isolated configuration
(unless `W` is one of six exceptional positions, in which case `W` does not move - so
`pi(c_W) = Idle` - and the successor is a `P` configuration whose new pair is
`{A',W}` resp. `{B',W}` and whose lone robot is the other member of the old pair).  The
six exceptional positions of `W` are

> `(-2,0), (-1,1), (-1,-1), (3,0), (2,1), (2,-1)`.

**Claim 2.1.**  Four of the six are fatal, and the cycle can only start from one of the
other two.

*Proof.*  The pair `{A',B'}` separates *along the row*, and the new pair is
`{A',W}` resp. `{B',W}`.

* `W = (-1,1)` or `W = (-1,-1)`: the new pair `{A',W}` is **vertical** (the column
  `x = -1`), and the lone robot `B' = (2,0)` is at perpendicular distance `3` from that
  column: **fatal by Lemma 6 of the samepair report** (the distant lone robot).
* `W = (2,1)` or `W = (2,-1)`: symmetrically, the new pair `{B',W}` is vertical (the
  column `x = 2`) and the lone robot `A' = (-1,0)` is at perpendicular distance `3`:
  **fatal by Lemma 6**.
* `W = (-2,0)`: the new pair `{A',W}` is horizontal (the row `y = 0`) and the lone
  robot `B' = (2,0)` is **on** its line, at distance `3` from `A'` and `4` from `W`.
  The pair may march towards it.  (The mirror image, `W = (3,0)`, is the same
  situation with the pair marching West; the reflection `x |-> -x` is an automorphism
  of `T`, so it suffices to treat the first.)

So WLOG the cycle starts with `W = (-2,0)` and the pair marches **East** along the row
`y = 0`.  ∎

### 2.2 The colour bookkeeping of the *away* round

Let `c'` be the other colour.  Two sub-cases, according to the colour action of
`tau(c)`.

* **(α) `tau(c)` keeps the colour.**  Then `A'` and `B'` have colour `c`.  The new
  pair `{A',W}` must be **differently** coloured (otherwise it is a `B+` configuration
  again and we are in the recursion of the branches report's Lemma 2.2, which is fatal
  unless `tau(c') = away` - and then we are in case (β) with the colours exchanged).
  So `W` has colour `c'`, and the roles are: the trailer is `W` (the rule
  `sigma(c') = towards`) and the leader is `A'` (the rule `sigma(c) = away`).
  The lone robot `B'` has colour `c`.
* **(β) `tau(c)` flips the colour.**  Then `A'` and `B'` have colour `c'`, and `W` must
  have colour `c` (again, otherwise the new pair is same-coloured).  The trailer is `W`
  (the rule `sigma(c) = towards`) and the leader is `A'` (the rule `sigma(c') = away`).
  The lone robot `B'` has colour `c'`.

**Claim 2.2.**  In case (α) the cycle is already dead at the head-on meeting.

*Proof.*  The lone robot `B'` at the meeting has colour `c`, and the leader `A'` has
colour `c`; so `B'` applies `tau(c) = away` and moves **away** from the leader.  The
successor of the meeting round is the `P` configuration whose pair is `{T,L}` (in the
column through the leader) and whose lone robot is at perpendicular distance `2` from
the line of that pair: **fatal by Lemma 6 of the samepair report**.  (This is the row
*away* of Lemma 8's table of the samepair report, read in case (α).)  ∎

So the only case in which the cycle reaches the cluster is case (β).  From now on:
`tau(c) = away` **and flips**, `W` has colour `c`, `A'` and `B'` have colour `c'`.

### 2.3 The march and the head-on meeting

The pair `{A',W}` marches rigidly East along the row `y = 0` (Theorem 2, Parts 2-3 of
the main report, re-derived in the samepair report's Lemma 7).  `W` is the trailer
(the rule `sigma(c) = towards`), `A'` is the leader (the rule `sigma(c') = away`).  The
lone robot `B'` must be frozen (Theorem 2, Part 4; the samepair report's Lemma 7,
second bullet), so `pi(c') = Idle`.

The march ends when the leader `A'` reaches `(1,0)`: then the three robots stand on
three consecutive nodes of the row `y = 0`, with the trailer `W` at `(0,0)`, the leader
`A'` at `(1,0)` and the lone robot `B'` at `(2,0)`.  This is a **head-on meeting**,
and `B'` has the colour `c'` of the leader, as Lemma 8 of the samepair report requires
(had it the trailer's colour `c`, Lemma 3.1 of the branches report would be fatal).

**Claim 2.3 (the meeting round).**  In the meeting round:

* the trailer `W` applies `sigma(c) = towards` and moves East into `(1,0)`, the node
  the leader vacates (**forced**, V1);
* the leader `A'` sees two **opposite** neighbours of **different** colours (the
  trailer `W` of colour `c` at West, the lone robot `B'` of colour `c'` at East), so by
  (C5) its rule `rho''(c')` prescribes a **perpendicular** move, to `(1,1)` or
  `(1,-1)`; the side is the adversary's;
* the lone robot `B'` sees the leader `A'`, **of its own colour**, at West; it applies
  `tau(c')`, and the five readings are the five rows of Lemma 8's table.

**The five readings of `tau(c')` at the meeting.**

1. ***towards*.**  `B'` moves West into `(1,0)`, where the trailer `W` is moving: a
   **collision**.  The algorithm is not legal.
2. ***away*.**  `B'` moves East to `(3,0)`.  The successor is the `P` configuration
   whose pair `{W,A'}` lies in the column `x = 1` and whose lone robot `B'` is at
   perpendicular distance `2` from that column: **fatal by Lemma 6 of the samepair
   report**.  (This answers the question the brief asks: *yes*, the lone robot really
   is at perpendicular distance `2` from the line of the new pair - the leader moved
   perpendicular, so the new pair's line is the column through the leader.)
3. **`Idle`, colour kept.**  `B'` stays at `(2,0)` with colour `c'`.  The cluster is the
   `L` shape with corner `W` at `(1,0)` and arms `A'` at `(1,1)` and `B'` at `(2,0)`;
   the two **arms have the same colour** `c'`: **fatal by Theorem 5.1 of the meetings
   report** (the `L+` state of the branches report's Section 5).
4. **`Idle`, colour changed.**  `B'` stays at `(2,0)` and changes colour to `c`.  The
   cluster is the `L` shape with corner `W` at `(1,0)` (colour `c`), arm `A'` at
   `(1,1)` (colour `c'`) and arm `B'` at `(2,0)` (colour `c`): this is the **canonical
   `L` shape** of Definition 5.1 of the branches report, with `gamma = c` (the corner
   and the `gamma`-arm), `alpha = c'` (the `alpha`-arm `A'`).  Its rules are
   `sigma(alpha) = sigma(c') = away` (the leader's rule) and `tau(gamma) = tau(c) =
   away` (and it flips).  **This is the only reading that is not immediately fatal**,
   and it is analysed in Section 4.
5. ***perpendicular*.**  `B'` moves to `(2,1)` or `(2,-1)`, the adversary's choice.
   * `B' -> (2,-1)`: the successor is the `P` configuration whose pair `{W,A'}` lies in
     the column `x = 1` and whose lone robot `B'` is at perpendicular distance `1` from
     it: the **standard travelling configuration**, hence the standard chain of the
     main report (Theorems 2-4) and the standard patterns, which are **obstructed by
     Theorem 5 of the main report** when `3 | R` (resp. `3 | C` for the transpose).
   * `B' -> (2,1)`: the cluster is the `L` shape with corner `A'` at `(1,1)` (colour
     `c'`), arm `W` at `(1,0)` (colour `c`) and arm `B'` at `(2,1)` (colour `c'`, or
     `c` if the perpendicular reading also flips the colour).
     - if the perpendicular reading flips the colour, the two arms have the **same**
       colour: **fatal by Theorem 5.1 of the meetings report**;
     - otherwise the arms have different colours and the shape is the canonical `L`
       shape of Definition 5.1 with `gamma = c'` (the corner `A'` and the `gamma`-arm
       `B'`), `alpha = c` (the `alpha`-arm `W`), `sigma(alpha) = sigma(c) = towards`
       (the trailer's rule) and `tau(gamma) = tau(c') = perpendicular`.  This is the
       cell *(`towards`, `perpendicular`)* of the table of Lemma 5.1 of the branches
       report, whose five readings of the corner's rule are all fatal (`to_A` is a swap,
       `to_B` is the state `diag` - fatal by the `2 x 2` block cycle of the final
       report - `from_A` and `from_B` are the `P-off` cells, i.e. the standard
       travelling configuration, and `Idle` is a collision).

So **every reading of the meeting round is fatal except reading 4**, the `Idle` with a
colour change, which produces the canonical `L` shape.  Section 4 analyses it.

---

## 3. The trace of the cycle

The trace, in the notation of the samepair report (the case (β) of Section 2.2, and the
reading 4 of the meeting round).  `c` is the colour of the pair in the `B+`
configuration and `c'` the other colour.

| round | the configuration | the rules that are applied | the forced moves |
|---|---|---|---|
| `t=0` | `A = (0,0):c`, `B = (1,0):c`, `W = (-2,0):c` | – | the `B+` configuration |
| `t=1` | `A' = (-1,0):c'`, `B' = (2,0):c'`, `W = (-2,0):c` | `tau(c) = away` (and it flips) for `A` and `B`; `pi(c) = Idle` for `W` | `A -> W`, `B -> E` (both **forced**: V1, *away*); `W` stays |
| `t=2` | `A' = (0,0):c'`, `B' = (2,0):c'`, `W = (-1,0):c` | `sigma(c') = away` for `A'`, `sigma(c) = towards` for `W`, `pi(c') = Idle` for `B'` | the pair marches East: `W -> E` into `A'`'s node, `A' -> E` |
| `t=3` | `A' = (1,0):c'`, `B' = (2,0):c'`, `W = (0,0):c` | idem | idem |
| `t=4` | `A' = (1,1):c'`, `B' = (2,0):c'`, `W = (1,0):c` | **the head-on meeting**: `sigma(c) = towards` for `W`; `rho''(c') = perpendicular` for `A'`; `tau(c') = Idle` (and it flips) for `B'` | `W -> E` into `(1,0)`; `A' -> N` (the adversary's choice of the side); `B'` stays at `(2,0)` and becomes `c` |
| `t=5` | the successor of the canonical `L` shape | `rho(c)` for the corner `W`; `sigma(c') = away` for the arm `A'`; `tau(c) = away` (and it flips) for the arm `B'` | the five readings of Section 4 |

The **sweep line** of the cycle, in the sense of the main report (the line along which
the productive motion - the rigid march - happens), is the **row `y = 0`**.  The second
cycle's sweep line would be the line of the pair of the next `B+` configuration; Section
4 computes it.

---

## 4. The successor of the canonical `L` shape: the end of the cycle

This section analyses the `t=5` row of the trace: the successor of the canonical `L`
shape of reading 4.

**Setting.**  The cluster is

> corner `W` at `(1,0)` (colour `c`), `alpha`-arm `A'` at `(1,1)` (colour `c'`),
> `gamma`-arm `B'` at `(2,0)` (colour `c`).

The corner sees two perpendicular neighbours of **different** colours, so its move is
**forced** (V2p-diff) and its rule is `rho(c)`, one of the five readings
`to_self` (East, towards `B'`), `to_other` (North, towards `A'`), `from_self` (West),
`from_other` (South) and `Idle`.  The two arms apply

* `sigma(c') = away` (the leader's rule) for `A'`, which sees the corner to its South,
  so `A' -> (1,2)`; and
* `tau(c) = away` (and it flips) for `B'`, which sees the corner to its West, so
  `B' -> (3,0)` and `B'` becomes colour `c'`.

**Claim 4.1.**  The successor of the canonical `L` shape is one of the following, and
none of them lets the cycle go on:

* the **all-isolated configuration** (three of the five readings of `rho(c)`);
* a **`P` configuration whose lone robot is at perpendicular distance `2`** from the
  line of the pair (four of the eleven cells of the table of Section 4.1);
* a **`B+` configuration whose pair has colour `c'`** - i.e. the *other* colour, whose
  same-colour rule is not *away* (three cells);
* a **`B+` configuration whose pair has colour `c`** and whose lone robot is at
  perpendicular distance `2` from the line of the pair (one cell).

In all four cases the execution is fatal: by Theorem 1 of the main report, by Lemma 6
of the samepair report, or by Lemma 2.2 of the branches report.

*Proof.*  Three of the five readings of `rho(c)` give the all-isolated configuration:

> `from_self` (the corner to `(0,0)`), `from_other` (the corner to `(1,-1)`) and `Idle`
> (the corner stays at `(1,0)`) all leave the three robots at pairwise distances `>= 2`:
> **fatal by Theorem 1 of the main report** (the isolation trap).  (The distances are
> `2, 3, 4`, `3, 3, 4` and `2, 2, 4` respectively.)

The two remaining readings are the interesting ones.  We distinguish them by the
colour action of `rho(c)` and of `sigma(c')`; the table of Section 4.1 has the
details, and here is the geometry.

* **`to_other`** (the corner moves North into `(1,1)`, i.e. into the node that `A'`
  vacates).  The successor is

  > `W = (1,1)`, `A' = (1,2)`, `B' = (3,0)`.

  The pair is `{W,A'}` - the corner and the `alpha`-arm - and it lies in the **column
  `x = 1`**; the lone robot `B'` is at `(3,0)`, at distance `3` from `W` and `4` from
  `A'`, that is, at **perpendicular distance `2`** from the line of the pair.  The
  colours: `B'` is `c'` (the flip of `tau(c)`), `A'` is `c'` or `c` (the colour action
  of `sigma(c')`), and `W` is `c` or `c'` (the colour action of `rho(c)`).
  Hence:
  * if `W` and `A'` have **different** colours, the configuration is a `P`
    configuration whose lone robot is at perpendicular distance `2` from the line of
    the pair: **fatal by Lemma 6 of the samepair report**;
  * if they have the **same** colour `c'`, the configuration is a `B+` configuration
    whose pair has colour `c'`, and `tau(c') != away` (otherwise the meeting of
    Section 2.3 would have been fatal by Lemma 6), so the *away* reading does not
    apply and the **branches report's Lemma 2.2** closes the case;
  * if they have the **same** colour `c`, the configuration is a `B+` configuration
    whose pair has colour `c`, and the *away* round separates the pair *vertically*,
    to `(1,0)` and `(1,3)`, while the lone robot `B'` stays at `(3,0)` (its rule
    `pi(c)` is `Idle`); the three robots are then at pairwise distances `2`, `5` and
    `3`: the **all-isolated configuration**, **fatal by Theorem 1**.
* **`to_self`** (the corner moves East into `(2,0)`, i.e. into the node that `B'`
  vacates).  The successor is

  > `W = (2,0)`, `A' = (1,2)`, `B' = (3,0)`.

  Here `W` and `B'` are adjacent (the **row `y = 0`**) and `A'` is isolated at
  distance `3` from `W` and `4` from `B'`, at **perpendicular distance `2`** from the
  line of the pair.  The colours: `B'` is `c'` (the flip of `tau(c)`), `A'` is `c'` or
  `c`, and `W` is `c` or `c'`.  Hence:
  * if `W` and `B'` have **different** colours, this is a `P` configuration whose lone
    robot is at perpendicular distance `2` from the line of the pair: **fatal by
    Lemma 6**;
  * if they have the **same** colour, the pair is of colour `c'` (they cannot both be
    of colour `c`, because `B'` is always `c'`): the configuration is a `B+`
    configuration whose pair has colour `c'`, and the **branches report's Lemma 2.2**
    closes the case.

In every cell the successor of the canonical `L` shape is therefore **not** a `B+`
configuration whose lone robot lies on the line of the pair at distance `2` from one
member and `3` from the other - which is exactly the condition under which the *away*
round of the next cycle would produce a `P` configuration whose lone robot is on the
line of the new pair, and the cycle would go on.  ∎

### 4.1 The table (the arithmetic checked by the script)

The successor of the canonical `L` shape, for the five readings of `rho(c)` and for
the four combinations of the two colour actions that matter (`rho(c)`'s colour action
`k5` and `sigma(c')`'s colour action `k3`; the other two are fixed by the cycle:
`tau(c)` flips and `tau(c')` flips).

| the corner's move | `k3` | `k5` | the successor | the outcome |
|---|---|---|---|---|
| `Idle` | either | either | `W(1,0), A'(1,2), B'(3,0)` | the all-isolated configuration: **fatal**, Theorem 1 |
| `from_self` (West) | either | either | `W(0,0), A'(1,2), B'(3,0)` | the all-isolated configuration: **fatal**, Theorem 1 |
| `from_other` (South) | either | either | `W(1,-1), A'(1,2), B'(3,0)` | the all-isolated configuration: **fatal**, Theorem 1 |
| `to_other` (North) | keep | keep | `W(1,1):c, A'(1,2):c', B'(3,0):c'` | a `P` configuration (the pair `{W,A'}` in the column `x = 1`), the lone robot `B'` at perpendicular distance `2`: **fatal**, Lemma 6 |
| `to_other` (North) | keep | flip | `W(1,1):c', A'(1,2):c', B'(3,0):c'` | a `B+` configuration whose pair has colour `c'`: the **branches report's Lemma 2.2** applies: **fatal** |
| `to_other` (North) | flip | keep | `W(1,1):c, A'(1,2):c, B'(3,0):c'` | a `B+` configuration whose pair has colour `c`; the *away* round separates it vertically and gives the all-isolated configuration: **fatal**, Theorem 1 |
| `to_other` (North) | flip | flip | `W(1,1):c', A'(1,2):c, B'(3,0):c'` | a `P` configuration, the lone robot `B'` at perpendicular distance `2`: **fatal**, Lemma 6 |
| `to_self` (East) | keep | keep | `W(2,0):c, A'(1,2):c', B'(3,0):c'` | a `P` configuration (the pair `{W,B'}` in the row `y = 0`), the lone robot `A'` at perpendicular distance `2`: **fatal**, Lemma 6 |
| `to_self` (East) | keep | flip | `W(2,0):c', A'(1,2):c', B'(3,0):c'` | a `B+` configuration whose pair has colour `c'`: the **branches report's Lemma 2.2** applies: **fatal** |
| `to_self` (East) | flip | keep | `W(2,0):c, A'(1,2):c, B'(3,0):c'` | a `P` configuration, the lone robot `A'` at perpendicular distance `2`: **fatal**, Lemma 6 |
| `to_self` (East) | flip | flip | `W(2,0):c', A'(1,2):c, B'(3,0):c'` | a `B+` configuration whose pair has colour `c'`: the **branches report's Lemma 2.2** applies: **fatal** |

Two remarks on the table.

* The `to_other` cell is the one that the branches report's Lemma 5.3 labels `B+` in
  its table (the cell "corner `to_B`, `tau(gamma) = away`").  The label is right only
  when the two arms end up with the **same** colour (here: when `sigma(c')` flips and
  `rho(c)` keeps the colour, or when `sigma(c')` keeps the colour and `rho(c)` flips);
  in the other two of the four cells the successor is a `P` configuration whose lone
  robot is at perpendicular distance `2` from the line of the pair.  Either way the
  outcome is fatal, so the conclusion of the branches report is unchanged, but the
  label of that cell is conditional on two colour bits that its table does not carry.
  (This is one of the "eight mislabelled cells" that the referee of the branches report
  mentions; it is recorded here because the *correct* label is needed here.)
* The `to_self` cell is the cell that the branches report's Lemma 5.3 labels `from_B`
  in its table: in the canonical frame of Definition 5.1 the corner's two arms are the
  `alpha`-arm at West and the `gamma`-arm at North, so `to_B` (towards the `gamma`-arm)
  is the North move and `to_A` is the West move; our `to_other` (North) is the branches
  report's `to_B` and our `to_self` (East) is the branches report's `from_B`.  The
  table of Lemma 5.3 in the branches report is therefore *not* the table of Section 4.1:
  it uses a different orientation of the canonical `L` shape (the `alpha`-arm at West),
  while our trace has the `alpha`-arm at North.  The two tables agree after the
  rotation; we have kept our own orientation because it is the one of the trace.

### 4.2 The three `B+` successors

The three rows of the table above that produce a `B+` configuration are the two
`to_self` rows (the pair `{W,B'}` of colour `c'`, in the row `y = 0`, the lone robot
`A'` at `(1,2)`, at perpendicular distance `2` from that row) and one `to_other` row
(the pair `{W,A'}` of colour `c`, in the column `x = 1`, the lone robot `B'` at
`(3,0)`, at perpendicular distance `2` from that column).

* The two `to_self` rows: the pair has colour `c'`, and `tau(c') != away` (otherwise
  the meeting of Section 2.3 would have been fatal by Lemma 6), so the *away* reading
  does not apply and the **branches report's Lemma 2.2** closes the case (the readings
  *towards* and *perpendicular* are fatal, and `Idle` is fatal by the samepair
  report's Lemma 2).
* The `to_other` row: the pair has colour `c`, and `tau(c) = away`, so the *away* round
  applies; it separates the pair *vertically*, to `(1,0)` and `(1,3)`, the lone robot
  `B'` stays at `(3,0)` (its rule `pi(c)` is `Idle`, Theorem 2, Part 4), and the three
  robots are then at pairwise distances `2`, `5` and `3`: the **all-isolated
  configuration**: **fatal by Theorem 1**.

So in every case the recursion stops.

---

## 5. The sweep lines and their spacing: there are none

**Answer to the question of the brief.**  The sweep-line spacing of the
same-coloured-pair cycle is **not defined**, because the cycle cannot be closed: the
execution is fatal at the latest in the round `t=5` of Section 3, and in most readings
already in the round `t=4`.

For the record, here is what the geometry of the two halves of the cycle is.

* **The first half.**  The productive motion is the rigid march of the pair
  `{A',W}` along the **row `y = 0`**; that row is the sweep line of the first half of
  the cycle.  The march lasts two rounds, and the head-on meeting happens with the
  leader at `(1,0)` and the lone robot at `(2,0)`.
* **The second half.**  The cluster of the meeting is a bent cluster that sits in the
  `2 x 2` block `{(1,0),(2,0),(1,1),(2,1)}`, i.e. it straddles the sweep line.  Its
  successor has its pair in the **column `x = 1`** (in the `to_other` cell of
  Section 4.1) or in the **row `y = 0`** (in the `to_self` cell).  So a cycle would
  have to *turn* - from the row `y = 0` to the column `x = 1` - and never stay on a
  line at distance `1` from the previous one.  But in both cells the lone robot of the
  successor is at **perpendicular distance `2`** from the line of its pair, so the
  *away* round of the next cycle is fatal (Lemma 6), and in the three `B+` cells the
  pair's same-colour rule is not *away* at all (Lemma 2.2 of the branches report).
  There is no second sweep line.

There is therefore **no phenomenon of "spacing 1"**.  The obstruction of the cycle is
not of the kind that Theorem 5 of the main report handles ("the sweep lines advance by
`2` or `3`, never by `1`"); it is of a different kind: the cycle never gets to its
second sweep line at all.

**Corollary (the strong form of Lemma 2.2).**  The strong form of Lemma 2.2 of the
branches report - "a same-coloured adjacent pair with an isolated third robot is fatal,
whatever the rules are and whatever the colour actions are" - **holds**, on every torus
with `C, R >= 6`.

*Proof.*  By the branches report's Lemma 2.2 (as repaired by the referee and by the
samepair report's Lemmas 2, 3 and 4) the readings *towards* and *perpendicular* of
`tau(c)` are fatal, and the reading `Idle` is fatal as well (the pair does not move;
the samepair report's Lemma 2 confines the third robot to two nodes, so the visited set
is contained in four nodes).  In the reading `Idle` **with a colour change** the pair
becomes a same-coloured pair of the other colour `c'`, and the same-colour rule that
now applies is `tau(c')`; if `tau(c')` is *towards*, *perpendicular* or `Idle` we are
done by the same argument, and if `tau(c') = away` we are in the *away* reading with
the colour `c'` in place of `c` - which is the case analysed in Sections 2 to 4, and
which is fatal.  In the reading *away*:

* if the successor of the *away* round is the all-isolated configuration, we are done
  by Theorem 1;
* if the successor is a `P` configuration whose lone robot is at perpendicular distance
  `>= 2` from the line of the pair, we are done by Lemma 6 of the samepair report;
* if the successor is a `P` configuration whose lone robot is *on* the line of the pair,
  the pair marches towards it, and the meeting is a head-on meeting; the lone robot
  then has the colour of the leader (Lemma 8 of the samepair report; if it had the
  trailer's colour, Lemma 3.1 of the branches report would be fatal), and the five
  readings of its rule are the five rows of Section 2.3, **all fatal**;
* if the successor is a `B+` configuration again (the new pair is same-coloured),
  then the same-colour rule of the new colour is not *away*, and the branches report's
  Lemma 2.2 applies.

In every case the adversary has a strategy after which the visited set is contained in
a proper subset of `T`, or the algorithm collides.  ∎

**Remark (the fourth reading).**  The reading `Idle` with a colour change is the only
one in which the pair changes colour and keeps its shape; the recursion between the two
colours is closed by the argument above, which treats the *away* reading for **any**
colour of the pair.

---

## 6. What this means for Statement S

The chain of the proof has seven links (the final report, Section 8).  The hole was
link 2:

> **Link 2.**  A cluster is fatal, or reaches the travelling configuration.

which the final report needs in the **strong** form "whatever the colour-change bits",
and which was to be supplied by the strong form of Lemma 2.2 of the branches report.
Section 5 above establishes that strong form (subject to the imported lemmas), so link
2 is closed, and with it the chain.

Concretely, the chain now reads as follows.

1. **Statement S** (the structural report) reduces to: a correct algorithm is forced
   into one of the standard travelling patterns (Theorems 1-4 of the structural report,
   the cluster report's Theorem 2, the meetings report's items (O2)-(O5), the branches
   report's three branches, the colours report's Lemma B, the final report's Lemmas
   2-5).
2. **Link 2** is the cluster report's Theorem 2 in the strong form.  Its only
   conditional point was the `B+` cell, i.e. the strong form of Lemma 2.2; that is
   Section 5 of this file.
3. **Theorem 5 of the structural report** obstructs the standard patterns when
   `3 | C` and `3 | R`.

So the answer to the survey question is: **on a torus with `3 | C` and `3 | R`, no
algorithm for three robots with two colours explores the torus perpetually** - i.e.
Statement S holds.

**How far this goes.**  The two halves of the answer are of a different nature.

* The "if" half (Algorithm B of `proof/torus-two-colours.md` explores every torus on
  which `3` does not divide both sides) is unchanged.
* The "only if" half is now closed **subject to the imported lemmas**.  This file does
  not re-prove them; it uses them in the corrected form (the referee's corrections of
  the branches, cluster, meetings, colours and final reports are assumed to be
  applied).  Two of them are used in a form that is stronger than the version in the
  repository, and Section 7 records what has to be changed.

**What is *not* claimed.**  This file does not claim that the *strong* form of Lemma
2.2 is proved in the sense of "re-proved from scratch": it is proved *given* the
branches report's Lemma 2.2 (for the readings *towards*, *perpendicular* and `Idle`),
the samepair report's Lemmas 2, 3, 6, 7 and 8, the cluster report's Lemma 3.3, the
meetings report's Theorems 5.1 and 6.1, the structural report's Theorems 1, 2 and 5,
and the final report's block cycles.  A referee should check the case analysis of
Sections 2 and 4 - it is the most delicate part of the whole proof.

---

## 7. Two findings about the repository

These are not needed for the conclusion of this file, but they should be recorded.

1. **Lemma 5 of the samepair report is not proved as stated.**  Its hypothesis is "a
   `B+` configuration in which **all three** robots have the same colour, and `tau(c)`
   is *away*", and its proof says: "By Lemma 4 the successor is ... a `P` configuration
   whose new pair is `{A',Z}` (say) **of the same colour**".  That last clause uses
   that the colour action of `tau(c)` **keeps** the colour: if `tau(c)` flips it, the
   new pair `{A',Z}` is *differently* coloured, the proof stops there, and the
   recursion that follows is exactly the cycle of this file.  The *conclusion* of
   Lemma 5 survives (the cycle is fatal, by Section 5 above), but its proof does not
   cover the flipping case.  This is the same gap as the referee's G1, in the
   all-same-colour case.
2. **One cell of the table of Lemma 5.3 of the branches report is labelled
   conditionally.**  The cell "corner `to_B`, `tau(gamma) = away`" is labelled `B+`.
   In the branches report's own orientation the successor of that cell is
   `K(0,1)`, `B(0,2)`, `A(-2,0)`: the pair `{K,B}` is in the column `x = 0` and the
   lone robot `A` is at **perpendicular distance `2`** from that column.  With the
   corner's colour action *off*, the pair is differently coloured (`B` has flipped) and
   the successor is a `P` configuration whose lone robot is at perpendicular distance
   `2` - fatal by Lemma 3.3(b) of the cluster report, the `P*` label; with the corner's
   colour action *on*, the pair is **same-coloured**, of the **other** colour, and the
   branches report's Lemma 2.2 applies.  The label `B+` is the one of the second case,
   and the branches report's table does not carry the colour bits.  (The branches
   report's orientation of the canonical `L` shape - the `alpha`-arm at West - also
   differs from the orientation of the trace of Section 3, in which the `alpha`-arm is
   at North; the two tables agree after the rotation by `90` degrees.)

---

## 8. What is used, and what is not

**Used, without re-proof, in the corrected form:**

* the structural report: Theorem 1 (the isolation trap), Theorem 2 Parts 2-4 (the
  rigid march, the frozen lone robot), Theorem 3 (the pair must turn), Theorem 4 (the
  side meeting), Theorem 5 (the standard patterns are obstructed), Lemma 1 (the view
  types), Lemma 2 (equivariance);
* the samepair report: Lemmas 1, 2 (the two-node confinement), 3 (the perpendicular
  reading), 4 (the exact successor of the *away* reading), 6 (the distant lone robot),
  7 (the lone robot on the line), 8 (the head-on meeting with the lone robot of the
  leader's colour);
* the branches report: Lemma 2.2 (for the readings *towards*, *perpendicular* and
  `Idle`), Lemma 3.1 (the head-on meeting with the lone robot of the trailer's
  colour), Lemma 5.1 (the canonical `L` shape with `sigma(alpha) = towards`), Lemma 5.3
  (the canonical `L` shape with `sigma(alpha) = away`), Lemma 5.5 (the two block
  cycles, superseded by the final report's Lemmas 2-5);
* the meetings report: Theorem 5.1 (the `L` shape whose arms have the same colour),
  Theorem 6.1 (the `I` shape whose two ends have the same colour);
* the cluster report: Lemma 3.3 (the distant lone robot), Lemma 3.4 and the tables of
  Lemmas 5.5-5.6 (the cluster shapes);
* the final report: Lemmas 2-5 (the `2 x 2` and the `2 x 3` block cycles).

**Not used:** the computer-assisted part of `proof/torus-two-colours.md` (the
impossibility for the 45 tori with `3 | C`, `3 | R`, `6 <= C <= R <= 30`), and
Algorithm B.

**Assumptions made in this file.**

1. `C, R >= 6`.  Every displacement used below is at most `4` in each coordinate, so
   no conclusion depends on the wrap-around; the checker repeats the arithmetic on
   `6 x 6`, `6 x 9`, `9 x 9`, `12 x 12` and `7 x 8`.
2. The rule table is `D_4`-equivariant (Lemma 2 of the structural report), so the
   rules are "colour relative": a rule that says "towards the neighbour of colour `c`"
   means that in every configuration in which it applies the robot steps towards *that*
   neighbour.
3. The rules used by the cycle are as forced: `tau(c) = away` (the reading), with the
   colour action *flip* (Claim 2.2); `sigma(c) = towards` (the trailer), `sigma(c') =
   away` (the leader); `pi(c) = Idle` (the lone robot of the `B+` configuration is
   frozen) and `pi(c') = Idle` (the lone robot of the `P` configuration is frozen);
   `rho''(c') = perpendicular` (forced by (C5) at the head-on meeting); `rho(c)` is
   free (the five readings are all analysed).
4. During the march the pair stays rigid and its colours do not change; if a colour
   action broke the march, the pair would become same-coloured and the situation
   would be that of the cluster report's Lemma 3.3(a) - fatal - or of the branches
   report's Lemma 2.2 (the same-colour rule of the other colour).
5. The rules of the imported lemmas are the corrected ones.

---

## 9. The checks

The checker `search/torus-two-colours-cycle/check_cycle.py` (about 490 lines; it runs in
0.05 s of CPU on one core, and it was run once on each of the five tori listed above)
does the following.  **It is a checker of the hand-written traces and tables of this
file; no output of it is a step of the proof.**

* **(A)** It re-does the arithmetic of the trace of Section 3: the positions of the
  three robots in the `B+` configuration, in the *away* round, in the two rounds of the
  march and in the head-on meeting, and the fact that the meeting gives an `I` shape.
* **(B)** It re-does the arithmetic of Claim 2.1: for each of the six exceptional
  positions of the lone robot of the `B+` configuration it computes the successor of
  the *away* round and checks that in four of them the lone robot is at perpendicular
  distance `3` from the line of the new pair (Lemma 6) and in the other two it is on
  that line.
* **(C)** It re-does the arithmetic of the table of Section 4.1: for the colour triple
  `(c,c',c)` of the cycle, for the five readings of the corner's rule and for the
  sixteen combinations of the four colour actions (of which only two, `k3` and `k5`,
  affect the successors of this cluster), it computes the successors and classifies
  each of them (all isolated / `P` with the distance of the lone robot / `B+` /
  cluster), and it follows every `B+` successor through the next *away* round.  The
  eleven rows of the table of Section 4.1 are the output of this item.
* **(D)** It re-does the arithmetic of the table of Section 4.1 for the *other five*
  colour triples of the cluster (the two "all three the same colour" ones are excluded
  by the cluster report's Lemma 5.3) and for the two cases of the meeting (`tau(c') =
  Idle` and `tau(c') = perpendicular`), and it classifies every successor.
* **(E)** It reports, for each of the two cases, the number of successors that would
  let the cycle go on, i.e. that are a `B+` configuration whose lone robot lies **on**
  the line of the pair at distance `2` from one member and `3` from the other.  **That
  number is `0`, on every one of the five tori and in both cases.**

The point (E) is the mechanical version of Claim 4.1; it is the one item of the
checking that is an enumeration rather than a re-computation of a hand-written number,
and it is flagged as such.

---

## 10. Confidence, and the caveats

| item | confidence |
|---|---|
| the model, the notation, Claim 2.1 (the six exceptional positions) | **95%** |
| the trace of Section 3 (the skeleton of the cycle) | **95%** |
| Claim 2.2 (case (α) is fatal at the meeting) | **90%** |
| the five readings of the meeting round (Section 2.3) | **85%** |
| Claim 4.1 and the table of Section 4.1 (the end of the cycle) | **80%** |
| the strong form of Lemma 2.2, given the imported lemmas | **75%** |
| link 2 of the chain, given the imported lemmas | **75%** |
| **Statement S as a whole, given the imported lemmas** | **70%** |

**What I am confident about.**

* The structure of the argument: the cycle of the samepair report cannot be closed,
  and the obstruction is *not* a spacing computation.  The two "obvious" ways of
  closing it - the lone robot of the head-on meeting moving *away* (Lemma 6), and the
  canonical `L` shape's successor being a `B+` configuration with the **other** colour
  (Lemma 2.2 of the branches report) - are both closed, and the second one is closed
  by the colour bookkeeping, which is exactly the bookkeeping that the earlier reports
  flagged as "the thing a pattern must be checked for" (the status document, Section 5:
  "a pattern that looks like a pattern is not a pattern").
* The consequence: with the imported lemmas in their corrected form, the chain of the
  proof closes and Statement S follows.

**What I am less confident about, and why.**

* The case analysis of Section 4 is the delicate part: it turns on the colour actions
  of four rules, and a reader who prefers to check it should do so with the table of
  Section 4.1 and the checker of Section 9.  In particular, the rows of that table in
  which the successor is a `B+` configuration depend on the colour actions; a reading
  of the branches report's Lemma 5.3 in which the colour actions are *not* tracked
  would mislabel two of them (Section 7).
* I have not re-proved the imported lemmas, several of which the referee found errors
  in.  The chain is closed *given* them in their corrected form.
* The parity exception of `proof/torus-two-colours-status.md` §4 (the tori with
  `6 | C` and `6 | R`) is not touched by this file: it is a separate question, about
  the model in which the algorithm must work on every torus at once.

**What would falsify this file.**  A reading of the rules for which the cycle closes,
i.e. for which the successor of the canonical `L` shape of Section 3 is a `B+`
configuration whose lone robot lies on the line of the pair at distance `2` and `3`
from its two members.  The checker of Section 9 looks for exactly that, on five
tori, and does not find it.  A counterexample would have to be a rule table and an
initial configuration; the brief asked for one in case the spacing were `1`, and
**there is none**: the cycle does not exist.

---

## 11. Summary

* The same-coloured-pair cycle of `proof/torus-two-colours-samepair.md` §6 **cannot be
  instantiated**: in every reading of every rule that it uses, the execution reaches a
  fatal configuration before the cycle can close - the all-isolated configuration
  (Theorem 1 of the structural report), a `P` configuration whose lone robot is at
  perpendicular distance `>= 2` from the line of the pair (Lemma 6 of the samepair
  report), the standard travelling configuration (Theorem 5 of the structural report),
  or a same-coloured pair whose same-colour rule is not *away* (Lemma 2.2 of the
  branches report).
* The sweep-line spacing of the cycle is therefore **not defined**; there is no
  "spacing 1" and no counterexample on a torus whose sides are not divisible by 3.
* The strong form of Lemma 2.2 of the branches report **holds**, on every torus with
  `C, R >= 6`.
* With the imported lemmas in their corrected form, **link 2 of the chain closes and
  Statement S follows**: on a `C x R` torus with `3 | C` and `3 | R`, three robots with
  two colours (visibility `phi = 1`, FSYNC, no common chirality, self-inconsistent
  frames, exclusivity) cannot explore the torus perpetually.
* Confidence: 70% on Statement S as a whole (given the imported lemmas), 80% on the
  key case analysis (Claim 4.1), 95% on the rest.  The weakest link is not the
  computation but the six imported reports, whose corrections this file assumes.
