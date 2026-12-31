# The same-coloured adjacent pair: the local analysis, the repair of the two false steps, and the exact residual

Companion file to `proof/torus-two-colours-structural.md` (the main report),
`proof/torus-two-colours-branches.md` (which contains **Lemma 2.2**, the lemma under
discussion) and `proof/torus-two-colours-branches-review.md` (the referee's report on it).
It does **not** modify any of those files.

**The claim under discussion (Lemma 2.2 of the branches report, strong form).**

> Let a configuration consist of an adjacent pair `{A,B}` of the **same** colour `c` and a
> third robot `Z` adjacent to neither of them. Then the algorithm does not solve PTE,
> whatever the rules are and whatever the colour actions are.

**Verdict of this file.**  The strong form is **not** a local lemma, and this file does not
claim to have proved it.  What it does is:

* the **local analysis** of the lemma is re-proved from scratch, and the referee's two false
  steps are repaired (the "away" bullet and the "`Idle`" bullet; the "perpendicular" bullet
  is repaired as well);
* the analysis reduces the lemma to **one** remaining object - the *same-coloured-pair
  cycle* of Section 6 - and states exactly what has to be shown about it (the sweep-line
  spacing);
* the strongest statement that follows from this file alone is **Theorem A** of Section 7.

So the hole in the chain is not closed by this file; it is **localised**, and the remaining
computation is named.

**What this file does.**

* It **re-proves the local part** of the lemma from scratch, and in doing so it repairs the
  two false steps the referee found in the published proof (his Section 3.1, items (a) and
  (b)).  The repairs are:
  * the "away" reading does **not** produce the all-isolated configuration in general; the
    exact successor is computed (Lemma 4), and the exceptional successors are analysed
    (Lemma 5);
  * the "`Idle`" reading cannot be discharged by "move `Z` East"; the third robot is
    confined to a **two-node set**, which keeps it non-adjacent to the pair for ever and
    therefore keeps the pair's rule unchanged (Lemma 2).
  * the "perpendicular" reading is likewise not automatic; the adversary has to pick the
    right side, and the two "bad sets" argument that does it is given (Lemma 3).
* It proves two further lemmas that the local analysis needs and that the repository did
  not have in a usable form: the **distant lone robot** (Lemma 6) and the **head-on
  meeting with the lone robot of the leader's colour** (Lemma 8).
* It then states **exactly what is left**: the strong form of Lemma 2.2 is *not* a local
  lemma.  After the local analysis, one specific cycle remains open, and it is a cycle
  that the existing reports do not cover (Section 6).  The strongest statement this file
  proves is Theorem A of Section 7; the replacement for the strong form is stated there.

**A word on the confidence.** The referee of the branches report wrote that the *conclusion*
of Lemma 2.2 is "very likely right" but that the proof "does not establish it".  This file
does not claim to have established it either.  What it does claim is stated precisely in
Section 7, with the residual named exactly.

**No search was run.** The only computation is the checker
`search/torus-two-colours-samepair/check_samepair.py`, which re-does the arithmetic of the
hand-written traces and of the hand-written case analysis of this file (Section 8).  No
output of that script is a step of any proof.

---

## 1. The model

Fix `C, R >= 6` (in the setting of Statement S of the main report, `3 | C` and `3 | R`, so
`C, R >= 6`).  The torus is `T = Z_C x Z_R`; write `v(i,j)` for the node in column `i` and
row `j` (indices mod `C` and mod `R`).  The four *directions* are `E = (1,0)`,
`N = (0,1)`, `W = (-1,0)`, `S = (0,-1)`.  The graph distance on `T` is
`d(p,q) = min(|dx|, C-|dx|) + min(|dy|, R-|dy|)`, with `dx`, `dy` the coordinate differences;
two nodes are *adjacent* iff their distance is `1`.

**Robots.**  There are exactly three robots.  Each carries a light of colour in `{1,2}`.  A
*configuration* is a set of three pairs `(p, c)` with distinct nodes `p`; the colour `c` is
the colour of the robot at `p`.  *Exclusivity*: no two robots may occupy the same node (a
**collision**) and no two robots may traverse the same edge in opposite directions in the
same round (a **swap**); a round that violates either rule is **illegal**.

**Rounds (FSYNC).**  In each round, simultaneously for all three robots:

1. *Look.*  A robot at `p` sees the **view** `v(p)`: the five nodes `p, p+E, p+N, p+W, p+S`,
   each labelled with the colour of the robot standing there, or with `0` ("empty") if
   nobody stands there.  The robot also sees its own colour.  There are no towers and no
   obstructions.
2. *Compute.*  The robot outputs a pair `(d, c')` where `d` is one of `{E,N,W,S,Idle}` (a
   direction or "stay") and `c'` is its new colour.  The rule is a *transition function*
   `T : Views -> {Idle,E,N,W,S} x {1,2}`; the same table is used by all robots, and a
   robot's decision depends on its view only.  **The colour action is part of the table
   entry**: the rule for a given view carries both the move and the new colour.
3. *Move.*  The robot moves one step in the direction `d` (or stays if `d = Idle`), and its
   light becomes `c'`.

**Orientation (no chirality, self-inconsistent).**  The view a robot *perceives* is
`f(v(p))` for an element `f` of the dihedral group `D_4` (4 rotations, 4 reflections) of
the square, centred at the robot.  The adversary picks `f` **independently for each robot in
each round** ("self-inconsistent").  The robot computes `d = T(f(v(p)))` and the **global**
move is `f^{-1}(d)`.

**Equivariance.**  As in the main report (its Lemma 2) we may assume that the rule table is
`D_4`-equivariant, i.e. defined on one representative of each `D_4`-orbit of views and
extended by the group action.  Then for a global view `v` with stabiliser `Stab(v)`, the set
of global moves the adversary can force is the `Stab(v)`-orbit of the prescribed move: the
move is **forced** if `Stab(v)` is trivial, and otherwise the adversary has a genuine
choice.  The choices of two different robots are **independent** (the frames are chosen per
robot per round).

**Initial configurations.**  As in the main report, every configuration reachable from an
initial configuration is a legal initial configuration, so an impossibility proof may start
from any reachable configuration.

**PTE (perpetual torus exploration).**  `A` solves PTE on `T` if in **every** execution of
`A` on `T`, every node of `T` is occupied infinitely often.  To show that `A` does *not*
solve PTE it suffices to exhibit **one** execution in which some node is occupied only
finitely often, i.e. in which the visited set is contained in a proper subset of `T`.

---

## 2. The view types, and the notation for the rules

**Lemma 2.1 (the seven view types).**  Let a robot have global view `v` and own colour `c`.
There are exactly the following cases; in each case the adversary's freedom is as stated.
(This is Lemma 1 of the main report, with the possibility `Idle` added.)

| # | occupied neighbours | their colours | `|Stab(v)|` | the rule may prescribe | the global moves the adversary can force |
|---|---|---|---|---|---|
| V0 | none | - | 8 | `Idle`, or a direction | `Idle`, or **any** of the four directions |
| V1 | one, in direction `d` | any | 2 | `Idle`, *towards* `d`, *away from* `d`, *perpendicular* to `d` | `Idle`; *towards* (forced); *away* (forced); *perpendicular* (the adversary picks which of the two) |
| V2p-diff | two, at a right angle | **different** | 1 | `Idle`, or one of the four directions | `Idle`, or one of the four, **all forced** |
| V2p-eq | two, at a right angle | **equal** | 2 | `Idle`, *towards one of them*, *away from both* | `Idle`; *towards one of the two*; *away from both* (the adversary picks which) |
| V2o-diff | two, opposite | **different** | 2 | `Idle`, *towards* the colour-1 one, *towards* the colour-2 one, *perpendicular* | `Idle`; the two along-line moves (forced, one each); *perpendicular* (the adversary picks the side) |
| V2o-eq | two, opposite | **equal** | 4 | `Idle`, or a direction | `Idle`; **any** of the four directions |

For `c in {1,2}` we name the rules as in the meetings report:

* `sigma(c)`: the rule for the view "own colour `c`, exactly one neighbour, of the **other**
  colour"; it is one of `Idle`, *towards*, *away*, *perpendicular*;
* `tau(c)`: the rule for the view "own colour `c`, exactly one neighbour, of the **same**
  colour"; same five possibilities;
* `pi(c)`: the rule for the view "own colour `c`, no occupied neighbour";
* `rho(c)`, `rho'(c)`, `rho''(c)`, `rho'''(c)`: the rules for the views "two neighbours at a
  right angle of different colours", "two neighbours at a right angle of the same colour",
  "two opposite neighbours of different colours", "two opposite neighbours of the same
  colour".

Two remarks that are used constantly.

* **(R1) The rules are colour-relative.**  A rule that says "towards the neighbour of
  colour `c`" means that, in every configuration in which the rule applies, the robot steps
  towards *that* neighbour.
* **(R2) A robot's rule is determined by its own colour and by the colours of its
  neighbours, not by its role.**  In particular, if a robot of colour `c` sees one neighbour
  of the other colour, it applies `sigma(c)`, whatever role it plays.

**Terminology used below.**  A configuration is a **`B+` configuration** if it consists of an
adjacent pair of the **same** colour and a third robot adjacent to neither.  It is a
**`P` configuration** if the adjacent pair has two **different** colours and the third robot
is adjacent to neither (the terminology of the branches report).  The *line* of a pair is
the row or column that contains it; the third robot is *on* the line if it lies in that row
or column, and at *perpendicular distance 1* if it lies in a neighbouring row or column.
The two members of a pair are the **trailer** (the one whose `sigma`-rule is *towards*) and
the **leader** (the one whose `sigma`-rule is *away*); the roles are determined by the
colours, not by the positions.

---

## 3. The local analysis

Throughout this section the configuration is a `B+` configuration, and by a symmetry of the
square and of the torus we put

> `A = (0,0)`  (colour `c`),  `B = (1,0)`  (colour `c`),  `Z` at a node adjacent to neither.

Write `F = N[A] u N[B]` for the closed neighbourhood of the pair: `Z` is **admissible**
iff `Z` is not in `F`.  The eight nodes of `F` are
`{(0,0), (1,0), (-1,0), (2,0), (0,1), (0,-1), (1,1), (1,-1)}` (all distinct because
`C, R >= 6`).

### 3.1 Lemma 1 (the two robots of the pair move by the same rule)

> **Lemma 1.**  In a `B+` configuration the two robots of the pair have the same view type
> ("own colour `c`, one neighbour of colour `c`").  Hence they apply the same rule `tau(c)`
> **and the same colour action**: they move in the same *shape* (both *towards* the partner,
> both *away* from it, both *perpendicular*, or both stay), and they change colour together
> or not at all.  In particular the pair **stays same-coloured** as long as it stays
> adjacent with an unchanged view.

*Proof.*  `A` sees exactly one neighbour, `B`, of colour `c`; `B` sees exactly one
neighbour, `A`, of colour `c`.  Both views are of type V1 with a same-colour neighbour, and
by `D_4`-equivariance the two views lie in the same orbit, so the same table entry applies
to both - including its colour action. ∎

### 3.2 Lemma 2 (the third robot can be confined to two nodes)

This is the repair of the referee's second counter-example (his gap **G2**).

> **Lemma 2.**  Let `A = (0,0)`, `B = (1,0)` be two robots that stay adjacent and keep their
> views, and let `Z` be a third robot, adjacent to neither, in a node `Z0`.  Then the
> adversary has a strategy that keeps `Z` inside the two-node set `{Z0, Z1}`, where `Z1` is
> an admissible neighbour of `Z0`, and therefore keeps `Z` adjacent to neither `A` nor `B`
> for ever.
>
> Moreover such an admissible neighbour `Z1` always exists.

*Proof.*  *Existence.*  Let `Z0` be admissible.  The four neighbours of `Z0` are pairwise at
distance `2` (as `C, R >= 6`).  If all four were in `F`, they would be a 4-subset of `F`
pairwise at distance `2`.  The only such 4-subsets of `F` are the four neighbours of `A`
(i.e. `{(1,0), (0,1), (0,-1), (-1,0)}`) and the four neighbours of `B`
(i.e. `{(0,0), (2,0), (1,1), (1,-1)}`); both have `A` resp. `B` as their centre, and their
centres are not admissible.  So some neighbour `Z1` of `Z0` is admissible.  (The arithmetic is
checked by the script of Section 8, item (B).)

*The strategy.*  In each round, `Z`'s view is the empty view (it is adjacent to nobody), so
the rule that applies to it is `pi(c_Z)` for its current colour `c_Z`.  That rule prescribes
either `Idle` (then `Z` does not move) or a direction, and in the latter case the adversary
may realise **any** of the four directions (Lemma 2.1, case V0).  The adversary always
realises the direction that takes `Z` to the *other* node of `{Z0, Z1}`; if the rule
prescribes `Idle`, `Z` stays where it is.  (If the colour action of `pi(c_Z)` changes
`Z`'s colour, the rule for the new colour applies in the next round, and the same argument
applies: the rule either prescribes `Idle`, or the adversary again moves `Z` inside
`{Z0, Z1}`.)  Hence `Z` stays in `{Z0, Z1}`, and since both nodes are admissible, `Z` never
becomes adjacent to `A` or `B`. ∎

**Remark (why "move `Z` East" is wrong).**  The referee's counter-example is on the `6 x 6`
torus: the pair at `(0,0), (1,0)` and `Z` at `(5,1)`, which is admissible (its distances to
`A` and `B` are `2` and `3`).  One East step puts `Z` at `(0,1)`, which **is** adjacent to
`A`; from that moment the two robots of the pair no longer have the same view, and the
whole "`Idle`" bullet of the published proof collapses.  Lemma 2 replaces the prescription
"move `Z` East" by "move `Z` to an admissible neighbour, and back and forth between the two
nodes", which never changes the pair's view.  Note that the confinement is to **two nodes**,
not to a row: this is stronger than the referee's repair ("move `Z` perpendicularly away
from the pair's line"), and it does not need the finiteness argument about laps, because the
two-node set is by definition never entered by `Z`.

### 3.3 Lemma 3 (the perpendicular reading)

This is the repair of the refereer's point (c) on the "perpendicular" bullet.

> **Lemma 3.**  Suppose the rule `tau(c)` of a `B+` configuration is *perpendicular*.  Then
> the adversary has a choice of frames in that round after which the three robots are
> pairwise non-adjacent (the **all-isolated configuration**), and therefore the algorithm
> does not solve PTE (Theorem 1 of the main report).

*Proof.*  `A` may move to `(0,1)` or `(0,-1)` and `B` to `(1,1)` or `(1,-1)`, and the two
choices are independent (the frames are chosen per robot).  The two *diverging* combinations
are

> option 1: `A' = (0,1)`,  `B' = (1,-1)`;      option 2: `A' = (0,-1)`, `B' = (1,1)`,

and in either of them the two robots end at distance `3` from each other.

Let `Bad_i` be the set of positions that are adjacent to (or equal to) one of the two
successors of option `i`, i.e. `Bad_1 = N[(0,1)] u N[(1,-1)]` and
`Bad_2 = N[(0,-1)] u N[(1,1)]`.  A direct computation gives

> `Bad_1 n Bad_2 = {(0,0), (1,0), (0,1), (0,-1), (1,1), (1,-1)}  subset of  F`,

so an **admissible** position is bad for at most one of the two options.

The third robot `Z` moves in this round if and only if `pi(c_Z)` prescribes a move; in that
case the adversary chooses its direction.  By Lemma 2's existence part, the adversary can
choose the direction so that `Z`'s new position `Z'` is admissible.  Since `Z'` is
admissible, `Z'` is bad for at most one of the two options, and the adversary takes the
other one.  The successor is then the all-isolated configuration: `A'` and `B'` are at
distance `3`, `Z'` is at distance `>= 2` from each of them, and `Z'` is different from both
(because `A'`, `B'` lie in `F`). ∎

(The arithmetic - the inclusion `Bad_1 n Bad_2  subset of  F` and the list of the six
elements - is checked by the script of Section 8, item (A).)

### 3.4 Lemma 4 (the away reading: what the successor really is)

This is the repair of the referee's first counter-example (his gap **G1**).

> **Lemma 4.**  Suppose the rule `tau(c)` of a `B+` configuration is *away*.  Then the pair
> moves to `A' = (-1,0)` and `B' = (2,0)` (distance `3`), and the successor is one of:
>
> 1. the **all-isolated configuration** (fatal by Theorem 1 of the main report); or
> 2. a **`P` configuration** in which the new pair is `{A', Z}` resp. `{B', Z}`, the lone
>    robot is the other member of the old pair, the lone robot is at distance `>= 2` from
>    both members of the new pair (it is admissible), and at distance `3` from the member of
>    the new pair that it is **not** adjacent to.  (The distance to the member it is
>    adjacent to is `4` except on the 6- and 7-column tori, where the wrap-around makes it
>    `2` or `3`; this is the only place where the small tori matter, and it does not affect
>    the conclusions.)
>
> The exceptional positions of `Z` - those for which case 2 occurs and the third robot does
> not move - are exactly six:
>
> `Z in {(-2,0), (-1,1), (-1,-1), (3,0), (2,1), (2,-1)}`.

*Proof.*  The move of each robot is forced (Lemma 2.1, case V1: the move *away* from the
neighbour is one of the two forced moves), so `A' = (-1,0)` and `B' = (2,0)`, at distance `3`.

The successor is the all-isolated configuration unless `Z` (which does not move, if
`pi(c_Z) = Idle`, or moves, if `pi(c_Z)` prescribes a move) ends up adjacent to `A'` or to
`B'`.  Now `Z` is adjacent to at most one of them (they are at distance `3` from each
other), and the positions that are adjacent to `A' = (-1,0)` but admissible are exactly
`{(-2,0), (-1,1), (-1,-1)}`, while those adjacent to `B' = (2,0)` but admissible are exactly
`{(3,0), (2,1), (2,-1)}`.  If `pi(c_Z)` prescribes a move, the adversary chooses the
direction: from each of these six positions there is a neighbour that is admissible and
adjacent to neither `A'` nor `B'` (for instance from `(-2,0)` the node `(-3,0)`), so case 1
can be enforced.  Hence case 2 can occur only when `pi(c_Z) = Idle` and `Z` is one of the
six positions above; in that case the new pair is `{A', Z}` resp. `{B', Z}` and the lone
robot is the other member of the old pair, at distance `3` from the member of the new pair
that it is not adjacent to, and at distance `>= 2` from the other one. ∎

**Remark (this is exactly the referee's counter-example).**  His example is `A = (0,0)`,
`B = (1,0)`, `Z = (-2,0)` with `tau(c) = away`.  Then `A' = (-1,0)`, `B' = (2,0)` and `Z` is
now **adjacent to `A'`**, so the successor is the `P` configuration `{A', Z}` with the lone
robot `B'` isolated on the line - not the all-isolated configuration.  The published proof
was wrong at this point; Lemma 4 states the truth, and Lemma 5 (next) and Section 5 handle
the successor.

### 3.5 Lemma 5 (the all-same-colour successor)

> **Lemma 5.**  Suppose the configuration is a `B+` configuration in which **all three**
> robots have the same colour, and `tau(c)` is *away*.  Then the successor of the successor
> is the all-isolated configuration, and the algorithm does not solve PTE.
>
> (Correction, found in `proof/torus-two-colours-cycle.md`.)  The proof below uses that
> `tau(c)` **keeps** the colour.  If the colour action of `tau(c)` flips the colour, the
> new pair is *differently* coloured and the proof stops.  The conclusion of the lemma
> survives in that reading as well, but by a different argument: the differently coloured
> pair is the travelling pair of Theorem 2 of the main report, and the cycle report shows
> that the corresponding configuration is fatal.  So the lemma as stated holds for the
> "keeps the colour" reading, and the flipping reading is covered by
> `proof/torus-two-colours-cycle.md`.

*Proof.*  By Lemma 4 the successor is either the all-isolated configuration (done) or a `P`
configuration whose new pair is `{A', Z}` (say) of the same colour and whose lone robot is
`B'`.  In the latter case the new pair applies `tau(c) = away` again in the next round and
separates; the six possible positions give, for the pair `{A', Z}` at `(-1,0), (-2,0)`,
`(-1,1)` resp. `(-1,-1)`, the two new positions

> `(-3,0)` and `(0,0)`;  `(-1,2)` and `(-1,-1)`;  `(-1,1)` and `(-1,-2)`,

and in each case the three robots are pairwise at distance `>= 2`, provided the lone robot
`B'` does not move into adjacency; the adversary chooses its move accordingly (from
`B' = (2,0)` the nodes `(2,1)` and `(2,-1)` are at distance `>= 2` from the two new
positions, and `(2,0)` itself is admissible when `pi(c) = Idle`).  Hence the successor of
the successor is the all-isolated configuration. ∎

(The arithmetic is checked by the script of Section 8, item (D).)

### 3.6 Summary of the readings of `tau(c)`

| reading of `tau(c)` | what the adversary does | outcome |
|---|---|---|
| *towards* | nothing to choose: both robots move into each other's nodes | an illegal **swap**: the algorithm is incorrect |
| *perpendicular* | Lemma 3: choose the diverging side, and move `Z` to an admissible node | the **all-isolated configuration**: fatal by Theorem 1 |
| `Idle` (with or without a colour change) | Lemma 2: confine `Z` to two nodes; the pair never moves | the visited set is contained in **four nodes**: fatal |
| *away* | Lemma 4: the pair separates to distance `3` | either the **all-isolated configuration** (fatal), or a `P` configuration whose lone robot is on the line of the pair (Sections 5 and 6) |

The first three rows dispose of the whole lemma except for one reading.  The fourth row is
where the published proof went wrong, and it is the subject of Sections 5 and 6.

---

## 4. The distant lone robot

The successors produced by Lemma 4 are `P` configurations whose lone robot is far from the
pair.  The following lemma disposes of the ones in which the lone robot is *off* the line;
it is the cluster report's Lemma 3.3(b), re-proved here because the referee found false
steps in the cluster report's version ("the three robots become pairwise non-adjacent" is
not automatic in that lemma).

> **Lemma 6 (the distant lone robot).**  Let a configuration consist of an adjacent pair
> `{K,L}` of **different** colours and a third robot `Z` adjacent to neither, at
> **perpendicular distance `>= 2`** from the line of the pair.  Then the algorithm does not
> solve PTE.

*Proof.*  Put `K = (0,0)`, `L = (1,0)`; the line of the pair is the row `y = 0`; by a
reflection we may assume that `Z` is in a row `y` with `y` cyclically at distance `>= 2`
from row `0` (so `y` is in `{2, ..., R-2}`).  The rule of `Z` is `pi(c_Z)`: it prescribes
`Idle` or a direction, and in the latter case the adversary may realise any of the four
directions.  The adversary always moves `Z` **along its row** (or lets it stay), so `Z`
keeps its row and keeps its distance `>= 2` from the line.

We examine the `4 x 4 = 16` readings of `(sigma(c_K), sigma(c_L))`.

* `(towards, towards)`: `K` and `L` exchange their nodes: an illegal **swap**.
* `(towards, Idle)` and `(Idle, towards)`: the robot that moves *towards* enters the node
  of the robot that stays: an illegal **collision**.
* `(Idle, Idle)`: the pair never moves and `Z` never becomes adjacent to it (Lemma 2), so
  the visited set is contained in four nodes: fatal.
* `(away, away)`: `K' = (-1,0)`, `L' = (2,0)`; `Z` is in a row at distance `>= 2` from
  row `0`; the three are pairwise at distance `>= 2`: the **all-isolated configuration**:
  fatal by Theorem 1.
* `(away, Idle)` and `(Idle, away)`: `K' = (-1,0)`, `L' = (1,0)` (resp. `K' = (0,0)`,
  `L' = (2,0)`): again pairwise at distance `>= 2`: fatal by Theorem 1.
* `(away, perpendicular)`: `K' = (-1,0)` and `L'` is chosen by the adversary to be
  `(1,-1)` (the side *away* from `Z`); `Z` is in a row at distance `>= 2` from row `0`, so
  it is at distance `>= 2` from `K'` and `>= 3` from `L'`: the all-isolated configuration.
  (`(perpendicular, away)` is symmetric: `K' = (0,-1)`, `L' = (2,0)`.)
* `(perpendicular, Idle)` and `(Idle, perpendicular)`: likewise the all-isolated
  configuration (`K' = (0,-1)`, `L' = (1,0)`, resp. `K' = (0,0)`, `L' = (1,-1)`).
* `(perpendicular, perpendicular)`: the adversary chooses one of the two diverging
  combinations, `{(0,1), (1,-1)}` or `{(0,-1), (1,1)}`.  The two corresponding "bad sets"
  are those of Lemma 3, and their intersection is contained in the six nodes
  `{(0,0), (1,0), (0,1), (0,-1), (1,1), (1,-1)}`, all of which are in rows `0`, `1` or
  `-1`; but `Z` is in a row at distance `>= 2` from row `0`, so `Z` is in neither bad set
  and one of the two options is good for it.  (If `pi(c_Z)` prescribes a move, `Z` moves
  along its row, to a node that is still in a row at distance `>= 2` from row `0` and
  therefore, by the same argument, bad for at most one of the two options; the adversary
  takes the other.)  The successor is the all-isolated configuration: fatal by Theorem 1.
* `(towards, away)` and `(away, towards)`: the pair **marches rigidly** along the row
  `y = 0`: the trailer moves into the leader's node and the leader one step beyond; the
  roles are determined by the colours, so the direction is fixed and the march continues
  for ever.  `Z` stays in its row (the adversary moves it along the row), so it is never
  adjacent to the pair and never meets it.  The visited set is contained in the row of the
  pair together with the row of `Z`: a proper subset of `T`: fatal.
* `(towards, perpendicular)` and `(perpendicular, towards)`: the **staircase**: the pair
  turns by `90` degrees in every round.  The adversary chooses the perpendicular directions
  so that the pair oscillates in the `2 x 2` block `{(0,0), (1,0), (1,-1), (0,-1)}`, i.e.
  on the side of the line *away* from `Z`:
>
> ```
> t=0   K = (0,0)    L = (1,0)
> t=1   K = (1,0)    L = (1,-1)     (the leader steps South)
> t=2   K = (1,-1)   L = (0,-1)     (the leader steps West)
> t=3   K = (0,-1)   L = (0,0)      (the leader steps North)
> t=4   K = (0,0)    L = (1,0)      (the leader steps East)
> ```
>
> The two robots never leave the block, the block is at distance `>= 2` from `Z`'s row, so
> `Z` is never adjacent to the pair and the oscillation continues for ever; the visited set
> is contained in the block together with `Z`'s row: a proper subset of `T`: fatal.

In every reading the algorithm is refuted. ∎

(The four-round staircase cycle is checked by the script of Section 8, item (F).)

---

## 5. The lone robot on the line, and the head-on meeting

The only `P` configuration that Lemma 4 can produce and that Lemma 6 does not dispose of is
the one in which the lone robot is **on** the line of the pair.  Two lemmas handle it.

> **Lemma 7 (the lone robot on the line).**  Let a configuration consist of an adjacent pair
> `{K,L}` of **different** colours and a third robot `Z` adjacent to neither, **on** the
> line of the pair and at distance `>= 2` from both.  Then either the algorithm does not
> solve PTE, or the pair meets `Z` in a head-on meeting in which `Z` has the **leader's**
> colour.

*Proof.*  The pair's rules are `(towards, away)` or `(away, towards)`, or one of the other
readings, which are fatal as in Lemma 6 (swap, collision, the all-isolated configuration,
the staircase).  Assume the rigid march: the trailer moves into the leader's vacated node
and the leader one step beyond; the roles are fixed by the colours, and the direction is
fixed.

* If the pair marches **away** from `Z`, then `Z` is never met.  If `pi(c_Z)` prescribes a
  move, the adversary moves `Z` in the same direction as the pair, so the distance stays
  constant; if `pi(c_Z) = Idle`, `Z` is frozen.  Either way the pair marches for ever along
  the line and the visited set is contained in that line: fatal.
* If the pair marches **towards** `Z`, the adversary moves `Z` away from the pair in every
  round in which the rule for `Z`'s current colour prescribes a move; the distance then
  grows, the pair never meets `Z`, and the visited set is contained in the line: fatal.
  The only remaining case is that `Z` is frozen (the rule `pi(c_Z) = Idle` holds for the
  colour of `Z` throughout, or `Z`'s colour changes into one whose rule is `Idle`), and
  then the pair catches up with `Z` and meets it **head-on**: the leader stands at `(1,0)`,
  the trailer at `(0,0)` and `Z` at `(2,0)`. ∎

Note that the last case is the only way out of this lemma, and it is exactly the case
that the structural report's Theorem 2, Part 4 ("the lone robot is frozen") is about.  (The
proof above re-derives Part 4 in the one configuration that is needed here; Part 4 of the
main report is not used, so that no circularity is introduced - see Section 9.)

> **Lemma 8 (the head-on meeting with the lone robot of the leader's colour).**  Suppose the
> three robots stand on three consecutive nodes of a row, the trailer `T` (colour `c_T`) at
> `(0,0)`, the leader `L` (colour `c_L`) at `(1,0)` and the lone robot `Z` (colour `c_Z`) at
> `(2,0)`.  Then:
>
> * if `c_Z = c_T` (the lone robot has the **trailer's** colour), the meeting is fatal in
>   every reading of the rules (Lemma 3.1 of the branches report, which the referee
>   recomputed and verified);
> * if `c_Z = c_L` (the lone robot has the **leader's** colour), then the outcome is one of
>   the following five:
>
>   | reading of `tau(c_L)` (the rule of the lone robot) | the outcome |
>   |---|---|
>   | *towards* | `Z` moves West into `(1,0)`, where the trailer is moving: a **collision** |
>   | *away* | `Z` moves East to `(3,0)`; the successor is a `P` configuration whose lone robot is at perpendicular distance `2` from the line of the pair: fatal by Lemma 6 |
>   | `Idle` (colour kept) | the successor is an `L` shape (corner `T` at `(1,0)`, arms `L` at `(1,1)` and `Z` at `(2,0)`) **whose two arms have the same colour**: fatal by Theorem 5.1 of the meetings report |
>   | `Idle` (colour changed) | the successor is an `L` shape (corner `T` at `(1,0)`, arms `L` at `(1,1)` and `Z` at `(2,0)`) with the corner and one arm of the same colour, i.e. the `L` shape **with the arms of different colours**: Theorem 5.2 of the meetings report, whose "continue" cells are closed by the branches report's Lemmas 5.1-5.3 |
>   | *perpendicular* | the adversary chooses: `Z -> (2,1)` gives the `L` shape with the arms of different colours (corner `L`), `Z -> (2,-1)` gives a `P` configuration whose lone robot is at perpendicular distance `1` from the line of the pair, i.e. the standard travelling configuration; both are disposed of by the imported analyses |

*Proof.*  The leader `L` sees the trailer `T` (colour `c_T`) at West and `Z` (colour
`c_Z = c_L`) at East: two **opposite** neighbours of **different** colours, so by Lemma 2.1
(V2o-diff) its move is forced to be perpendicular (the two along-line moves are illegal:
East is a collision with `Z`, West a swap with `T`); the side is the adversary's.  The
trailer `T` sees the leader (colour `c_L`) at East and applies `sigma(c_T) = towards`, so
it moves East into `(1,0)`.  The lone robot `Z` sees the leader `L`, **of its own colour**,
at West: it applies `tau(c_L)`.  The five rows of the table are the five readings of
`tau(c_L)`, and the successors are as computed. ∎

**Remark.**  The table is the place where the "strong form" of Lemma 2.2 bites: the lone
robot's behaviour at the head-on meeting is governed by the **same-colour** rule, i.e. by
`tau` - the very rule that Lemma 2.2 is about.  This is why the lemma cannot be settled by
a local argument.

---

## 6. The residual: the same-coloured-pair cycle

Collecting the lemmas, the following is proved.

> **Proposition (the shape of the proof so far).**  Let a configuration be a `B+`
> configuration (an adjacent pair of the same colour, and a third robot adjacent to
> neither).  Then in at most two rounds the adversary either
>
> 1. forces an illegal round (a swap or a collision); or
> 2. reaches the all-isolated configuration (fatal by Theorem 1 of the main report); or
> 3. confines the visited set to a proper subset of the torus (four nodes, one row, two
>    rows, or a `2 x 2` block); or
> 4. reaches a `P` configuration whose lone robot lies **on the line** of the pair, at
>    distance `>= 2` from both its members and `3` from the far one (Lemma 4, case 2); or
> 5. reaches an `L` shape (a cluster configuration).

Items 1-3 are fatal.  Item 4 is fatal by Lemmas 6 and 7 unless the pair meets the lone robot
head-on with the lone robot of the leader's colour, in which case Lemma 8 applies.  Item 5
is a cluster configuration, and the cluster report's Theorem 2 sends it (in at most four
rounds) either to a fatal configuration or to the travelling configuration.

**The residual.**  Two things are *not* settled by the lemmas above.

* **(R1) The `L` shapes of Lemma 8 (the third, fourth and fifth rows of its table).**  Their
  analysis is the `L` shape with the arms of the same colour (Theorem 5.1 of the meetings
  report) and the `L` shape with the arms of different colours (Theorem 5.2 of the meetings
  report, whose "continue" cells - the `P-line` configuration, the `P-off` configuration,
  the `L` shape with the arms interchanged, and the `I` shape - are the three branches that
  the branches report closes in its Lemmas 5.1-5.3 and its Sections 6-7).  The referee
  checked those tables and found that **the outcomes are right** in every cell, but that
  eight cells carry the wrong label and that one case (the `I` shape with the trailer in
  the middle) is not analysed.  Those lemmas are therefore *imported* here, with the
  referee's corrections.
* **(R2) The recursion.**  The canonical `L` shape has successors that are again `B+`
  configurations (the branches report's `B+` cells).  So the analysis of the `B+`
  configuration feeds back into itself: `B+` -> (Lemma 4) -> `P` -> (Lemma 7) -> head-on
  meeting -> (Lemma 8) -> `L` shape -> `B+` -> ...

  The recursion cannot be closed by a finiteness argument on the configurations, because a
  rigid march translates the whole configuration and the visited set may then be infinite
  (this is precisely what happens in the standard travelling patterns).  Closing it requires
  an analysis of the **cycle** itself - i.e. a statement of the form "the sweep line of the
  cycle advances by `>= 2` nodes per round of the cycle", which is the kind of statement
  that Theorem 5 of the main report proves for the two standard patterns, and which the
  existing reports do **not** prove for this one.

**A precise statement of the residual.**  Define the *same-coloured-pair cycle* to be an
execution that

> (i) starts in a `B+` configuration, (ii) applies Lemma 4 with `tau(c) = away` (the pair
> separates), (iii) has the separated pair march rigidly towards the lone robot, (iv) meets
> it head-on with the lone robot of the leader's colour, (v) produces one of the two `L`
> shapes of Lemma 8 whose successor is a `B+` configuration again, and (vi) repeats.

If the algorithm admits an execution of this cycle whose visited set is the whole torus,
then the strong form of Lemma 2.2 is **false**, and it is false for a very concrete reason:
the cycle is a travelling pattern of the same kind as STP3, and it may sweep lines that are
spaced `1` apart.  Conversely, if the sweep lines of the cycle are spaced `>= 2` apart, the
cycle is obstructed exactly as STP3 is (Theorem 5 of the main report), and the strong form
of Lemma 2.2 holds on every torus with `3 | C` or `3 | R` - in particular on every torus of
Statement S.

**Why the cycle is not the standard pattern.**  In the standard patterns the pair is of
**different** colours, the lone robot is frozen and the roles rotate at the meetings; the
sweep line advances by `2` (STP2) or `3` (STP3) per cycle.  In the cycle above the pair
that marches is of **different** colours but it was *created* by the separation of a
same-coloured pair, and the third robot is the *other* member of that same-coloured pair;
the colour bookkeeping is different, and the geometry of the cycle has to be computed from
scratch.  Nothing in the repository computes it.

---

## 7. What is proved, and what would replace the strong form

> **Theorem A (the strongest form proved in this file).**  Let a configuration consist of an
> adjacent pair `{A,B}` of the **same** colour `c` and a third robot `Z` adjacent to neither
> of them.  Then, whatever the rules and the colour actions are, the adversary has a
> strategy after which one of the following holds:
>
> 1. an illegal round occurs (so the algorithm is incorrect);
> 2. the all-isolated configuration is reached (so the algorithm does not solve PTE, by
>    Theorem 1 of the main report);
> 3. the visited set is contained in a proper subset of the torus (at most four nodes, one
>    row, two rows, or a `2 x 2` block);
> 4. the execution enters a `P` configuration whose lone robot is on the line of the pair,
>    at distance `>= 2` from its members and `3` from the far one, and the pair then
>    either meets it head-on (Lemma 8) or is separated from it for ever (Lemma 7);
> 5. the execution enters one of the two `L` shapes of Lemma 8, or the canonical `L` shape
>    of the branches report, whose analysis is imported.

*Proof.*  Lemmas 1-8, in the order in which they are applied: the reading of `tau(c)`
determines the first step (Section 3.6), the successor of the *away* reading is a `P`
configuration (Lemma 4), the `P` configuration is disposed of by Lemma 6 (the lone robot off
the line) or by Lemma 7 followed by Lemma 8 (the lone robot on the line), and the `L`
shapes are the imported analyses. ∎

> **Corollary (what replaces the strong form).**  The strong form of Lemma 2.2 - "a
> same-coloured adjacent pair with an isolated third robot is fatal, whatever the rules and
> whatever the colour actions" - holds **if and only if** the same-coloured-pair cycle of
> Section 6 is obstructed.  Concretely, it holds on every torus on which the sweep lines of
> that cycle are spaced `>= 2` apart; in particular it holds on every torus with
> `3 | C` or `3 | R` **provided** the spacing of the cycle is shown to be `>= 2`, which is
> the one computation this file does not contain.
>
> The **local** part of the strong form - everything except the cycle - is proved here and
> is unconditional: Lemmas 1, 2, 3, 5, 6, 7 and 8.

**The replacement that is actually needed for the chain.**  The final report uses the strong
form of Lemma 2.2 at link 2 of its chain, to make the cluster report's Theorem 2
("from a cluster configuration, fatal or the travelling configuration") unconditional.  With
the lemmas of this file, link 2 is unconditional **except** for the `B+` cells of the
canonical `L` shape; and those cells are precisely the ones that feed back into the cycle of
Section 6.  So the repair that the status document asks for is: **an analysis of the
same-coloured-pair cycle, of the same kind as the analysis of the standard patterns**
(Theorem 5 of the main report), i.e. a computation of the sweep-line spacing of that cycle.
This file reduces the problem to that single computation and does not perform it.

---

## 8. The checks

**The referee's two counter-examples.**

| the referee's counter-example | what this file says |
|---|---|
| (a) the "away" reading: `A = (0,0)`, `B = (1,0)`, `Z = (-2,0)`; after the move `A` is at `(-1,0)` and is adjacent to `Z`, so the successor is **not** the all-isolated configuration | **Confirmed.** Lemma 4 states the exact successor: a `P` configuration whose lone robot is on the line of the pair, at distance `3` from the far member and `>= 2` from the near one; the six exceptional positions are listed; Lemma 5 disposes of the sub-case in which all three robots have the same colour, and Lemmas 6-8 dispose of the rest |
| (b) the "`Idle`" reading: moving `Z` East does not keep `Z` away from the pair, because `Z` laps the torus and becomes adjacent, at which point the pair's rule changes | **Confirmed.** Lemma 2 replaces the prescription by the two-node confinement, which never lets `Z` become adjacent to the pair; the referee's own example (`Z` at `(5,1)` on the `6 x 6` torus) is exactly the case where "East" fails |

**The referee's point (c)** (the "perpendicular" bullet is "not automatic for an arbitrary
position of `Z`") is confirmed and repaired by Lemma 3: the two bad sets intersect in six
nodes, and all six are inadmissible positions, so an admissible third robot is bad for at
most one of the two diverging options.

**Where the broken argument sits in the repository.**  The same-colour-pair claim appears in
three places, and all three carry the two false steps:

1. `proof/torus-two-colours-structural.md`, Theorem 2, Part 1 ("no same-colour pair");
2. `proof/torus-two-colours-branches.md`, Lemma 2.2 (the lemma under discussion);
3. `proof/torus-two-colours-meetings.md`, Lemma 4.3 ("a same-colour pair is fatal when the
   third robot is isolated"), which quotes the structural report verbatim and adds a
   correction of its own for the "`Idle`" case - but the correction it adds ("the
   confinement argument of the cluster report's Lemma 3.3(a) is used instead") is the same
   false step, since the cluster report's Lemma 3.3(a) contains it.

The local analysis of Section 3 replaces all three; the two statements that have to be
changed are exactly the referee's (a) and (b).

**Theorem 1 (the isolation trap) of the main report.**  Used in Lemmas 3, 4, 5 and 6, each
time at an *all-isolated* configuration.  The conclusion of Theorem 1 is that the visited
set can be confined to three rows; its proof needs `C >= 6` (the "safe direction" repair
that the referee made), which holds here because `3 | C` and `3 | R` give `C, R >= 6`.  No
other hypothesis of Theorem 1 is used, and Theorem 1 is used only in its "all-isolated"
form, which is the part of it that does not depend on Lemma 2.2.

**Theorem 2 (the travelling pair) of the main report.**  Its Part 1 ("the pair has
different colours") *is* the lemma under discussion and is **not** used.  Part 2 (the
trailer's rule is *towards*, the leader's is *away*) is re-derived in one line from the
definitions of `sigma`.  Part 3 (the rigid march) is used in Lemma 6 and Lemma 7, but only
in the form "a pair whose `sigma`-rules are *towards* and *away* translates rigidly in a
fixed direction", which follows immediately from the definitions (the trailer moves into
the leader's vacated node and the leader one step beyond; the roles are fixed by the
colours).  Part 4 (the lone robot is frozen) is re-derived in Lemma 7 (second bullet).  So
**no part of Theorem 2 is used circularly**.

**The computation.**  The script `search/torus-two-colours-samepair/check_samepair.py` checks
the arithmetic of the following hand-written items; it is a checker, not a search, and none
of its output is a step of the proof:

* (A) `Bad_1 n Bad_2 = {(0,0), (1,0), (0,1), (0,-1), (1,1), (1,-1)}  subset of  F`, and
  that an admissible third robot is bad for at most one of the two options (Lemma 3);
* (B) that every admissible third robot has an admissible neighbour, and that the only
  4-subsets of `F` pairwise at distance `2` have centre `A` or `B` (Lemma 2);
* (C) the six exceptional positions of the "away" reading, the distance `3` of the
  separated pair, that the third robot is adjacent to at most one of them, and that from
  each of the six positions the adversary can move the third robot to a node that is
  admissible and adjacent to neither of the separated pair (Lemma 4);
* (D) that in the all-same-colour case the successor of the successor is the all-isolated
  configuration (Lemma 5);
* (E) that for the "distant lone robot" configuration the adversary reaches the
  all-isolated configuration in one round for the eight readings that separate the pair
  without a `towards` (namely `(away|perp|Idle, away|perp|Idle)` except `(Idle, Idle)`),
  and does not for the other eight (which are the swap, the collision, the rigid march and
  the staircase);
* (F) the four-round staircase cycle.

It was run on the tori `6x6`, `6x9`, `9x9`, `6x12`, `12x12`, `8x8` and `7x9`; every item
passed on every one of them.

---

## 9. Confidence

| item | confidence |
|---|---|
| the model, the view types, Lemma 1 (the symmetry of the pair) | **> 95%** |
| Lemma 2 (the two-node confinement) | **95%** |
| Lemma 3 (the perpendicular reading) | **90%** |
| Lemma 4 (the exact successor of the "away" reading) | **90%** |
| Lemma 5 (the all-same-colour successor) | **90%** |
| Lemma 6 (the distant lone robot) | **85%** |
| Lemmas 7 and 8 (the lone robot on the line, the head-on meeting) | **80%** |
| Theorem A (the strongest form proved here) | **85%** |
| the *local* part of the strong Lemma 2.2 | **85%** |
| the strong form of Lemma 2.2 in full | **not proved here**; it holds iff the same-coloured-pair cycle is obstructed (Section 6) |

**What I am confident about.**  The two false steps of the published proof are real, and
both are repaired: the "away" bullet is replaced by an exact statement of the successor
(Lemma 4) together with the analysis of the six exceptional successors (Lemmas 5, 6, 7, 8),
and the "`Idle`" bullet is replaced by the two-node confinement (Lemma 2), which is the
repair the referee proposed, strengthened and with the finiteness issue removed.  The
key observation the referee endorsed - that the two robots of the pair have the same view
and therefore the same colour action, so that they flip together and stay same-coloured -
is Lemma 1, and it is correct.

**What I am not confident about, and what is left.**  The strong form of Lemma 2.2 is *not*
proved by this file, and I do not think it can be proved by a local argument: the third
robot's behaviour at the head-on meeting is governed by the same-colour rule `tau`, so the
analysis of the `B+` configuration feeds back into itself through the canonical `L` shape.
The single missing computation is the sweep-line spacing of the resulting cycle; if that
spacing is `>= 2`, the strong form follows from Theorem 5 of the main report exactly as
the standard patterns do, and the chain of the whole proof closes.  If the spacing is `1`,
the strong form is false, and the counterexample is the corresponding cycle on a torus with
`3` dividing neither side.

**A caveat on the imported lemmas.**  The `L`-shape analyses (the branches report's
Lemmas 5.1-5.3 and the meetings report's Theorems 5.1 and 6.1) are used here and are not
re-proved; the referee verified their *outcomes* but found eight mislabelled cells and one
un-analysed case, so they must be quoted in the corrected form.  The same applies to
Lemma 3.1 of the branches report (the head-on meeting with the lone robot of the trailer's
colour), which the referee verified outright.

**One more caveat.**  Theorem A says "the adversary has a strategy".  In the readings in
which the algorithm is *forced* into an illegal round (the swap of Lemma 3.6's first row),
the strategy is empty: the algorithm is simply incorrect.  The proposition is stated so
that this case is counted as "an illegal round occurs", which is the correct way to refute
an algorithm.
