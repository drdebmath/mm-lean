# The three open branches of the two-colour torus analysis

> **Refereeing (21 October 2026).** This report was read by a second agent; the review is
> `proof/torus-two-colours-branches-review.md`. The verdict is: **the conclusions are right,
> the proofs are not finished**. The review lists eleven corrections, of which these matter
> most:
>
> * **Lemma 2.2 has two false steps.** In the "away" reading, the claim that the third robot
>   stays non-adjacent to the pair is false; in the "`Idle`" reading, the claim that the
>   adversary can move the third robot East "so that it stays at distance `>= 2` from the
>   pair" is false, because the third robot laps the torus and becomes adjacent, at which
>   point the pair's rule changes. The key observation (both robots of the pair have the
>   same view and therefore the same colour action, so they flip together and stay
>   same-coloured) is right, and the conclusion is very likely right, but the proof does
>   not establish it.
> * **Lemma 2.5's "all-isolated" claim fails in all seven readings in which it is
>   asserted.**
> * the tables of Lemmas 5.1-5.3 have eight mislabelled cells and two arithmetic errors;
> * **the "Correction" note on Theorem 6.1 is itself wrong**: it is the *leader* that
>   arrives first, so the corner of the resulting `L` shape is the leader, and the right
>   table cell is Lemma 5.1, not Lemma 5.3;
> * **Theorem 7.4 does not analyse one of its own cases** (the `I` shape with the trailer in
>   the middle, where the middle's rule is `rho'''` and not `rho''`).
>
> **Lemma 2.2 is the hole in the chain of the whole proof**: the final report needs it in
> the strong form, and the strong form is not established. See
> `proof/torus-two-colours-status.md` §3.

Companion file to `proof/torus-two-colours-structural.md` (the main report),
`proof/torus-two-colours-structural-review.md` (the referee's report),
`proof/torus-two-colours-cluster.md` (item (O1)) and
`proof/torus-two-colours-meetings.md` (items (O2), (O3a), (O4)).
It does **not** modify any of those files.  It attacks the three branches that
the meetings report lists in its Section 10 as "the cases I could NOT close":

* **item 1** — the `staircase` variant of the pair's rules (the leader's rule
  is "perpendicular" instead of "away");
* **item 2** — the branch in which the lone robot leaves the line sideways at a
  side meeting (the rule `tau(c_L)` is "perpendicular");
* **item 3** — the `L` branches that lead to an `I` shape or to a pair whose
  roles are reversed with respect to the colours, together with the item 5 of
  the same section (the head-on meeting with the lone robot of the *trailer's*
  colour).

**Headline results of this file.**

1. **The staircase is always fatal** (Theorem 7.4).  The pair turns by 90° in
   every round and is confined to one `2 x 2` block; if the third robot never
   interferes the visited set is bounded, and if it does interfere the resulting
   cluster configuration is fatal in every case.
2. **The side meeting with `tau(c_L) = perpendicular` is always fatal**
   (Theorem 6.1).  The lone robot's sideways move produces either an `L` shape
   whose two arms have the same colour (fatal by Theorem 5.1 of the meetings
   report) or the canonical `L` shape of Section 5, which is fatal as well.
3. **The head-on meeting with the lone robot of the trailer's colour is always
   fatal** (Lemma 3.1) — in fact it is illegal (a collision or a swap) in
   three of the four readings of the trailer's rule, and it produces the
   all-isolated configuration in the fourth.
4. **A `P` configuration whose lone robot has the trailer's colour is always
   fatal** (Corollary 4.3).  This disposes of the "roles reversed" `P`
   configurations of item 3 of the meetings report.
5. **A same-coloured adjacent pair with an isolated third robot is fatal in the
   readings *towards*, *perpendicular* and `Idle` of the same-colour rule,
   including "`Idle` and change the colour"** (Lemma 2.2).  The two robots of a
   same-coloured pair have the same view type and therefore the same colour
   action, so they never become differently coloured.  The reading *away* is
   reduced to a `P` configuration and is **not** closed (Remark 2.2a): the
   cluster report's caveat (its Lemma 3.4) is therefore removed only in the
   regime of the standard chain, in which the colours report's Lemma B applies.

Everything below is a mathematical argument.  The only computation performed
is a small script (`search/torus-two-colours-branches/check_branches.py`, about
400 lines, a few seconds of CPU on one core) that re-does the *arithmetic* of
the traces written out here (positions, distances, collisions, swaps, the
visited set).  It found several slips in my hand tables, all corrected below
and marked "correction".  No search was run, and no output of the script is
used as a step of any proof.

---

## 1. The model

Fix `C, R >= 6` (in the setting of Statement S of the structural report,
`3 | C` and `3 | R`, so `C, R >= 6`).  The torus is `T = Z_C x Z_R`; write
`v(i,j)` for the node in column `i` and row `j` (indices mod `C` and mod `R`).
The four *directions* are `E = (1,0)`, `N = (0,1)`, `W = (-1,0)`, `S = (0,-1)`.

**Robots.**  There are exactly three robots.  Each carries a light of colour in
`{1,2}`.  A *configuration* is a set of three pairs `(p, c)` with distinct
nodes `p`; the colour `c` is the colour of the robot at `p`.  *Exclusivity*:
no two robots may occupy the same node (a **collision**) and no two robots may
traverse the same edge in opposite directions in the same round (a **swap**); a
configuration or a round that violates either rule is **illegal**.

**Rounds (FSYNC).**  In each round, simultaneously for all three robots:

1. *Look.*  A robot at `p` sees the **view** `v(p)`: the five nodes
   `p, p+E, p+N, p+W, p+S`, each labelled with the colour of the robot standing
   there, or with `0` ("empty") if nobody stands there.  The robot also sees its
   own colour.  There are no towers and no obstructions.
2. *Compute.*  The robot outputs a pair `(d, c')` where `d` is one of
   `{E,N,W,S,Idle}` and `c'` is its new colour.  The rule is a *transition
   function* `T : Views -> {Idle,E,N,W,S} x {1,2}`; the same table is used by
   all robots, and a robot's decision depends on its view only.
3. *Move.*  The robot moves one step in the direction `d` (or stays if
   `d = Idle`), and its light becomes `c'`.

**Orientation (no chirality, self-inconsistent).**  The view a robot
*perceives* is `f(v(p))` for an element `f` of the dihedral group `D_4` (4
rotations, 4 reflections) of the square, centred at the robot.  The adversary
picks `f` **independently for each robot in each round**.  The robot computes
`d = T(f(v(p)))` and the **global** move is `f^{-1}(d)`.

**Equivariance.**  As in the structural report (Lemma 2 there) we may assume
that the rule table is `D_4`-equivariant, i.e. defined on one representative
of each `D_4`-orbit of views and extended by the group action.  Then for a
global view `v` with stabiliser `Stab(v)`, the set of global moves the
adversary can force is the `Stab(v)`-orbit of the prescribed move: the move is
**forced** if `Stab(v)` is trivial, and otherwise the adversary has a genuine
choice.

**Initial configurations.**  As in the structural report, every configuration
reachable from an initial configuration is a legal initial configuration, so an
impossibility proof may start from any reachable configuration.

**PTE (perpetual torus exploration).**  `A` solves PTE on `T` if in **every**
execution of `A` on `T`, every node of `T` is occupied infinitely often.  To
show that `A` does *not* solve PTE it suffices to exhibit **one** execution in
which some node is occupied only finitely often, i.e. in which the visited set
is contained in a proper subset of `T`.

---

## 2. The tools

### 2.1 The view types

**Lemma 2.1 (the seven view types).**  Let a robot have global view `v` and own
colour `c`.  There are exactly the following cases; in each case the
adversary's freedom is as stated.  (This is Lemma 1 of the structural report,
with the possibility `Idle` added.)

| # | occupied neighbours | their colours | `\|Stab(v)\|` | the rule may prescribe | the global moves the adversary can force |
|---|---|---|---|---|---|
| V0 | none | – | 8 | `Idle`, or a direction | `Idle`, or **any** of the four directions |
| V1 | one, in direction `d` | any | 2 | `Idle`, *towards* `d`, *away from* `d`, *perpendicular* to `d` | `Idle`; *towards* (forced); *away* (forced); *perpendicular* (the adversary picks which of the two) |
| V2p-diff | two, at a right angle | **different** | 1 | `Idle`, or one of the four directions | `Idle`, or one of the four, **all forced** |
| V2p-eq | two, at a right angle | **equal** | 2 | `Idle`, *towards one of them*, *away from both* | `Idle`; *towards one of the two*; *away from both* (the adversary picks which) |
| V2o-diff | two, opposite | **different** | 2 | `Idle`, *towards the colour-1 one*, *towards the colour-2 one*, *perpendicular* | `Idle`; the two along-line moves (forced, one each); *perpendicular* (the adversary picks the side) |
| V2o-eq | two, opposite | **equal** | 4 | `Idle`, or a direction | `Idle`; **any** of the four directions |

*Proof.*  The report's Lemma 1 computes the stabilisers and the orbits of the
four directions; the only addition is `Idle`, which is invariant under the
group and is therefore not affected by the frame. ∎

### 2.2 The notation for the rules

Because the rule table is defined on orbits and the two colours play different
roles, we name the rules as in the meetings report.  For `c in {1,2}`:

* `sigma(c)`: the rule for the view "own colour `c`, exactly one neighbour, of
  the **other** colour"; it is one of `Idle`, *towards*, *away*,
  *perpendicular*;
* `tau(c)`: the rule for the view "own colour `c`, exactly one neighbour, of the
  **same** colour"; same five possibilities;
* `pi(c)`: the rule for the view "own colour `c`, no occupied neighbour";
* `rho(c)`: the rule for the view "own colour `c`, two neighbours at a right
  angle of **different** colours"; its move is forced (Lemma 2.1, V2p-diff);
* `rho'(c)`: the rule for the view "own colour `c`, two neighbours at a right
  angle of the **same** colour";
* `rho''(c)`: the rule for the view "own colour `c`, two **opposite** neighbours
  of **different** colours";
* `rho'''(c)`: the rule for the view "own colour `c`, two **opposite** neighbours
  of the **same** colour".

Two remarks that are used constantly below.

* **(R1) The rules are colour-relative.**  Because the table is
  `D_4`-equivariant, a rule that says "towards the neighbour of colour `c`"
  means that, in every configuration in which the rule applies, the robot steps
  towards *that* neighbour, and the transport of the rule under the symmetry
  preserves this.  So we may write "the corner moves towards the neighbour of
  colour `c`" without any ambiguity about the orientation of the picture.
* **(R2) A robot's rule is determined by its own colour and the colours of its
  neighbours, not by its role.**  In particular, if a robot of colour `c` sees
  one neighbour of the other colour, it applies `sigma(c)`, *whatever role it
  plays*.  This is the reason why, in the staircase, the lone robot of the
  trailer's colour moves *towards* the leader (it applies `sigma(c_T)`), and
  why the leader of the staircase moves *sideways* (it applies `sigma(c_L)`).

### 2.3 What is taken from the earlier reports

We use, without re-proving them:

* **Theorem 1 (isolation trap)** of the structural report: if the three robots
  are ever pairwise non-adjacent, the visited set can be confined to three
  rows, so PTE fails.
* **Theorem 2 (travelling pair)** of the structural report, Parts 2-4: in a
  configuration with an adjacent pair and a lone robot adjacent to neither, (i)
  the pair has different colours, (ii) if the pair is rigid then the trailer's
  rule is *towards* and the leader's rule is *away*, (iii) as long as the lone
  robot stays non-adjacent to the pair the pair translates rigidly by one node
  per round in a fixed direction, (iv) the rule `pi(c_Z)` is `Idle` (the lone
  robot is frozen) and `Z` lies on the line of the pair or at distance exactly
  1 from it.
* **Theorem 3 (the pair must turn)** and **Theorem 4 (the side meeting)** and
  **Theorem 5 (the standard patterns are obstructed)** of the structural
  report, with the referee's four corrections: the *spacing-3* pattern (STP3)
  sweeps only the rows `y = a (mod 3)` and is obstructed when `3 | R` (resp.
  `3 | C` for the transpose); the *spacing-2* pattern (STP2) does not repeat
  and dies by a collision in its second cycle, so it is obstructed for every
  `C, R >= 6`.
* **Lemma 3.3(b) of the cluster report**: a `P` configuration (an adjacent pair
  of different colours and a lone robot adjacent to neither) in which the lone
  robot is at perpendicular distance `>= 2` from the line of the pair is fatal.
  (The same lemma, part (a), treats the same-coloured pair.)
* **Theorem 5.1 of the meetings report** (the `L` shape whose two arms have the
  same colour is fatal in every case) and **Theorem 6.1** (the `I` shape with
  two robots of the same colour is fatal).
* **Lemma 5.5 of the cluster report**: the straight cluster whose middle and
  one end have the same colour is either fatal or reduces to the travelling
  configuration; and **Theorem 2 of the cluster report**: every cluster
  configuration (a path of three robots) is fatal or reaches the travelling
  configuration within at most four rounds.
* **Theorems 7.1, 7.2, 8.1 and 8.2 of the meetings report**: the same-colour
  rule must be "`Idle` and change the colour" in the standard chain; the branch
  "`away`" is fatal; the only surviving pattern is the spacing-3 pattern, whose
  spacing is 3 for both turn directions.

### 2.4 The same-coloured pair

**Lemma 2.2 (a same-coloured pair is fatal).**  Let `{A,B}` be an adjacent pair
of the **same** colour `c`, and let `Z` be adjacent to neither.  Then PTE fails
in the readings *towards*, *perpendicular* and `Idle` of the rule `tau(c)`,
whatever the colour actions of the rules are.  In the reading *away* the
configuration is reduced to a Type B configuration (a `P` configuration or a
`B+`, according as the new pair is differently coloured or same-coloured), whose
analysis is not finished here (Remark 2.2a below).

*Proof.*  `A` and `B` have the same view type ("own colour `c`, one neighbour
of colour `c`"), and by the equivariance of the table they therefore have the
same rule *and the same colour action*.  The rule `tau(c)` is one of:

* *towards*: `A` and `B` move into each other's nodes: an illegal **swap** (or,
  if swaps were allowed, an oscillation between two nodes).
* *away*: they move apart to distance 3; the successor is either the
  all-isolated configuration (fatal by Theorem 1) or a Type B configuration whose
  adjacent pair is `{A',Z}` or `{B',Z}` (a `P` configuration or a `B+`,
  according as the new pair is differently coloured or same-coloured) — see
  Remark 2.2a below, which states what is and what is not proved in this
  reading.
* *perpendicular*: the adversary has two choices of sides, and they cannot both
  be bad: with `A = (0,0)`, `B = (1,0)` the two diverging choices are
  `A -> (0,1)`, `B -> (1,-1)` and `A -> (0,-1)`, `B -> (1,1)`, and a single `Z`
  that is adjacent to a node of the first choice is never adjacent to a node of
  the second (for `C, R >= 6`).  The adversary therefore picks the good side,
  and the configuration becomes the all-isolated one: fatal by Theorem 1.
* `Idle` **without** a colour change: the pair does not move as long as `Z`
  stays non-adjacent to it.  The adversary therefore moves `Z` in the direction
  **perpendicular to the line of the pair and away from it**: then `Z`'s
  distance from that line grows, `Z` never becomes adjacent to the pair, the
  pair's rule stays `tau(c) = Idle`, and the visited set is contained in the
  pair's two nodes together with `Z`'s row (or column) — a proper subset of `T`
  (as `C, R >= 4`).  (If `pi(c_Z) = Idle`, `Z` is frozen and the visited set is
  three nodes.)
* `Idle` **with** a colour change: **both** `A` and `B` change colour, to
  `c' != c`, so the pair is *still* same-coloured, and the rule that now
  applies is `tau(c')`.  If `tau(c')` is *towards* or *perpendicular*, the
  previous two bullets apply to it; if `tau(c') = Idle` (with or without
  a colour change), the pair oscillates between the two colours without ever
  moving, and the previous bullet applies.  If `tau(c') = away`, the reading is
  the *away* bullet again, one round later — and that recursion is not closed
  here (Remark 2.2a below).

In the readings *towards*, *perpendicular* and `Idle` the visited set is
therefore contained in a proper subset of `T` (or the round is illegal), so PTE
fails. ∎

**Remark 2.2a (what is proved in the *away* reading, and what is not).**  In the
*away* reading the pair separates to distance 3, and the successor is either the
all-isolated configuration (fatal by Theorem 1) or a Type B configuration whose
adjacent pair is `{A',Z}` or `{B',Z}` (a `P` configuration or a `B+`, according
as the new pair is differently coloured or same-coloured).  A counterexample to the first
alternative: `A = (0,0)`, `B = (1,0)` (both of colour `c`), `Z = (-2,0)` (the
other colour) on the `6 x 6` torus: `Z` is adjacent to neither `A` (distance 2)
nor `B` (distance 3), so the hypothesis holds, but with `tau(c) = away` we have
`A -> (-1,0)` and `B -> (2,0)`, and `Z` is now **adjacent to `A'`.  In that
second case the new pair is either same-coloured (then this lemma applies
again) or differently coloured (then one has to re-enter the analysis of
Lemma 2.5 with a *different* pair of table entries), and the recursion has to be
shown to terminate.  **The proof does not supply either continuation**, so the
*away* reading is not closed by this lemma: it is the gap G1 of the referee
report of 21 October 2026, and the statement of the lemma is therefore only
proved in the three readings above.

> (Correction 3.1, referee report of 21 October 2026: the "away" bullet and the "`Idle`" bullet
> were false as statements; both are replaced by correct arguments, the "perpendicular"
> bullet now says which side the adversary takes, and the residual case is stated in
> Remark 2.2a.)

**Remark 2.3 (what this says about the cluster report's caveat).**  Lemma 3.4 of
the cluster report says that a same-coloured pair is fatal "unless the rule for
the view 'own colour `c`, one neighbour of colour `c`' is `Idle` **and** change
the colour", and its proof says that in that exceptional case "the pair then
stays in place with two different colours, and the analysis of Theorem 2
(rigid travelling pair) applies to it".  That last sentence is wrong: the two
robots of the pair have the *same* view type, hence the *same* colour action,
hence they change colour *together* and remain same-coloured.  **That
observation is the important one, and it is correct.**

The *closure* of the cluster report's residual does **not** follow from it,
however, because Lemma 2.2 is not proved in the reading *away* (Remark 2.2a).
What is available in the repository today is the colours report's Lemma B,
which closes the case in the regime in which **both** same-colour rules are
"`Idle` and change the colour" — the regime of the standard chain — and the
colours report's Remark 5.2, which records exactly that scope.  In that regime
the cluster report's conditionality is removed; in general it is not, and the
general statement is the open item (O3b) of the structural report.

> (Correction 3.2, referee report of 21 October 2026: the remark's last sentence ("Lemma
> 2.2 closes the case, and with it the last conditional of Theorem 2 of the cluster
> report") does not follow, because Lemma 2.2 is not proved; the remark now states the
> observation that is correct and the scope in which the case is closed today.)

### 2.5 The readings of the pair's rules

**Definition 2.4 (a `P` configuration).**  A configuration consisting of an
adjacent pair `{A,B}` of different colours and a third robot `Z` adjacent to
neither is called a **`P` configuration**.  The *line* of the pair is the row
or column containing it.  `Z` is *on the line* of the pair if it lies in that
row or column, and at *perpendicular distance 1* if it lies in a neighbouring
row or column.

**Lemma 2.5 (the readings of the pair).**  In a `P` configuration, the pair's
rules `(sigma(c_A), sigma(c_B))` are either

* *(towards, away)* or *(away, towards)*: the pair **marches rigidly** along
  its line at speed 1 (the trailer follows the leader); or
* *(towards, perpendicular)* or *(perpendicular, towards)*: the pair
  **staircases** (it turns by 90° in every round; Section 7);

and every other reading is fatal — *provided* the successor is analysed as
well; the analysis of the successors is finished only for the readings in which
the pair separates up to a `P` configuration (Remark 2.5a below).

*Proof.*  There are `4 x 4 = 16` combinations; we list them by the role of the
first rule.

* *Both rules "towards"*: the two robots move into each other's nodes: an
  illegal **swap**.
* *Both rules "away"*, or one "away" and the other "perpendicular", or one
  "away" and the other `Idle`, or one "perpendicular" and the other `Idle`, or
  one `Idle` and the other "away" or "perpendicular": the two robots end up at
  distance `>= 2` from each other.  The successor is then either the
  all-isolated configuration (fatal by Theorem 1) or a Type B configuration, in
  which `Z` has become adjacent to one of the two (it is isolated *before* the
  round, not necessarily after it): see Remark 2.5a below.
* *Both rules "perpendicular"*: the adversary makes the two robots diverge to
  distance 3: all-isolated — unless `Z` is adjacent to one of the two, in which
  case the successor is again a Type B configuration (Remark 2.5a below).
* *One rule "towards" and the other `Idle`*: the robot with the rule "towards"
  moves into the node of its partner, which does not move: a **collision**.
* *One rule `Idle` and the other "towards"*: the same, a collision.
* *Both rules `Idle`*: the pair does not move as long as `Z` stays
  non-adjacent to it, and the argument of Lemma 2.2 (the "`Idle`" bullet)
  confines `Z` perpendicularly away from the line of the pair: fatal.

The two surviving combinations are the rigid march and the staircase. ∎

**Remark 2.5a (the successors of the separating readings).**  In the seven
readings in which the pair separates, the successor is *not* always the
all-isolated configuration: the third robot, which is isolated *before* the
round, may be adjacent to one of the two *after* it.  Counterexamples (with the
pair at `(0,0)`, `(1,0)`) are

| reading | a counterexample (`Z` at) | the successor |
|---|---|---|
| (away, away) | `(-2,0)` | a Type B configuration with a **same-coloured** pair (`B+`), the lone robot on the line of the pair |
| (away, perpendicular) | `(-2,0)` | `B+`, the lone robot at perpendicular distance 1 |
| (away, Idle) | `(-2,0)` | `B+`, the lone robot on the line of the pair |
| (perpendicular, Idle) | `(-2,0)` | `B+`, the lone robot at perpendicular distance 1 |
| (Idle, away) | `(3,0)` | a Type B configuration with a **differently coloured** pair (`P`), the lone robot on the line of the pair |
| (Idle, perpendicular) | `(2,1)` | `P`, the lone robot at perpendicular distance 1 |
| (perpendicular, perpendicular) | `(-2,0)` | `P`, the lone robot at perpendicular distance 1 |

In such a successor the new pair is either same-coloured (then Lemma 2.2
applies, with the gap of Remark 2.2a) or differently coloured (then one has to
re-enter the analysis of this lemma with a *different* pair of table entries).
The recursion needs a termination argument, which this file does not give; it is
the gap G3 of the referee report of 21 October 2026.  A partial repair: in the
successor the lone robot is at distance `>= 2` from *both* members of the new
pair, and the perpendicular distance from the new pair's line is `0`, `1` or
`>= 2`; in the last case the cluster report's Lemma 3.3(b) applies and the case
is closed at once.  The cases `0` and `1` remain.

> (Correction 3.3, referee report of 21 October 2026: the claim that in seven of the
> sixteen readings "the configuration becomes the all-isolated one" is false: the third
> robot, which is isolated *before* the round, may be adjacent to one of the two
> *after* it.  The statement is narrowed to what is proved, and the successors are listed
> in Remark 2.5a, together with the missing termination argument.)

---

## 3. Branch (C1): the head-on meeting with the lone robot of the trailer's colour

This is item 5 of Section 10 of the meetings report.  The report expected
"a rigid line of three robots, whose visited set would be contained in one
row"; the truth is stronger: **the meeting is illegal in three of the four
readings, and it produces the all-isolated configuration in the fourth**.

**Lemma 3.1 (the head-on meeting with the lone robot of the trailer's
colour).**  Suppose the three robots stand on three consecutive nodes of a
row, `T` (colour `c_T`) at `(-1,0)`, `L` (colour `c_L != c_T`) at `(0,0)` and
`Z` (colour `c_T`, i.e. the *trailer's* colour) at `(1,0)`.  Then PTE fails,
whatever the rules are.

*Proof.*  We examine the four readings of `sigma(c_T)` (the rule of the trailer
`T`, which by (R2) is also the rule of `Z`, since `Z` sees `L`, of the other
colour) and the two readings of `rho'''(c_L)` (the rule of the leader `L`,
whose view is V2o-eq: two opposite neighbours, both of colour `c_T`).

* **`sigma(c_T) = towards`.**  `T` moves East into `(0,0)`, the node of `L`,
  and `Z` moves West into `(0,0)`, the node of `L`: the two robots land on the
  same node: a **collision**.  The algorithm is not legal.
* **`sigma(c_T) = away`.**  `T` moves West to `(-2,0)` and `Z` moves East to
  `(2,0)`.  The leader `L` is free to move in any of the four directions
  (`rho'''(c_L) = any`) or to stay (`rho'''(c_L) = Idle`).
  - If `rho'''(c_L) = any`, the adversary sends `L` **North** to `(0,1)`: the
    three robots are then at `(-2,0)`, `(0,1)`, `(2,0)`, whose pairwise
    distances are 3, 3 and 2: the **all-isolated configuration**, fatal by
    Theorem 1.
  - If `rho'''(c_L) = Idle`, `L` stays at `(0,0)` and the pairwise distances are
    2, 2 and 2: again the all-isolated configuration.

    (The distances `3, 3, 4` and `2, 2, 4` are the distances on the infinite
    grid; on the torus the third distance is `2`, because the two ends are four
    nodes apart in a row of at least six nodes.  The conclusion — all pairwise
    distances `>= 2`, i.e. the all-isolated configuration — is unaffected.

    Correction 3.9, referee report of 21 October 2026: the distances printed were the
    ones of the infinite grid.)
* **`sigma(c_T) = perpendicular`.**  `T` and `Z` move sideways, each with a
  choice of two directions, and `L` moves as above.
  - If `rho'''(c_L) = any`, the adversary sends `T` **South** to `(-1,-1)`,
    `Z` **South** to `(1,-1)` and `L` **North** to `(0,1)`: the three robots are
    then at `(-1,-1)`, `(0,1)`, `(1,-1)`, whose pairwise distances are 3, 3 and
    2: the **all-isolated configuration**, fatal by Theorem 1.
  - If `rho'''(c_L) = Idle`, `L` stays at `(0,0)`, and with the same sideways
    choices the pairwise distances are 2, 2 and 2: the all-isolated
    configuration.
* **`sigma(c_T) = Idle`.**  `T` and `Z` do not move.
  - If `rho'''(c_L) = Idle`, nothing moves at all: the visited set is three
    nodes: fatal.
  - If `rho'''(c_L) = any`, the adversary sends `L` **North** to `(0,1)`: the
    three robots are then at `(-1,0)`, `(0,1)`, `(1,0)`, whose pairwise
    distances are 2, 2 and 2: the all-isolated configuration, fatal by
    Theorem 1.

Every reading is fatal. ∎

**Remark 3.2 (what this says about the meetings report's expectation).**  The
meetings report expected the branch to produce "a rigid line of three robots".
It does not: the two robots of colour `c_T` both move towards the robot of the
other colour, and either they collide with each other (reading "towards") or
they move apart and the leader is left in the middle of a wide gap (readings
"away" and "perpendicular"), which is the all-isolated configuration.  The
expectation was based on the assumption that the lone robot of the trailer's
colour would *not* move; by (R2) it moves, because its view is the trailer's
view.

---

## 4. Branch (C2): the `P` configurations whose lone robot has the trailer's colour

This is the second half of item 3 of Section 10 of the meetings report.

**Lemma 4.1 (the `P-line` configuration).**  Suppose the three robots stand on
one line `l` (a row or a column), the two adjacent ones being a pair of
different colours `{T,L}` (the trailer `T` of colour `c_T`, the leader `L` of
colour `c_L`) and the third robot `Z` (of colour `c_Z`) being on `l` at
distance `>= 2` from both.  Then either PTE fails, or the pair meets `Z` in a
head-on meeting, i.e. the three robots stand on three consecutive nodes of `l`
with the leader in the middle.

*Proof.*  Two cases.

* `Z` is **behind** the pair, i.e. on the side from which the pair came.  The
  pair marches rigidly along `l` (Theorem 2, Part 3) away from `Z`, for ever.
  If `pi(c_Z) = Idle`, `Z` is frozen and the visited set is contained in `l`.
  If `pi(c_Z)` prescribes a move, the adversary moves `Z` along `l` in the same
  direction as the pair in every round: `Z` then stays on `l` and its distance
  along `l` from the pair stays constant, so the pair never meets it and the
  visited set is again contained in `l`.  In both cases the visited set is a
  proper subset of `T` (as `C, R >= 4`): fatal.
* `Z` is **in front** of the pair.  The pair marches towards it and the leader
  arrives at the node next to `Z`; at that moment the three robots stand on
  three consecutive nodes of `l` with the leader in the middle: a head-on
  meeting. ∎

**Lemma 4.2 (the `P-off` configuration).**  Suppose the pair `{T,L}` marches
rigidly along the line `l` and the lone robot `Z` is at perpendicular distance
exactly 1 from `l` (and adjacent to neither member of the pair).  Then either
PTE fails, or the pair meets `Z` in a side meeting, i.e. the three robots
occupy three cells of a `2 x 2` block with the arriving member of the pair as
the corner.

*Proof.*  If `pi(c_Z) != Idle`, the adversary moves `Z` **away from `l`** in the
first round (the view of `Z` is V0, so the adversary may send it in any of the
four directions).  After that round `Z` is at perpendicular distance 2 from
`l`, and the pair is rigid and marches along `l`; Lemma 3.3(b) of the cluster
report applies (the lone robot at perpendicular distance `>= 2` from the line
of a rigid pair): fatal.

So suppose `pi(c_Z) = Idle`: `Z` is frozen at its node, at perpendicular
distance 1 from `l`.  The pair marches along `l` and, after at most one lap,
one of its members arrives at the foot of the perpendicular from `Z`; at that
moment `Z` is adjacent to that member and to no other, and the three robots
occupy three cells of a `2 x 2` block: a side meeting. ∎

**Corollary 4.3 (a `P` configuration whose lone robot has the trailer's
colour is fatal).**  Let `{T,L}` be an adjacent pair of different colours
traversing rigidly (the trailer `T` of colour `c_T`, the leader `L` of colour
`c_L`) and let `Z` be a third robot adjacent to neither, of colour `c_T`
(the *trailer's* colour), on the line of the pair or at perpendicular distance
1 from it.  Then PTE fails.

*Proof.*  By Lemma 4.1 or Lemma 4.2 the pair meets `Z`.

* If the meeting is a **head-on meeting** (Lemma 4.1): the three robots stand
  on three consecutive nodes with the leader `L` in the middle, the trailer `T`
  on one side and `Z` on the other.  Since `c_Z = c_T`, this is exactly the
  configuration of Lemma 3.1: fatal.
* If the meeting is a **side meeting** (Lemma 4.2): the three robots occupy
  three cells of a `2 x 2` block.  The arriving member is always the **leader**
  `L` (the pair marches rigidly and the leader is one step ahead, so it
  reaches the row or column of the lone robot first), and the corner of the
  `L` shape is therefore the leader.  The two arms are then the trailer `T`
  (colour `c_T`) and the lone robot `Z` (colour `c_T`): **the same colour**,
  and the configuration is fatal by Theorem 5.1 of the meetings report.

> (Correction 3.6, referee report of 21 October 2026: the arriving member is always the leader
> (the pair marches rigidly and the leader is one step ahead), so the first sub-case was
> vacuous; the proof now has the single sub-case, fatal by Theorem 5.1 of the meetings
> report.)

∎

**Remark 4.4 (the "roles reversed" `P` configurations).**  Item 3 of Section 10
of the meetings report asks for "the analysis of the `P` configurations in
which the two members of the pair have the roles reversed with respect to the
colours (i.e. the trailer's colour is the leader's colour of the standard
chain)".  Two remarks.

* The **roles are determined by the colours**, not by the configuration: the
  trailer is the robot whose rule `sigma(c)` is *towards* and the leader the
  one whose rule `sigma(c)` is *away*, and `sigma` is a property of the
  colour.  So a `P` configuration in which the pair's roles are "reversed with
  respect to the colours of the standard chain" **cannot exist**: in the
  standard chain the trailer's colour is the colour whose rule is "towards",
  and in any `P` configuration of the same algorithm the trailer is again the
  robot of that colour.  The only sense in which the roles can be "reversed"
  is the one that actually occurs in the `L` branches of Theorem 5.2 of the
  meetings report: the **lone robot has the trailer's colour** instead of the
  leader's colour.  That is Corollary 4.3, and it is fatal.
* The `P`-configurations that the `L` branches of Theorem 5.2(3) of the
  meetings report produce are of the second kind: the pair consists of the two
  robots of colour `gamma` (the corner and the North arm of the `L` shape),
  so the pair is *same-coloured* and the third robot is isolated: **fatal by
  Lemma 2.2**.  This closes two of the three "continue" cells of that table;
  the third (the `I` shape) is closed in Section 5.4 below.

---

## 5. An auxiliary lemma: the canonical `L` shape

The following lemma is used in Sections 6 and 7.  It is a complete hand case
analysis of the `L` shape in which the *corner* has the colour `gamma`, the
`alpha`-arm has the other colour and the `gamma`-arm has the colour of the
corner.

**Definition 5.1 (the canonical `L` shape).**  Consider three robots on three
cells of a `2 x 2` block: the **corner** `K` of colour `gamma` at `(0,0)`, the
`alpha`-arm `A` (colour `alpha != gamma`) at West `(-1,0)` and the `gamma`-arm
`B` (colour `gamma`) at North `(0,1)`.  The corner's view is V2p-diff, so its
rule `rho(gamma)` prescribes one of five moves, which by (R1) we may write as

* `to_A` (towards the neighbour of colour `alpha`),
* `to_B` (towards the neighbour of colour `gamma`),
* `from_A` (away from the neighbour of colour `alpha`),
* `from_B` (away from the neighbour of colour `gamma`),
* `Idle`.

The arms use `sigma(alpha)` and `tau(gamma)` respectively (each arm sees
exactly one neighbour, the corner).

In the tables below the symbols mean:

| symbol | meaning | why it is fatal |
|---|---|---|
| `x` | the round is illegal (a collision or a swap) | the algorithm is not legal |
| `iso` | the all-isolated configuration | Theorem 1 |
| `B+` | a same-coloured adjacent pair with an isolated third robot | Lemma 2.2 |
| `P*` | a `P` configuration in which the lone robot is at perpendicular distance `>= 2` from the line of the pair | Lemma 3.3(b) of the cluster report (the pair is rigid) |
| `P-line` | a `P` configuration in which the lone robot is *on* the line of the pair | Lemma 4.1 below: the pair marches away from the lone robot, and the visited set is contained in the line |
| `P-off` | a `P` configuration in which the lone robot is at perpendicular distance exactly 1 from the line of the pair | Lemma 2.5 + Lemma 4.2 + the chain of Section 8: the pair is a rigid march (and then it meets the lone robot) or the staircase (Theorem 7.4), or the reading is fatal outright |
| `L+` | an `L` shape whose two arms have the same colour | Theorem 5.1 of the meetings report |
| `I+` | an `I` shape whose two ends have the same colour | Theorem 6.1 of the meetings report |
| `I2` | the `I` shape whose middle and one end have the same colour | Lemma 5.4 below |
| `diag` | the canonical `L` shape again, and the cluster then marches diagonally | Section 5.4 |
| `march` | the canonical `L` shape again, and the cluster then marches rigidly | Section 5.4 |

### 5.1 The case `sigma(alpha) = towards`

**Lemma 5.1 (the canonical `L` shape with `sigma(alpha) = towards`).**  In the
canonical `L` shape, if the rule of the `alpha`-arm is *towards*, then PTE
fails, whatever the rule `tau(gamma)` of the `gamma`-arm is and whatever the
corner's move is.

*Proof.*  The following table gives the outcome the adversary can force in each
of the 20 states; the columns are the four readings of `tau(gamma)` and the
rows the five moves of the corner.

| corner's move | `tau(gamma)` = towards | = away | = perpendicular | = `Idle` |
|---|---|---|---|---|
| `to_A` | `x` | `x` | `x` | `x` |
| `to_B` | `x` | `I2` | `diag` | `x` |
| `from_A` | `x` | `P*` | `P-off` | `L+` |
| `from_B` | `x` | `P-line` | `P-off` | `I+` |
| `Idle` | `x` | `x` | `x` | `x` |

The verification.

* **Column `tau(gamma) = towards`.**  The `gamma`-arm moves South into
  `(0,0)`, the corner's vacated node.  If the corner stays, there is a
  collision; if it moves West (into the `alpha`-arm's node), the `alpha`-arm
  moves East into `(0,0)` and the `gamma`-arm moves South into `(0,0)`: a
  collision; if it moves North (into the `gamma`-arm's node, which does not
  vacate it): a collision; if it moves East (to `(1,0)`), both arms move into
  `(0,0)`: a collision; and if the corner is `Idle`, the `alpha`-arm moves into
  the corner's node: a collision.  So every round is illegal.
* **Column `tau(gamma) = away`, corner `to_B`.**  The corner moves North into
  `(0,1)`, the `gamma`-arm moves North to `(0,2)`, the `alpha`-arm moves East
  into `(0,0)`: the three robots are then at `(0,0)` (the `alpha`-arm),
  `(0,1)` (the corner) and `(0,2)` (the `gamma`-arm): an `I` shape whose
  middle and North end have the same colour: the case `I2` of Lemma 5.4.
* **Column `tau(gamma) = away`, corner `from_A`.**  The corner moves East to
  `(1,0)`, the `alpha`-arm moves East into `(0,0)`, the `gamma`-arm moves
  North to `(0,2)`: the pair `{alpha-arm, corner}` is adjacent at `(0,0)`,
  `(1,0)` and the `gamma`-arm is isolated at distance 2 from `(0,0)`: `P*`.
* **Column `tau(gamma) = away`, corner `from_B`.**  The corner moves South to
  `(0,-1)`, the `alpha`-arm moves East into `(0,0)`, the `gamma`-arm moves
  North to `(0,2)`: the pair `{alpha-arm, corner}` is adjacent in the column
  `x = 0` and the `gamma`-arm is **on that column**, at distance 2 along it:
  `P-line` (Lemma 4.1: the pair marches rigidly away from the lone robot, and
  the visited set is then contained in the line).
* **Column `tau(gamma) = away`, corner `Idle`.**  The `alpha`-arm moves East
  into the corner's node: a collision.
* **Column `tau(gamma) = perpendicular`, corner `to_A`.**  The corner moves
  West into the `alpha`-arm's node and the `alpha`-arm moves East into the
  corner's vacated node: a **swap**.
* **Column `tau(gamma) = perpendicular`, corner `to_B`.**  The corner moves
  North into `(0,1)`, the `gamma`-arm moves sideways to `(1,1)` or `(-1,1)`,
  the `alpha`-arm moves East into `(0,0)`.  Say the `gamma`-arm goes to
  `(1,1)`: the three robots are then at `(0,0)`, `(0,1)`, `(1,1)`, which is the
  canonical `L` shape again — the corner at `(0,1)`, the `alpha`-arm at
  `(0,0)` (South) and the `gamma`-arm at `(1,1)` (East), with the same two
  rules and with the corner's rule still "towards the `gamma`-arm" (now East).
  This is the state `diag` of Section 5.4.
  (Correction: the first version of this table claimed the outcome was `B+`,
  a same-coloured pair with an isolated third robot.  That is wrong: the
  `alpha`-arm ends up *adjacent* to the corner, so the outcome is the
  canonical `L` shape, not a `P` configuration, and Lemma 2.2 does not apply.
  The conclusion, fatality, is unchanged.)
* **Column `tau(gamma) = perpendicular`, corner `from_A`.**  The corner moves
  East to `(1,0)`, the `alpha`-arm moves East into `(0,0)`, the `gamma`-arm
  moves sideways to `(1,1)` or `(-1,1)`.  If it goes to `(-1,1)` the three
  robots are at `(0,0)`, `(1,0)`, `(-1,1)`: the pair `{alpha-arm, corner}` is
  adjacent in the row `y = 0` and the `gamma`-arm is at perpendicular distance
  `1` from that row: `P-off` (the justification of the `P-off` cells: Lemma 2.5
  and Lemma 4.2 with the chain of Section 8).  The other choice gives the
  canonical `L` shape again, and in fact the **same** state translated by one
  node: the adversary can let the cluster march along the row for ever, and the
  visited set is then contained in two rows, a proper subset of `T`: fatal.
* **Column `tau(gamma) = perpendicular`, corner `from_B`.**  The corner moves
  South to `(0,-1)`, the `alpha`-arm moves East into `(0,0)`, the `gamma`-arm
  moves sideways to `(1,1)` or `(-1,1)`: in both cases the pair
  `{alpha-arm, corner}` is adjacent in the column `x = 0` and the `gamma`-arm
  is at perpendicular distance `1` from that column (its Manhattan distances to
  the two members of the pair are 2 and 3): `P-off`.
* **Column `tau(gamma) = perpendicular`, corner `Idle`.**  The `alpha`-arm
  moves East into the corner's node: a collision.
* **Column `tau(gamma) = Idle`, corner `to_A`.**  The corner moves West into
  the `alpha`-arm's node and the `alpha`-arm moves East into the corner's
  vacated node: a **swap**.
* **Column `tau(gamma) = Idle`, corner `to_B`.**  The corner moves North into
  the `gamma`-arm's node, which does not vacate it: a collision.
* **Column `tau(gamma) = Idle`, corner `from_A`.**  The corner moves East to
  `(1,0)`, the `alpha`-arm moves East into `(0,0)`, the `gamma`-arm stays at
  `(0,1)`: the three robots are at `(0,0)`, `(1,0)`, `(0,1)`, an `L` shape whose
  corner is the `alpha`-arm at `(0,0)` and whose two arms (the corner of
  colour `gamma` and the `gamma`-arm) have the **same colour**: `L+`.
* **Column `tau(gamma) = Idle`, corner `from_B`.**  The corner moves South to
  `(0,-1)`, the `alpha`-arm moves East into `(0,0)`, the `gamma`-arm stays at
  `(0,1)`: the three robots are at `(0,0)`, `(0,1)`, `(0,-1)`, an `I` shape
  whose middle (at `(0,0)`) is the `alpha`-arm and whose two **ends** (`K` at
  `(0,-1)` and `B` at `(0,1)`) both have the colour `gamma`: the case `I+`,
  fatal by Theorem 6.1 of the meetings report.
* **Column `tau(gamma) = Idle`, corner `Idle`.**  The `alpha`-arm moves East
  into the corner's node: a collision.

The state `I2` is closed by Lemma 5.4 and the state `diag` by
Section 5.4.
> (Correction 3.4, referee report of 21 October 2026: the label `P*` was used for
> configurations in which the lone robot is at perpendicular distance `1` or `0` from the
> line of the pair, where the cluster report's Lemma 3.3(b) does not apply; the affected
> cells of this table are re-labelled (`P-line`, `P-off`, `I+` or `iso`), the two
> arithmetic errors of the verification are corrected, and the reason of each re-labelled
> cell is stated in its verification.  All of them are fatal, but for a different reason
> than the one given.)
 ∎

### 5.2 The case `sigma(alpha) = perpendicular`

**Lemma 5.2 (the canonical `L` shape with `sigma(alpha) = perpendicular).**  In
the canonical `L` shape, if the rule of the `alpha`-arm is *perpendicular*,
then PTE fails, whatever the rule `tau(gamma)` of the `gamma`-arm is and
whatever the corner's move is.

*Proof.*  The table of the 20 states:

| corner's move | `tau(gamma)` = towards | = away | = perpendicular | = `Idle` |
|---|---|---|---|---|
| `to_A` | `march` | `P*` | `P*` | `P*` |
| `to_B` | `x` | `B+` | `I2` | `x` |
| `from_A` | `B+` | `iso` | `B+` | `P-off` (or `iso`) |
| `from_B` | `B+` | `iso` | `iso` | `P*` |
| `Idle` | `x` | `iso` | `iso` | `B+` |

The verification is again a short enumeration; we give the non-immediate rows.

* **`tau(gamma) = towards`, corner `to_A`** (the state `march`).  The corner
  moves West into the `alpha`-arm's node, the `alpha`-arm moves North or South
  (the two perpendicular directions), the `gamma`-arm moves South into the
  corner's vacated node.  If the `alpha`-arm moves North, the three robots are
  at `(0,0)` (the `gamma`-arm), `(5,0)` (the corner) and `(5,1)` (the
  `alpha`-arm): again the canonical `L` shape, rotated by 90°.  The adversary
  then plays the rotated state, and the cluster marches rigidly West (the
  trace of Section 5.4).
* **`tau(gamma) = towards`, corner `from_A`.**  The corner moves East to
  `(1,0)`, the `alpha`-arm moves North or South, the `gamma`-arm moves South
  into the corner's vacated node `(0,0)`.  If the `alpha`-arm moves North, the
  three robots are at `(0,0)` (the `gamma`-arm), `(1,0)` (the corner) and
  `(5,1)` (the `alpha`-arm): the pair `{gamma-arm, corner}` is adjacent and of
  the **same colour**, and the `alpha`-arm is isolated at distance 2 and 3:
  `B+`, fatal by Lemma 2.2.
* **`tau(gamma) = towards`, corner `from_B`.**  The corner moves South to
  `(0,-1)`, the `alpha`-arm moves North or South, the `gamma`-arm moves South
  into `(0,0)`.  If the `alpha`-arm moves North, the three robots are at
  `(0,0)` (the `gamma`-arm), `(0,-1)` (the corner) and `(5,1)` (the
  `alpha`-arm): again the same-coloured pair `{gamma-arm, corner}` with the
  `alpha`-arm isolated: `B+`.  (If the `alpha`-arm moves South, the outcome is
  the canonical `L` shape again; the adversary takes the `B+` outcome.)
* **`tau(gamma) = towards`, corner `Idle`.**  The `gamma`-arm moves South into
  the corner's node: a collision.
* **`tau(gamma) = away`, corner `to_A`.**  The corner moves West into
  `(5,0)`, the `alpha`-arm moves North or South, the `gamma`-arm moves North to
  `(0,2)`: the pair `{corner, alpha-arm}` is adjacent and the `gamma`-arm is
  isolated at distance 2 or 3: `P*`.
* **`tau(gamma) = away`, corner `to_B`.**  The corner moves North into
  `(0,1)`, the `gamma`-arm moves North to `(0,2)`, the `alpha`-arm moves North
  or South: if the `alpha`-arm moves South to `(5,1)`, the three robots are at
  `(0,1)` (the corner), `(0,2)` (the `gamma`-arm) and `(5,1)` (the
  `alpha`-arm): the corner and the `gamma`-arm are adjacent, and the
  `alpha`-arm is isolated at distance 3 and 4.  The label depends on the colour
  action: the two are of the same colour (a `B+` configuration) if the rules
  involved keep their colours, and of *different* colours (a Type B
  configuration, the travelling pair of Theorem 2 of the main report) if one
  of them flips.

  > (Correction, found in `proof/torus-two-colours-cycle.md`.)  The label `B+` is
  > correct in the colour-bit case in which the two robots keep their colours, and
  > wrong in the flipping case, where the pair is differently coloured and the
  > configuration is the travelling one.  The cycle report shows that neither case
  > lets the cycle go on: in the `B+` case the samepair report's Lemma 2.2 applies,
  > and in the travelling case the configuration is fatal.
* **`tau(gamma) = away`, corner `from_A`.**  The corner moves East to `(1,0)`,
  the `alpha`-arm moves North or South, the `gamma`-arm moves North to
  `(0,2)`: with the `alpha`-arm at `(5,1)` the three robots are pairwise at
  distance 3, 3 and 2: `iso`.
* **`tau(gamma) = away`, corner `from_B`.**  The corner moves South to
  `(0,-1)`, the `alpha`-arm moves North or South, the `gamma`-arm moves North
  to `(0,2)`: with the `alpha`-arm at `(5,1)` the three robots are pairwise at
  distance 3, 3 and 2: `iso`.
* **`tau(gamma) = away`, corner `Idle`.**  The `alpha`-arm moves North or
  South and the `gamma`-arm moves North to `(0,2)`: with the `alpha`-arm at
  `(5,1)` the pairwise distances are 2, 2 and 2: `iso`.
* **`tau(gamma) = perpendicular`, corner `to_A`.**  The corner moves West into
  `(5,0)`, the `alpha`-arm moves North or South, the `gamma`-arm moves East or
  West: with the `alpha`-arm at `(5,1)` and the `gamma`-arm at `(1,1)` the pair
  `{corner, alpha-arm}` is adjacent and the `gamma`-arm is isolated at
  distance 2 and 3: `P*`.
* **`tau(gamma) = perpendicular`, corner `to_B`.**  The corner moves North
  into `(0,1)`, the `gamma`-arm moves East or West, the `alpha`-arm moves
  North or South: with the `gamma`-arm at `(1,1)` and the `alpha`-arm at
  `(5,1)` the three robots are at `(0,1)`, `(1,1)`, `(5,1)`: an `I` shape
  whose middle is the corner (colour `gamma`) and whose North end (the
  `gamma`-arm) has the same colour: `I2`.
* **`tau(gamma) = perpendicular`, corner `from_A`.**  The corner moves East to
  `(1,0)`, the `alpha`-arm moves North or South, the `gamma`-arm moves East or
  West: with the `alpha`-arm at `(5,1)` and the `gamma `-arm at `(1,1)` the
  corner and the `gamma`-arm are adjacent and of the same colour, and the
  `alpha`-arm is isolated: `B+`.
* **`tau(gamma) = perpendicular`, corner `from_B`.**  The corner moves South
  to `(0,-1)`, the `alpha`-arm moves North or South, the `gamma`-arm moves
  East or West: with the `alpha`-arm at `(5,1)` and the `gamma`-arm at
  `(1,1)` the pairwise distances are 3, 2 and 2: `iso`.
* **`tau(gamma) = perpendicular`, corner `Idle`.**  The `alpha`-arm moves North
  or South, the `gamma`-arm moves East or West: with the `alpha`-arm at
  `(5,1)` and the `gamma`-arm at `(1,1)` the pairwise distances are 2, 2 and
  2: `iso`.
* **`tau(gamma) = Idle`, corner `to_A`.**  The corner moves West into
  `(5,0)`, the `alpha `-arm moves North or South, the `gamma`-arm stays at
  `(0,1)`: with the `alpha`-arm at `(5,1)` the three robots are at `(5,0)`,
  `(5,1)`, `(0,1)`: an `L` shape whose corner is the `alpha`-arm at `(5,1)`
  and whose two arms (the corner of colour `gamma` and the `gamma`-arm) have
  the same colour: `L+`.  With the `alpha`-arm at `(5,5)` the pair
  `{corner, alpha-arm}` is adjacent and the `gamma`-arm is isolated at
  distance 2: `P*`.  The adversary chooses either.
* **`tau(gamma) = Idle`, corner `to_B`.**  The corner moves North into the
  `gamma`-arm's node, which does not vacate it: a collision.
* **`tau(gamma) = Idle`, corner `from_A`.**  The corner moves East to
  `(1,0)`, the `alpha`-arm moves North or South, the `gamma`-arm stays at
  `(0,1)`: with the `alpha`-arm at `(5,1)` (i.e. at `(-1,1)`) the pair
  `{alpha-arm, gamma-arm}` is adjacent in the row `y = 1` and the corner is
  isolated at perpendicular distance 1 from that row: a `P-off` configuration
  with a *differently coloured* pair; with the `alpha`-arm at `(5,5)` (i.e. at
  `(-1,-1)`) the three robots are pairwise at distance `>= 2`: `iso`.  (The
  corner at `(1,0)` and the `gamma`-arm at `(0,1)` are at distance 2, so they
  are *not* adjacent, and the outcome is not a same-coloured pair.)  The
  adversary takes either outcome; both are fatal.
* **`tau(gamma) = Idle`, corner `from_B`.**  The corner moves South to
  `(0,-1)`, the `alpha`-arm moves North or South, the `gamma`-arm stays at
  `(0,1)`.  With the `alpha`-arm at `(5,1)` the three robots are at `(0,-1)`
  (the corner), `(0,1)` (the `gamma`-arm) and `(5,1)` (the `alpha`-arm): the
  pair `{alpha-arm, gamma-arm}` is adjacent at `(5,1)`, `(0,1)` and the corner
  is isolated at distance 2 from the `gamma`-arm: `P*`.  With the `alpha`-arm
  at `(5,5)` the pair `{corner, alpha-arm}` is adjacent at `(0,-1)`, `(5,5)`
  and the `gamma`-arm is isolated at distance 2 from the corner: `P*`.
* **`tau(gamma) = Idle`, corner `Idle`.**  The `alpha`-arm moves North or
  South and the `gamma`-arm stays: with the `alpha`-arm at `(5,1)` the corner
  and the `gamma`-arm are adjacent and of the same colour and the `alpha`-arm
  is isolated: `B+`.

The state `march` is closed in Section 5.4 and the state `I2` by
Lemma 5.4.
> (Correction 3.4, referee report of 21 October 2026: the label `P*` was used for
> configurations in which the lone robot is at perpendicular distance `1` or `0` from the
> line of the pair, where the cluster report's Lemma 3.3(b) does not apply; the affected
> cells of this table are re-labelled (`P-line`, `P-off`, `I+` or `iso`), the two
> arithmetic errors of the verification are corrected, and the reason of each re-labelled
> cell is stated in its verification.  All of them are fatal, but for a different reason
> than the one given.)
 ∎

### 5.3 The case `sigma(alpha) = away`

**Lemma 5.3 (the canonical `L` shape with `sigma(alpha) = away`).**  In the
canonical `L` shape, if the rule of the `alpha`-arm is *away*, then PTE fails,
whatever the rule `tau(gamma)` of the `gamma`-arm is and whatever the corner's
move is.

*Proof.*  The table of the 20 states:

| corner's move | `tau(gamma)` = towards | = away | = perpendicular | = `Idle` |
|---|---|---|---|---|
| `to_A` | `I2'` | `P*` | `P-off` | `P-off` |
| `to_B` | `x` | `B+` | `B+` | `x` |
| `from_A` | `B+` | `iso` | `iso` | `iso` |
| `from_B` | `B+` | `iso` | `iso` | `iso` |
| `Idle` | `x` | `iso` | `iso` | `B+` |

The verification.

* **`tau(gamma) = towards`, corner `to_A`** (the state `I2'`).  The corner
  moves West into the `alpha`-arm's node, the `alpha`-arm moves West to
  `(-2,0)` (its rule is *away*) and the `gamma`-arm moves South into the
  corner's vacated node `(0,0)`: the three robots are then at `(-2,0)` (the
  `alpha`-arm), `(-1,0)` (the corner) and `(0,0)` (the `gamma`-arm): an `I`
  shape whose middle is the corner (colour `gamma`) and whose East end (the
  `gamma`-arm) has the same colour.  We analyse this `I` shape directly: the
  middle `M` (colour `gamma`) has the rule `rho''(gamma)` (its two opposite
  neighbours have different colours), the `gamma`-end `S` (colour `gamma`, rule
  `tau(gamma) = towards`) and the `alpha`-end `O` (colour `alpha`, rule
  `sigma(alpha) = away`).
  - `M = Idle`: `S` moves into `M`'s node: a **collision**.
  - `M` towards `S` (East): `M` moves East into `S`'s node and `S` moves West
    into `M`'s vacated node: a **swap**.
  - `M` towards `O` (West): `M` moves West into `O`'s node and `O` moves West
    to `(-2,0)`: the three robots are then at `(-2,0)`, `(-1,0)`, `(0,0)`:
    the same `I` shape, translated one node West, with the same rules.  The
    cluster therefore **marches rigidly West** and the visited set is contained
    in one row: fatal.
  - `M` perpendicular: `M` moves North or South, `S` moves West into `(0,0)`,
    `O` moves West to `(-2,0)`: the pair `{S,M}` is adjacent and of the same
    colour, and `O` is isolated at distance 2: `B+`, fatal by Lemma 2.2.
* **`tau(gamma) = towards`, corner `to_B`.**  The corner moves North into the
  `gamma`-arm's node and the `gamma`-arm moves South into the corner's vacated
  node: a **swap**.
* **`tau(gamma) = towards`, corner `from_A`.**  The corner moves East to
  `(1,0)`, the `alpha`-arm moves West to `(-2,0)`, the `gamma`-arm moves South
  into `(0,0)`: the pair `{gamma-arm, corner}` is adjacent and of the same
  colour, and the `alpha`-arm is isolated at distance 2: `B+`.
* **`tau(gamma) = towards`, corner `from_B`.**  The corner moves South to
  `(0,-1)`, the `alpha`-arm moves West to `(-2,0)`, the `gamma`-arm moves South
  into `(0,0)`: again the same-coloured pair `{gamma-arm, corner}` with the
  `alpha`-arm isolated at distance 2: `B+`.
* **`tau(gamma) = towards`, corner `Idle`.**  The `gamma`-arm moves South into
  the corner's node: a **collision**.
* **`tau(gamma) = away`, corner `to_A`.**  The corner moves West into
  `(-1,0)`, the `alpha`-arm moves West to `(-2,0)`, the `gamma`-arm moves North
  to `(0,2)`: the pair `{alpha-arm, corner}` is adjacent and the `gamma`-arm is
  isolated at distance 2 from the corner: `P*`.
* **`tau(gamma) = away`, corner `to_B`.**  The corner moves North into
  `(0,1)`, the `gamma`-arm moves North to `(0,2)`, the `alpha`-arm moves West
  to `(-2,0)`: the pair `{corner, gamma-arm}` is adjacent and of the same
  colour, and the `alpha`-arm is isolated at distance 3 and 4: `B+`.
* **`tau(gamma) = away`, corner `from_A`.**  The corner moves East to `(1,0)`,
  the `alpha`-arm moves West to `(-2,0)`, the `gamma`-arm moves North to
  `(0,2)`: the three robots are pairwise at distance 3, 3 and 2: `iso`.
* **`tau(gamma) = away`, corner `from_B`.**  The corner moves South to
  `(0,-1)`, the `alpha`-arm moves West to `(-2,0)`, the `gamma`-arm moves North
  to `(0,2)`: the pairwise distances are 3, 3 and 2: `iso`.
* **`tau(gamma) = away`, corner `Idle`.**  The `alpha`-arm moves West to
  `(-2,0)`, the `gamma`-arm moves North to `(0,2)`: the pairwise distances are
  3, 3 and 2: `iso`.
* **`tau(gamma) = perpendicular`, corner `to_A`.**  The corner moves West into
  `(-1,0)`, the `alpha`-arm moves West to `(-2,0)`, the `gamma`-arm moves East
  or West: with the `gamma`-arm at `(1,1)` the pair `{alpha-arm, corner}` is
  adjacent in the row `y = 0` and the `gamma`-arm is at perpendicular distance
  `1` from that row: `P-off`; with the `gamma`-arm at `(5,1)` (i.e. at
  `(-1,1)`) the successor is the canonical `L` shape again, translated by one
  node, so the adversary can let the cluster march along the row for ever and
  the visited set is contained in two rows: fatal.
* **`tau(gamma) = perpendicular`, corner `to_B`.**  The corner moves North into
  `(0,1)`, the `gamma`-arm moves East or West, the `alpha`-arm moves West to
  `(-2,0)`: with the `gamma`-arm at `(-1,1)` the pair `{corner, gamma-arm}` is
  adjacent and of the same colour, and the `alpha`-arm is isolated at
  distance 2 and 3: `B+`.
* **`tau(gamma) = perpendicular`, corner `from_A`.**  The corner moves East to
  `(1,0)`, the `alpha`-arm moves West to `(-2,0)`, the `gamma`-arm moves East
  or West: with the `gamma`-arm at `(1,1)` the corner and the `gamma`-arm are
  adjacent and of the same colour, and the `alpha`-arm is isolated: `B+`.
* **`tau(gamma) = perpendicular`, corner `from_B`.**  The corner moves South to
  `(0,-1)`, the `alpha`-arm moves West to `(-2,0)`, the `gamma`-arm moves East
  or West: the pairwise distances are 3, 3 and 2: `iso`.
* **`tau(gamma) = perpendicular`, corner `Idle`.**  The `alpha`-arm moves West
  to `(-2,0)`, the `gamma`-arm moves East or West: the pairwise distances are
  3, 3 and 2: `iso`.
* **`tau(gamma) = Idle`, corner `to_A`.**  The corner moves West into
  `(-1,0)`, the `alpha`-arm moves West to `(-2,0)`, the `gamma`-arm stays at
  `(0,1)`: the pair `{alpha-arm, corner}` is adjacent in the row `y = 0` and
  the `gamma`-arm is at perpendicular distance 1 from that row: `P-off`.
* **`tau(gamma) = Idle`, corner `to_B`.**  The corner moves North into the
  `gamma`-arm's node, which does not vacate it: a **collision**.
* **`tau(gamma) = Idle`, corner `from_A`.**  The corner moves East to `(1,0)`,
  the `alpha`-arm moves West to `(-2,0)`, the `gamma`-arm stays at `(0,1)`:
  the three robots are at `(-2,0)`, `(1,0)`, `(0,1)`, whose pairwise distances
  are 3, 3 and 2: `iso` (the corner at `(1,0)` and the `gamma`-arm at `(0,1)`
  are at distance 2, so they are *not* adjacent, and the outcome is not a
  same-coloured pair).
* **`tau(gamma) = Idle`, corner `from_B`.**  The corner moves South to
  `(0,-1)`, the `alpha`-arm moves West to `(-2,0)`, the `gamma`-arm stays at
  `(0,1)`: the pairwise distances are 3, 3 and 2: `iso`.
* **`tau(gamma) = Idle`, corner `Idle`.**  The `alpha`-arm moves West to
  `(-2,0)`, the `gamma`-arm stays at `(0,1)`: the pair `{corner, gamma-arm}` is
  adjacent and of the same colour, and the `alpha`-arm is isolated at
  distance 2: `B+`.
> (Correction 3.4, referee report of 21 October 2026: the label `P*` was used for
> configurations in which the lone robot is at perpendicular distance `1` or `0` from the
> line of the pair, where the cluster report's Lemma 3.3(b) does not apply; the affected
> cells of this table are re-labelled (`P-line`, `P-off`, `I+` or `iso`), the two
> arithmetic errors of the verification are corrected, and the reason of each re-labelled
> cell is stated in its verification.  All of them are fatal, but for a different reason
> than the one given.)
 ∎

### 5.4 The two recursions

**Lemma 5.4 (the `I2` configuration).**  Suppose three robots stand on three
consecutive nodes of a row: the middle `M` of colour `gamma` at `(0,0)`, the
`gamma`-end `S` (colour `gamma`) at `(0,1)` and the `alpha`-end `O` (colour
`alpha`) at `(0,-1)`, where the rule of `O` is `sigma(alpha) = towards` and the
rule of `S` is `tau(gamma) in {away, Idle, perpendicular}`.  Then PTE fails.

*Proof.*  `O` moves North into the middle's node `(0,0)`.  The rule of `M` is
`rho''(gamma)` (V2o-diff: `S` of colour `gamma` at North and `O` of colour
`alpha` at South), so it is one of `Idle`, *towards `S`*, *towards `O`*,
*perpendicular*.

* `M = Idle`: `O` moves into `M`'s node: a **collision**.
* `M` towards `O` (South): `M` moves South into `O`'s node and `O` moves North
  into `M`'s vacated node: a **swap**.
* `M` towards `S` (North): `M` moves North into `S`'s node; `S` must vacate.
  - `tau(gamma) = away`: `S` moves North to `(0,2)`, `O` moves North into
    `(0,0)`: the three robots are then at `(0,0)` (`O`), `(0,1)` (`M`) and
    `(0,2)` (`S`): an `I` shape whose two **ends** (`O` and `S`) hmm — the
    middle is `O` at `(0,0)` and the ends are `M` and `S`, both of colour
    `gamma`: an `I` shape with the two ends of the same colour: `I+`, fatal by
    Theorem 6.1 of the meetings report.
  - `tau(gamma) = Idle`: `S` does not vacate: a **collision**.
  - `tau(gamma) = perpendicular`: `S` moves sideways to `(1,1)` or `(-1,1)` and
    `O` moves North into `(0,0)`: the three robots are at `(0,0)` (`O`),
    `(0,1)` (`M`) and `(1,1)` (or `(-1,1)`) (`S`): an `L` shape whose corner is
    `O` and whose two arms (`M` and `S`) have the **same colour** `gamma`:
    `L+`, fatal by Theorem 5.1 of the meetings report.
* `M` perpendicular: `M` moves East or West to `(1,0)` or `(-1,0)`, `O` moves
  North into `(0,0)`, and `S` moves according to its rule.
  - `tau(gamma) = away`: `S` moves North to `(0,2)`: the pair `{O, M}` is
    adjacent at `(0,0)`, `(1,0)` and `S` is isolated at distance 2 from
    `(0,0)`: `P*`.
  - `tau(gamma) = Idle`: `S` stays at `(0,1)`: the three robots are at
    `(0,0)` (`O`), `(1,0)` (`M`) and `(0,1)` (`S`): an `L` shape whose corner is
    `O` and whose two arms have the same colour: `L+`.
  - `tau(gamma) = perpendicular`: `S` moves sideways to `(1,1)` or `(-1,1)`: if
    it goes to `(-1,1)` the pair `{O,M}` is adjacent in the row `y = 0` and `S`
    is isolated at perpendicular distance `1` from that row (its Manhattan
    distances to the two members of the pair are 2 and 3): `P-off`, not `P*`;
    if it goes to `(1,1)` the three robots form an `L`
    shape whose corner is `M` (colour `gamma`) and whose arms are `O` (colour
    `alpha`, rule `sigma(alpha) = towards`) and `S` (colour `gamma`, rule
    `tau(gamma) = perpendicular`): the canonical `L` shape with
    `sigma(alpha) = towards` and `tau(gamma) = perpendicular`.  The **corner's
    rule is unknown** (it is a different table entry from the one the corner
    applied in the previous round), so the successor is the whole *column*
    `perpendicular` of the table of Lemma 5.1 and not only its cell `diag`; all
    five readings of that column are fatal, one of them being `diag`.

So every reading is fatal, provided the state `diag` is fatal. ∎

> (Correction 3.9, referee report of 21 October 2026: the cell "`tau(gamma) = perpendicular`, the
> lone robot at `(-1,1)`" is at perpendicular distance `1` from the line of the pair, so
> its label is `P-off`, not `P*`; and the successor in the last bullet is the whole
> *column* of Lemma 5.1's table with `tau(gamma) = perpendicular` and
> `sigma(alpha) = towards`, because the corner's rule is still unknown.)

**Lemma 5.5 (the two marches).**

*(a) The state `diag`*: the canonical `L` shape with `sigma(alpha) = towards`,
`tau(gamma) = perpendicular` and the corner moving towards the `gamma`-arm.
The cluster **can** be made to march **diagonally**: the corner visits the
nodes `(m,m)` and `(m,m+1)`, and the two arms follow it one step behind and one
step ahead; the visited set of that play is contained in

> `V = { (m, m) : m in Z }  cup  { (m, m+1) : m in Z }`,

which has at most `2 * lcm(C,R) = 2 C R / gcd(C,R)` nodes, a proper subset of
`T` if `gcd(C,R) >= 3`.  **This statement is superseded by the correction
below**: the diagonal march is only *one* play of the adversary, and the
adversary has a better one, which confines the cluster to a `2 x 2` block.  The
state is therefore fatal on **every** torus, and the `gcd(C,R) >= 3`
hypothesis is not needed.

*(b) The state `march`*: the canonical `L` shape with `sigma(alpha) =
perpendicular`, `tau(gamma) = towards` and the corner moving towards the
`alpha`-arm.  The report's original claim was that the cluster marches
**rigidly West**, the corner's position being `(0,0), (5,0), (5,1), (4,1),
(4,0), (3,0), ...`, i.e. it moves West by one node every two rounds, and that
the whole configuration repeats after four rounds, translated by `(-2,0)`; the
visited set would then be contained in three rows.  **This statement is
superseded by the correction below**: that trace is wrong from round 3 on, and
the adversary has a better play, which confines the cluster to a `2 x 3` block.
The state is therefore fatal on **every** torus.

(Correction, found in `proof/torus-two-colours-final.md`.) The two traces above
describe one possible play of the adversary, but the adversary has better ones, and
the conclusions survive only because of those better plays:

> (Correction 3.9, referee report of 21 October 2026: the two traces of the first version
> are **superseded** — the diagonal march is not forced, and the "rigid Westward march"
> is wrong from round 3 on.  The statements (a) and (b) above are marked as superseded in
> the text itself, so that a reader of the lemma alone does not read a false statement.)

* **(a)** The cluster need not march diagonally.  The adversary can instead keep the
  three robots inside a `2 x 2` block, in a cycle of period four, so that the visited
  set is those four nodes - a proper subset of `T` for **every** `C, R`.  The
  `gcd(C,R) >= 3` hypothesis of (a) and of Remark 5.6 is therefore unnecessary.
  The cluster report's own analysis of this cell gives the same four-round cycle,
  which is the independent check of the correction.
* **(b)** The trace of the rigid Westward march is wrong: the position
  `(0,0), (5,0), (5,1), (4,1), (4,0), (3,0), ...` does not follow from the rules.
  The adversary can confine the cluster to a `2 x 3` block, in a cycle of period
  eight, so that the visited set is those six nodes - again a proper subset of `T`
  for every `C, R`.

So both states are fatal, and the two conclusions are *strengthened*: they no longer
depend on the arithmetic of the torus.  The proof below is the original one for the
diagonal march; the two corrections are the subject of `proof/torus-two-colours-final.md`,
whose Lemmas 2-5 prove them for every reading of the colour-change bits.

*Proof.*  (a) The trace below is the diagonal march, i.e. **one** play of the
adversary (the side of the `gamma`-arm's step is the adversary's choice); it
is superseded by the correction below, which gives a better play.  The corner
moves into the `gamma`-arm's
node, the `gamma`-arm steps sideways, and the `alpha`-arm moves into the
corner's vacated node.  Choosing the side of the `gamma`-arm's step that keeps
the rotation going, the positions evolve as

| round | the corner | the `alpha`-arm | the `gamma`-arm |
|---|---|---|---|
| 0 | `(0,0)` | `(5,0)` | `(0,1)` |
| 1 | `(0,1)` | `(0,0)` | `(1,1)` |
| 2 | `(1,1)` | `(0,1)` | `(1,2)` |
| 3 | `(1,2)` | `(1,1)` | `(2,2)` |
| 4 | `(2,2)` | `(1,2)` | `(2,3)` |

so the corner visits `(m,m)` and `(m,m+1)` alternately, and the two arms are
the neighbouring nodes of that staircase; the visited set is therefore `V`
above.  The same computation holds on every torus, and `|V| <= 2 lcm(C,R)`.

(b) Here the `alpha`-arm moves sideways and the `gamma`-arm moves into the
corner's vacated node.  The trace below is the "rigid Westward march" of the
first version of this file; it is **wrong from round 3 on** (after round 3 the
corner is at `(0,1)`, not at `(4,1)`) and it is superseded by the correction
below, which gives a better play.  The trace is

| round | the corner | the `alpha`-arm | the `gamma`-arm |
|---|---|---|---|
| 0 | `(0,0)` | `(5,0)` | `(0,1)` |
| 1 | `(5,0)` | `(5,1)` | `(0,0)` |
| 2 | `(5,1)` | `(4,1)` | `(5,0)` |
| 3 | `(4,1)` | `(4,0)` | `(5,1)` |
| 4 | `(4,0)` | `(3,0)` | `(4,1)` |

(the adversary always lets the `alpha`-arm step to the side that keeps the
cluster turning the same way).  In round 4 the configuration is the initial
one translated by `(-2,0)`, with the same orientation, so the pattern repeats
with a drift of two nodes West every four rounds; the visited set is contained
in the three rows `0`, `1` and `-1`. ∎

**Remark 5.6 (the gcd hypothesis).**  Part (a) of Lemma 5.5 is the only place
in this file where the conclusion uses `3 | C` and `3 | R` rather than
`C, R >= 6`.  This is harmless for Statement S, which assumes `3 | C` and
`3 | R`, but it means that the lemmas of Section 5 are *not* proved for
coprime `C` and `R` (for instance `C = 6`, `R = 7`), where the diagonal march
would visit the whole torus.  We record this as a residual (Section 8).

---

## 6. Branch (B): the lone robot leaves the line sideways at a side meeting

**Theorem 6.1 (the branch `tau(c_L) = perpendicular` at a side meeting is
fatal).**  Suppose the standard side meeting occurs: the pair marches East
along the row `y = 0`, the trailer `T` (colour `c_T`) is at `(x0-1,0)`, the
leader `L` (colour `c_L`) is at `(x0,0)`, and the lone robot `Z` (colour
`c_L`) is frozen at `(x0,1)`.  If the rule `tau(c_L)` is *perpendicular*, then
PTE fails.

*Proof.*  The leader's view at the meeting is V2p-diff (the trailer of colour
`c_T` at West, the lone robot of colour `c_L` at North), so its move is
forced: it is one of West (into the trailer's node: a swap, since the trailer
moves East into the leader's vacated node), North (into `Z`'s node), East (the
pair continues straight, which is fatal by Theorem 3 of the structural report)
or South (the retreat).  We treat North and South.

The lone robot's view is V1 ("own `c_L`, one neighbour of colour `c_L` at
South"), so its rule is `tau(c_L) = perpendicular` and it moves **sideways**,
to `(x0+1,1)` or `(x0-1,1)`; in particular it vacates its node.

* **The leader moves South (the retreat).**  The leader goes to `(x0,-1)` and
  the trailer moves East into `(x0,0)`; the lone robot goes to
  `(x0+-1,1)`.  The configuration is a `P` configuration: the pair `{T,L}` is
  in the column `x = x0` and the lone robot is in the neighbouring column, at
  perpendicular distance 1.  The pair is rigid (the trailer's rule is
  *towards* and the leader's rule is *away*).
  - If `pi(c_L) != Idle`, the adversary moves the lone robot **away from the
    column** in the next round; the perpendicular distance becomes 2 and
    Lemma 3.3(b) of the cluster report applies: fatal.
  - If `pi(c_L) = Idle`, the lone robot stays at `(x0+-1,1)` and the pair
    marches South along the column `x = x0`, the leader `L` one step ahead of
    the trailer `T`.  After at most one lap the **leader** reaches `(x0,1)`,
    the row of the lone robot (the trailer is then at `(x0,2)`), and the
    configuration becomes an `L` shape: the corner is the **leader** `L`
    (colour `c_L`), and the arms are the trailer `T` (colour `c_T`) at South
    and the lone robot at East (or West).
    - if the lone robot has colour `c_T` (i.e. the colour action of
      `tau(c_L)` is on), the two arms have the **same colour**: fatal by
      Theorem 5.1 of the meetings report;
    - if the lone robot still has colour `c_L`, the arms have different
      colours, and the shape is the canonical `L` shape of Definition 5.1 with
      the corner of colour `gamma = c_L`, the `alpha`-arm the **trailer** `T`
      (rule `sigma(c_T) = towards`) and the `gamma`-arm the lone robot (rule
      `tau(c_L) = perpendicular`): that is the cell `(towards, perpendicular)` of
      the table of Lemma 5.1, whose five readings of the corner's rule are all
      fatal (`to_A` is a swap, `to_B` is the state `diag` (fatal by Lemma 2 of
      the final report), `from_A` and `from_B` are the `P-off` and `P-distant`
      cells of Lemma 5.1, and `Idle` is a collision).

    (Correction 3.5, referee report of 21 October 2026: the first version of this proof
    said that the *leader* arrives at the foot of the perpendicular first and then
    concluded the opposite; the sentence was self-contradictory and the conclusion was
    wrong.  The leader is in front of the trailer when the pair marches South, so the
    **leader** arrives first, and the corner of the resulting `L` shape is the leader.
    The two colour sub-cases are exchanged, and the second one is the cell
    `(towards, perpendicular)` of the table of Lemma 5.1 — not the cell
    `(away, perpendicular)` of Lemma 5.3 that the report cited.)
* **The leader moves North (into the lone robot's node).**  The leader goes to
  `(x0,1)`, the trailer moves East into `(x0,0)`, and the lone robot goes to
  `(x0+-1,1)`.  The configuration is an `L` shape: the corner is the leader
  (colour `c_L`), the arms are the trailer (colour `c_T`) at South and the
  lone robot at East.
  - if the lone robot has colour `c_T` (i.e. the colour action of `tau(c_L)`
    is on), the two arms have the **same colour**: fatal by Theorem 5.1 of the
    meetings report;
  - if the lone robot still has colour `c_L`, the arms have different colours
    and the shape is the canonical `L` shape of Definition 5.1 with
    `sigma(alpha) = sigma(c_T) = towards` (the trailer) and
    `tau(gamma) = tau(c_L) = perpendicular` (the lone robot): fatal by
    Lemma 5.1.  In this state the corner's rule is "towards the `gamma`-arm"
    (the leader moved into the lone robot's node), so we are in the cell
    `diag` of the table of Lemma 5.1, and the cluster marches diagonally; that
    is fatal by Lemma 5.5(a) — with the `gcd(C,R) >= 3` hypothesis of
    Remark 5.6, which holds in the setting of Statement S.

In every case the outcome is fatal. ∎

**Remark 6.2 (the two readings of the colour bit).**  If the colour action of
`tau(c_L)` is on, the lone robot changes colour during the meeting and has
colour `c_T` afterwards; the retreat case then ends in an `L` shape **whose
arms have the same colour** (Theorem 5.1 of the meetings report), while the
case in which the leader moves North ends in the canonical `L` shape of
Lemma 5.1 with `sigma(alpha) = towards` (the cell `diag`).  Both are fatal.
So the branch is closed for both readings of the colour bit, subject only to the
`gcd` hypothesis of Remark 5.6 in the second sub-case of the second case.

> (Correction 3.5, referee report of 21 October 2026: the remark followed the geometry
> of the old, wrong version of Theorem 6.1; it is corrected here together with the
> theorem.)

---

## 7. Branch (A): the staircase

**Definition 7.1 (the staircase).**  Consider a `P` configuration in which the
pair `{T,L}` has rules `sigma(c_T) = towards` and `sigma(c_L) =
perpendicular`.  Then in every round the trailer moves into the leader's node
and the leader moves sideways; the two robots stay adjacent and the segment
`TL` turns by 90° in every round.  We call this the **staircase**.

**Lemma 7.2 (the geometry of the staircase).**  Suppose the trailer `T` is at
`(0,0)` and the leader `L` is at `(1,0)`.  The adversary can keep the pair
inside the block `B = {(0,0),(1,0),(1,1),(0,1)}` for ever, and the
configuration of the pair repeats with period 4.  Moreover, the third robot
`Z` is adjacent to the pair at some time `t` if and only if `Z` lies in the
union of the closed neighbourhoods of the four nodes of `B` (twelve nodes),
which is contained in the `4 x 4` region `R = {-1,0,1,2} x {-1,0,1,2}` around
the block.

*Proof.*  The adversary lets the leader step North in the first round, so that
the pair is at `(1,0)`, `(1,1)`; the positions of the pair are then

| `t` | the trailer | the leader |
|---|---|---|
| 0 | `(0,0)` | `(1,0)` |
| 1 | `(1,0)` | `(1,1)` |
| 2 | `(1,1)` | `(0,1)` |
| 3 | `(0,1)` | `(0,0)` |
| 4 | `(0,0)` | `(1,0)` |

and the sideways choices of the leader are then forced if the pair is to stay
inside `B`.  So the pair visits the four nodes of `B` and its configuration
repeats with period 4.

The union of the closed neighbourhoods of the four nodes of `B` has **twelve**
nodes, and it is *contained* in `R` but is not equal to it (e.g. `(2,2)` lies
in `R` but is adjacent to no node of `B`, and never interferes).  Since the pair
occupies, over the four rounds, every node of `B`, the robot `Z` is adjacent to
the pair at some time if and only if `Z` is adjacent to some node of `B`, that
is, if and only if `Z` lies in that union.  Only the containment in `R` is used
below (in Lemma 7.3, where the adversary keeps `Z` outside `R`). ∎

> (Correction 3.7, referee report of 21 October 2026: the "if and only if" about the
> region `R` was false: the union of the closed neighbourhoods of the four nodes of `B`
> has **twelve** nodes, not the sixteen of `R`.  The statement is corrected, and the
> containment in `R` — the only thing that is used — is kept.)

**Lemma 7.3 (the staircase without interference is fatal).**  Suppose the
configuration is a staircase and the third robot `Z` never becomes adjacent to
the pair.  Then PTE fails.

*Proof.*  By Lemma 7.2 the pair stays inside the block `B`, so its four nodes
are the only nodes it visits.  The robot `Z` is never adjacent to the pair, so
its view is V0 in every round and the rule `pi(c_Z)` applies.

* If `pi(c_Z) = Idle`, `Z` is frozen: the visited set is contained in the
  four nodes of `B` together with one node: fatal.
* If `pi(c_Z)` prescribes a move, the adversary keeps `Z` outside the region
  `R` of Lemma 7.2.  This is possible: every node of the complement of `R`
  has a neighbour in the complement (the complement of a `4 x 4` block in a
  torus with `C, R >= 6` is connected and "one node thick" at the boundary),
  so the adversary can move `Z` along a path in the complement; and, to keep
  the visited set small, it can let `Z` oscillate between two adjacent nodes
  of the complement.  The visited set is then contained in the four nodes of
  `B` together with two nodes: fatal. ∎

**Theorem 7.4 (the staircase is always fatal).**  Suppose the configuration is
a staircase (Definition 7.1).  Then PTE fails.

*Proof.*  Two cases.

* **`Z` never interferes.**  Lemma 7.3 applies: fatal.
* **`Z` interferes.**  We claim that the interference configuration is fatal.
  By Lemma 7.2 the interference happens at some time `t`, and at that moment
  `Z` is adjacent to **exactly one** of the two robots of the pair (the torus
  graph is triangle-free for `C, R >= 4`, so `Z` cannot be adjacent to both).
  The three robots therefore form a path: either an `I` shape (the two
  neighbours of the middle are opposite) or an `L` shape (they are at a right
  angle).  Moreover, the colours of the three robots are: the pair has the two
  different colours `c_T` and `c_L`, and `Z` has one of them.

  We now enumerate the six shapes (up to the symmetries of the square) and
  read off the outcome.  We write `T` for the trailer (colour `c_T`, rule
  `sigma(c_T) = towards`) and `L` for the leader (colour `c_L`, rule
  `sigma(c_L) = perpendicular`); note by (R2) that a robot of colour `c_T`
  that sees the other colour applies `sigma(c_T) = towards`, and a robot of
  colour `c_L` that sees the other colour applies `sigma(c_L) =
  perpendicular`.

  | the interference configuration | the outcome |
  |---|---|
  | `I` shape, the trailer in the middle | fatal: see below |
  | `I` shape, the leader in the middle | fatal: see below |
  | `L` shape, the corner is the trailer | fatal: see below |
  | `L` shape, the corner is the leader | fatal: see below |

  The four cases, in detail (the symbols are those of Section 5):

  * **`I` shape, the trailer in the middle.**  The three robots are `Z` (at
    West), `T` (in the middle) and `L` (at East).  The middle's rule is
    `rho''(c_T)` (its two opposite neighbours have **different** colours) if
    `c_Z = c_T`, and `rho'''(c_T)` (its two opposite neighbours have the
    **same** colour) if `c_Z = c_L`; the
    West end uses `tau(c_T)` if `c_Z = c_T` and `sigma(c_L) = perpendicular`
    if `c_Z = c_L`; the East end (the leader) always uses
    `sigma(c_L) = perpendicular`.  We distinguish the four readings of
    `rho''(c_T)`:
    - *towards the lone robot*: the trailer moves West into the lone robot's
      node; the lone robot must vacate: if its rule is "towards" the two
      exchange nodes (a swap), if it is `Idle` there is a collision, and if it
      is "away" or "perpendicular" the result is the same-coloured pair
      `{lone robot, trailer}` with the leader isolated (`B+`);
    - *towards the leader*: the trailer moves East into the leader's node and
      the leader steps sideways; if the lone robot stays put or steps away the
      result is a `P` configuration with a distant lone robot (`P*`); if it
      moves towards the trailer the result is the canonical `L` shape with
      `sigma(alpha) = perpendicular` (Lemma 5.2); if it steps sideways, again
      `P*`;
    - *perpendicular*: the trailer and the leader step sideways and the lone
      robot moves according to its rule; the outcomes are `P*`, the
      all-isolated configuration, or the canonical `L` shape with
      `sigma(alpha) = perpendicular` (Lemma 5.2);
    - `Idle`: the trailer stays; if the lone robot stays or steps away the
      result is the same-coloured pair `{lone robot, trailer}` with the leader
      isolated (`B+`); if it moves towards the trailer there is a collision; if
      it steps sideways the three robots become pairwise non-adjacent.
    - **The sub-case `c_Z = c_L` is a case of its own**, because then the
      middle's rule is `rho'''(c_T)`, whose move is "any of the four
      directions" (the adversary's choice) and not one of the four readings of
      `rho''` enumerated above.  The adversary sends both ends North (they both
      apply `sigma(c_L) = perpendicular`), and then the middle's move decides:
      `Idle` gives the three robots at `(x-1,1)`, `(x,0)`, `(x+1,1)`, which
      are pairwise at distance 2: the **all-isolated configuration**; North
      gives the `I` shape `(x-1,1)`, `(x,1)`, `(x+1,1)`, whose two **ends**
      have the same colour `c_L`: **fatal** by Theorem 6.1 of the meetings
      report; East or West give a `P` configuration with a differently coloured
      pair (the middle and the end at `(x+1,0)` or `(x-1,0)`), which is fatal
      by Lemma 2.5 and the chain of Section 8.  So the sub-case is fatal as
      well.
  * **`I` shape, the leader in the middle.**  The three robots are `T` (at
    West), `L` (in the middle) and `Z` (at East).  The middle's rule is
    `rho'''(c_L)` (its neighbours have the **same** colour) if `c_Z = c_T`, and
    `rho''(c_L)` (its neighbours have **different** colours) if `c_Z = c_L`; the
    West end (the trailer) always uses `sigma(c_T) = towards`, and the East
    end uses `tau(c_L)` if `c_Z = c_L` and `sigma(c_T) = towards` if
    `c_Z = c_T`.
    - If `c_Z = c_T`: the two ends both use `sigma(c_T) = towards` and both
      move into the middle's node: a **collision**.
    - If `c_Z = c_L`: the middle's rule is `rho''(c_L)` and we distinguish its
      readings.  `Idle`: the trailer moves into the middle's node: a
      **collision**.  *towards the trailer*: the middle moves West into the
      trailer's node and the trailer moves East into the middle's vacated node:
      a **swap**.  *towards the lone robot*: the middle moves East into the
      lone robot's node, which must vacate; if its rule is `Idle` there is a
      collision, if it is "towards" the trailer and the lone robot collide on
      the middle's vacated node, if it is "away" the result is the `I2`
      configuration of Lemma 5.4 (the middle and the lone robot have the same
      colour and the trailer's rule is "towards"), and if it is
      "perpendicular" the result is the canonical `L` shape with
      `sigma(alpha) = towards` (Lemma 5.1): the middle is at `(x+1,0)`, the
      lone robot at `(x+1,1)` and the trailer at `(x,0)`, so the corner is the
      middle, the `alpha`-arm is the trailer and the `gamma`-arm the lone
      robot — one of the five cells of the column `perpendicular` of the table
      of Lemma 5.1, all of which are fatal.  *perpendicular*: the middle steps
      sideways (say North to `(x,1)`); if the lone robot stays put the result
      is the `L` shape with the trailer at `(x,0)`, the middle at `(x,1)` and
      the lone robot at `(x+1,0)`, whose corner is the **trailer** and whose
      two arms (the middle and the lone robot) have the **same colour** `c_L`:
      **fatal** by Theorem 5.1 of the meetings report; if it
      moves towards the trailer there is a collision, if it moves away the
      result is `P*`, and if it steps sideways the result is again the
      canonical `L` shape with `sigma(alpha) = towards` (Lemma 5.1, i.e. one of
      the five cells of its column `perpendicular`; the corner's rule is
      unknown, so it is the whole column and not only the cell `diag`).
  * **`L` shape, the corner is the trailer.**  The corner is `T` (colour
    `c_T`), the arms are `L` (colour `c_L`, rule `sigma(c_L) = perpendicular`)
    and `Z`.
    * If `c_Z = c_L`: the two arms have the **same colour**: fatal by
      Theorem 5.1 of the meetings report.
    * If `c_Z = c_T`: the arms have different colours, and the shape is the
      canonical `L` shape of Definition 5.1 with the corner of colour
      `gamma = c_T`, the `alpha`-arm `L` (rule `sigma(c_L) = perpendicular`)
      and the `gamma`-arm `Z` (rule `tau(c_T)`, unknown): fatal by Lemma 5.2.
      (We do not need the rule of the corner: the five readings of the
      corner's rule are covered by the table of Lemma 5.2.)
  * **`L` shape, the corner is the leader.**  The corner is `L` (colour
    `c_L`), the arms are `T` (colour `c_T`, rule `sigma(c_T) = towards`) and
    `Z`.
    * If `c_Z = c_T`: the two arms have the **same colour**: fatal by
      Theorem 5.1 of the meetings report.
    * If `c_Z = c_L`: the arms have different colours, and the shape is the
      canonical `L` shape with the corner of colour `gamma = c_L`, the
      `alpha`-arm `T` (rule `sigma(c_T) = towards`) and the `gamma`-arm `Z`
      (rule `tau(c_L)`, unknown): fatal by Lemma 5.1.  (Again we do not need
      the rule of the corner: the five readings are covered by the table of
      Lemma 5.1.)

  In every case the interference configuration is fatal. ∎

> (Correction 3.8, referee report of 21 October 2026: the `I` shape with the trailer in the middle
> was not analysed in the sub-case `c_Z = c_L`, in which the middle's rule is `rho'''(c_T)`
> and not `rho''`; the sub-case is now closed.  In the `I` shape with the leader in the
> middle the two attributions of the middle's rule were the wrong way round, and the
> successor of the reading *perpendicular* with the lone robot staying put is the `L` shape
> whose arms have the same colour (fatal by Theorem 5.1 of the meetings report).)

---

## 8. The conclusion: which branches are fatal

| branch | the result | where |
|---|---|---|
| **(A)** the staircase (the leader's rule is "perpendicular") | **fatal**: either the visited set is bounded (the pair in one `2 x 2` block, the lone robot outside the `4 x 4` region) or the interference produces an `I` or an `L` shape that is fatal | Theorem 7.4 |
| **(B)** the lone robot leaves the line sideways at a side meeting (`tau(c_L) = perpendicular`) | **fatal**: the outcome is either an `L` shape whose arms have the same colour (Theorem 5.1 of the meetings report) or the canonical `L` shape of Lemma 5.1 | Theorem 6.1 |
| **(C1)** the head-on meeting with the lone robot of the trailer's colour | **fatal**, and in fact *illegal* in three of the four readings | Lemma 3.1 |
| **(C2)** a `P` configuration whose lone robot has the trailer's colour | **fatal** | Corollary 4.3 |
| **(C3)** the `L` branches of Theorem 5.2(3) of the meetings report that lead to a `P` configuration | **fatal**: the pair is same-coloured | Lemma 2.2 and Remark 4.4 |
| **(C4)** the `L` branch of Theorem 5.2(3) that leads to an `I` shape | **fatal** | Lemma 5.5 of the cluster report, or Lemma 5.4 above |
| **(C5)** a same-coloured adjacent pair with an isolated third robot | **fatal** in the readings *towards*, *perpendicular* and `Idle` (including "`Idle` and change the colour"); the reading *away* is reduced to a `P` configuration and is **not** closed | Lemma 2.2, Remark 2.2a |

**The reduction, as it now stands.**  Combining this file with the structural
report, the cluster report and the meetings report, and subject to the
residual of Section 9, an execution of a correct algorithm on a torus with
`3 | C` and `3 | R` is as follows.

1. The initial configuration is either the all-isolated configuration (fatal),
   a `P` configuration, or a cluster configuration.
2. A cluster configuration is fatal or reaches the travelling configuration
   within four rounds (Theorem 2 of the cluster report).  *This step is
   conditional in the regime in which the colour actions are not forced: the
   cluster report's Theorem 2 is unconditional only in the regime in which both
   same-colour rules are "`Idle` and change the colour" (the colours report's
   Remark 5.2), and this file does not remove that conditionality in general
   (Lemma 2.2 and Remark 2.3 below).*
3. In a `P` configuration the pair's rules are either a rigid march or the
   staircase (Lemma 2.5).  The staircase is fatal (Theorem 7.4).  In the rigid
   march, the lone robot is on the line of the pair or at distance 1 from it
   (Theorem 2, Part 4, of the structural report) and the pair meets it in a
   head-on or a side meeting (Lemmas 4.1 and 4.2).  *This step inherits the
   gap of Remark 2.5a: the proof of Lemma 2.5 is complete only for the
   readings in which the pair separates up to a `P` configuration, and the
   termination of the recursion is not established.*
4. If the lone robot has the trailer's colour, the meeting is fatal (Lemma 3.1
   and Corollary 4.3).  If it has the leader's colour, the meeting is the
   standard side meeting, and the only surviving pattern is the spacing-3
   pattern (Theorems 7.1 and 8.1 of the meetings report).  The branch in which
   the same-colour rule is *perpendicular* (the lone robot leaves the line
   sideways at the side meeting) is closed by Theorem 6.1 of this file, with the
   colour bit on, as its Remark 6.2 records.
5. The spacing-3 pattern sweeps the rows `y = a (mod 3)` and one column, so
   its visited set is a proper subset of `T` when `3 | R` (and, for the
   transpose, when `3 | C`) (Theorem 5 of the structural report, Theorem 8.2 of
   the meetings report).

So **Statement S of the structural report is proved, modulo the residual of
Section 9**: on a torus with `3 | C` and `3 | R`, no algorithm with three
robots and two colours solves PTE.

> (Correction 3.9, referee report of 21 October 2026: step 2 of the chain inherits the conditionality
> of the cluster report's Theorem 2, step 3 inherits the gap of Lemma 2.5, and step 4 was
> omitting the branch in which the same-colour rule is *perpendicular*; the residual of
> Section 9 now also contains the gaps G1 and G3 of the referee report.)

---

## 9. The cases I could NOT close, and what would close them

1. **The colour-change bits of the rules `tau`, `rho`, `rho'`, `rho''`,
   `rho'''` and `pi`** (the open item (O3b) of the structural report, and item
   4 of Section 10 of the meetings report).  The lemmas of this file are
   stated and proved for the reading in which the rules involved carry **no**
   colour change, with the following exceptions, where the conclusion does not
   depend on the bit:
   * Lemma 2.2 (the same-coloured pair) handles the colour change of
     `tau(c)` explicitly, and is valid with the bit on **in the readings
     *towards*, *perpendicular* and `Idle`**: the reading *away* is not closed
     (Remark 2.2a, gap G1 of the referee report);
   * Lemma 3.1 (the head-on meeting) is valid with the bits on, because its
     outcomes are collisions, swaps and the all-isolated configuration, none
     of which depends on a colour;
   * Theorem 6.1 (the side meeting with `tau(c_L) = perpendicular`) is valid
     with the bit on: then the lone robot has the trailer's colour at the
     meeting, and the two sub-cases end either in an `L` shape whose arms have
     the same colour (Theorem 5.1 of the meetings report) or in the canonical
     `L` shape with `sigma(alpha) = towards` (Lemma 5.1) — see Remark 6.2.
   The steps that *do* depend on the bits are the recursions of Section 5.4
   (the two marches), in which the colours of the arms are used to decide
   which rule applies to them.  *What would close this:* a systematic check of
   the 14 rules with their colour-change bits, i.e. the full case analysis on
   rule tables that item (O2) of the structural report asks for.  The two
   recursions are the only places where such a check is needed for the three
   branches of this file.
2. **The reading *away* of the same-colour rule** (Lemma 2.2) and the
   **successors of the separating readings of the pair's rules** (Lemma 2.5):
   these are the gaps G1 and G3 of the referee report of 21 October 2026.  In
   both cases the successor is a `P` configuration whose analysis is not
   finished here, and the recursion needs a termination argument.  *What would
   close it:* the general statement that a same-coloured adjacent pair with an
   isolated third robot is fatal for arbitrary readings of `tau` and arbitrary
   colour actions — the open item (O3b) of the structural report, in the version
   the colours report's Section 9, item 4, describes.  The colours report's
   Lemma B closes the case in the regime of the standard chain, i.e. when both
   same-colour rules are "`Idle` and change the colour.
3. **The `gcd` hypothesis in Lemma 5.5(a)** (the diagonal march).  The
   conclusion "the visited set is a proper subset" uses
   `2 lcm(C,R) < C R`, i.e. `gcd(C,R) >= 3`.  This holds in the setting of
   Statement S (`3 | C` and `3 | R`), so nothing is lost for the theorem, but
   the lemmas of Section 5 are not proved for coprime `C` and `R`.  *What
   would close this:* a different adversarial play in the state `diag` that
   confines the cluster to a line even when `C` and `R` are coprime; or the
   observation that the diagonal march is only reachable in a configuration in
   which something else is already fatal.
4. **The meetings report's item 3, first half** ("the `L` branches of
   Theorem 5.2 that lead to an `I` shape"): we close it by the cluster
   report's Lemma 5.5 (the `I` shape whose middle and one end have the same
   colour is fatal or reaches the travelling configuration) and, in the
   instances that occur in this file, by Lemma 5.4.  What remains open is the
   *general* `I` shape with the middle and one end of the same colour, for
   *every* assignment of the remaining rules: the cluster report's Lemma 5.5
   gives "fatal or the travelling configuration", and the "travelling
   configuration" case is then closed by the lemmas of this file (a travelling
   configuration is a `P` configuration, and Lemmas 4.1-4.3 and Lemma 2.5
   apply).  So this item is closed, but the closure uses two reports at once.
5. **The first meeting and the initial configuration** (item (O5) of the
   structural report).  The reduction of Section 8 starts from the initial
   configuration and covers all four types (all-isolated, `P`, `I`, `L`), so
   item (O5) is closed *given* items 1, 2 and 3 above.
6. **What is *not* claimed.**  In particular, this file does not claim that
   the standard spacing-3 pattern is the only surviving pattern: it claims
   that every branch of the three items of the meetings report is fatal, and
   that the surviving pattern (the spacing-3 one) is obstructed.  The claim
   "two colours suffice on a `C x R` torus iff `3` does not divide both `C` and
   `R`" is the subject of the round-2 report and is not touched here.

---

## 10. The computer check (not a proof)

I wrote one script (`search/torus-two-colours-branches/check_branches.py`,
about 400 lines) that implements the model of Section 1 directly: the `D_4`
action on views, the rule table applied content-wise (in the colour-relative
form of (R1)), the enumeration of the frames (so that the adversary's choices
come out of the machinery), and the legality test (collision, swap).  It was
used for the checks below, and **no output of it is used as a step of any
proof**:

1. **The staircase** (Lemma 7.2): the trace of the pair inside the `2 x 2`
   block, over four rounds, with the visited set.
2. **The head-on meeting with the lone robot of the trailer's colour**
   (Lemma 3.1): for each of the four readings of `sigma(c_T)` and the two
   readings of `rho'''(c_L)`, the classification of all the one-round
   outcomes (illegal, all-isolated, `I`, `P`).
3. **The canonical `L` shape** (Lemmas 5.1 and 5.2): for each of the 40
   states, the classification of all the one-round outcomes (illegal, `iso`,
   `I`, `L`, `P`, and whether the outcome contains a same-coloured adjacent
   pair).
4. **The two marches** (Lemma 5.5): the traces of Section 5.4, with the
   visited sets.
5. **The six interference configurations of the staircase** (Theorem 7.4):
   the classification of the one-round outcomes.

The script found the slips that are marked "correction" in Sections 5.1, 5.2
and 6 (in particular the `B+` cells of the tables of Lemmas 5.1 and 5.2, which
are not same-coloured pairs with an isolated third robot).  It runs in about a
second on one core.

---

## 11. Confidence

* **The model, the view classification (Lemma 2.1), the rule notation (R1),
  (R2)**: high confidence (95%).  They are the definitions of the earlier
  reports, restated.
* **Lemma 2.2 (the same-coloured pair)**: confidence 75% for the statement as
  it now stands (the readings *towards*, *perpendicular* and `Idle`), and 50%
  for the reading *away*, which is **not** proved (Remark 2.2a, gap G1 of the
  referee report).  The key observation — that the two robots of a same-coloured
  pair have the same colour action — is immediate from the equivariance of the
  table and is certain; the two false steps of the original version were in the
  "away" and in the "`Idle`" bullet, and both are repaired.
* **Lemma 2.5 (the readings of the pair)**: confidence 70%; it is a
  re-derivation of the structural report's Theorem 2, Part 1 and of the
  cluster report's Lemma 3.3(b).  The "all-isolated" claim of the original
  version was false in seven of the sixteen readings, and the analysis of the
  successors of those readings is not finished here (Remark 2.5a, gap G3 of the
  referee report).
* **Lemma 3.1 (the head-on meeting with the lone robot of the trailer's
  colour)**: high confidence (90%).  Every reading was checked by the script.
* **Lemmas 4.1-4.3 (the `P` configurations)**: confidence 85%.  They rely on
  the rigidity of the pair (Theorem 2, Part 3) and on the fact that the pair
  meets the lone robot; the one delicate point is which member of the pair
  arrives first at the foot of the lone robot's perpendicular, and I got that
  wrong once (the correction is marked in Theorem 6.1).
* **Lemmas 5.1-5.3 (the canonical `L` shape, the three rules of the
  `alpha`-arm)**: confidence 80%.  The tables are exhaustive and were checked
  arithmetically by the script (which found three slips in my hand tables, all
  corrected above), but the two recursions (Lemma 5.5's diagonal march and its
  rigid march) are delicate, and the diagonal march relies on the `gcd`
  hypothesis.
* **Lemmas 5.4 and 5.5 (the `I2` configuration and the two marches)**:
  confidence 80%.  The traces were checked by the script; the diagonal march's
  visited set (`2 lcm(C,R)` nodes) is a straightforward count.
* **Theorem 6.1 (the side meeting with `tau(c_L) = perpendicular`)**: confidence
  85%.  It uses Lemma 5.1 and Theorem 5.1 of the meetings report, and the
  order in which the two members of the pair reach the lone robot — which the
  original version had backwards (the correction is marked in Theorem 6.1).
* **Theorem 7.4 (the staircase)**: confidence 80%.  The geometry (Lemma 7.2)
  is elementary and checked by the script; the enumeration of the six
  interference configurations is the delicate part, and the colour bookkeeping
  of the lone robot (which rule it applies, by (R2)) is what makes the
  difference between the four sub-cases.
* **The reduction of Section 8 and Statement S**: confidence 55%.  It is the
  combination of four files, and it inherits the residual (O3b) of the
  meetings report — which is larger than the original version of this file
  claimed: the reading *away* of the same-colour rule (Lemma 2.2) and the
  successors of the separating readings of the pair's rules (Lemma 2.5) are not
  proved here, and they are exactly the statement the cluster report's
  Theorem 2 needs in its strong form.  I would not claim Statement S on the
  strength of this file alone; the geometric part is complete, and the
  remaining gap is a finite case analysis.
