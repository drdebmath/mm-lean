# The colour-change bits (item (O3b)): three robots, two colours, phi = 1, FSYNC, perpetual exploration of a torus without chirality

> **Refereeing (21 October 2026).** This report was read by a second agent; the review is
> `proof/torus-two-colours-colours-review.md`, and the verdict is good: **no error was found
> in any lemma**. Lemma A's collision is real and simultaneous, Lemmas B to G were
> recomputed cell by cell, and **Lemma H, the parity obstruction, is VERIFIED**: the
> alone-rounds are exactly `C - 2` and `R - 4`, no other rule changes the lone robot's
> colour between two meetings, and the parity really forces `C` and `R` even. The five
> corrections of the review are all presentational.
>
> One point for the reader: the parity obstruction says the "alone" bit must be off
> *unless* `6 | C` and `6 | R`, and the exception is genuine in the model this report uses
> (one torus at a time; only the initial configuration may depend on the torus). It is not
> closed by "an algorithm must work on every torus", because that is a statement about a
> family of algorithms, and the reports work with a single torus. See
> `proof/torus-two-colours-status.md` §4.

Companion file to `proof/torus-two-colours-structural.md` (the main report), to
`proof/torus-two-colours-structural-review.md` (the referee report), to
`proof/torus-two-colours-cluster.md` (item (O1)) and to
`proof/torus-two-colours-meetings.md` (items (O2), (O3a), (O4)). It does **not**
modify any of those files. It repeats the model so that it can be read alone, and
then attacks the one thing those four files leave open: **the colour-change bits
attached to the rules**.

Everything below is a mathematical argument. The only computation performed is a
hand-trace of the *positions* along the standard travelling pattern (the phase
lengths and three distances), used only to check the hand-derived geometry; it is
reported in Section 10 and no output of it is a step of any proof. No search was
run.

---

## 0. Summary of what this file establishes

The rules of an algorithm are pairs (move, new colour). The earlier files pinned
down the *moves*; this file settles the *bits* (whether the rule also changes the
robot's colour) and closes one of the two cases the meetings report left open.

| # | statement | where |
|---|---|---|
| 1 | The **head-on meeting with the lone robot of the trailer's colour** (`c_Z = c_T`) is **fatal**: in that very round the trailer and the lone robot both move into the leader's vacated node, a **collision**. (This is item 5 of Section 10 of the meetings report; its own conjecture — "a rigid line of three robots" — is *not* what happens.) | Lemma A, Section 4 |
| 2 | **Corollary:** at every head-on meeting the lone robot must have the **leader's** colour. (The meetings report had only proved the side-meeting half of this.) | Corollary A.2 |
| 3 | A **same-coloured adjacent pair with a third robot of the same colour adjacent to neither** is fatal, as soon as the two same-colour rules are "`Idle` and change the colour": the pair oscillates in colour *in place* for ever, and the third robot is confined. | Lemma B, Section 5 |
| 4 | The two **same-coloured clusters** that arise in the standard chain (the straight one and the bent one) are fatal, whatever the rule of their middle/corner (under the hypothesis that the two same-colour rules are "`Idle` + flip, which is the regime of the standard chain). | Lemmas C and D, Section 5 |
| 5 | The bits of the standard chain are **forced**: `sigma`: keep; `tau`: **flip** (both colours); `rho`: keep (both colours); `rho''`: keep (both colours); `pi(c_L)`: keep (see 6 below). | Lemmas E–H, Section 6 |
| 6 | The **"alone" bit** `pi(c_L)`: if it changes the colour, the lone robot arrives at the meetings with the wrong colour, unless **`6 | C` and `6 | R`**. Since `3 | C` and `3 | R` are assumed, the bit is **off** on every torus on which one of `C, R` is an odd multiple of 3 (e.g. `9 x 9`, `6 x 9`, `15 x 15`); on the tori with `6 | C` and `6 | R` the argument is silent. | Lemma H, Section 7 |

**What is *not* established.** The bits of `pi(c_T)` (the trailer's colour) and of
`rho'(c)`, `rho'''(c)` (the two "two neighbours" views) are not settled; the
"perpendicular" reading of the same-colour rule `tau` (left open by the meetings
report) is a *move*, not a bit, and all the bit conclusions above are stated in
the branch where the move is `Idle`. Statement S of the structural report is
still not proved; see Section 9 for the precise list.

---

## 1. The model

Fix `C, R >= 6` (in the setting of Statement S, `3 | C` and `3 | R`, so
`C, R >= 6`). The torus is `T = Z_C x Z_R`; write `v(i,j)` for the node in column
`i` and row `j` (indices mod `C` and mod `R`). The four *directions* are
`E = (1,0)`, `N = (0,1)`, `W = (-1,0)`, `S = (0,-1)`. The graph distance is the
Manhattan distance on the torus, `dist(p,q) = min(|dx|, C-|dx|) + min(|dy|, R-|dy|)`.

**Robots.** There are exactly three robots, each with a light of colour in
`{1,2}`. A *configuration* is a set of three pairs `(p, c)` with distinct nodes
`p`; the colour `c` is the colour of the robot at `p`. *Exclusivity*: no two
robots may occupy the same node, and no two robots may traverse the same edge in
opposite directions in the same round ("no swap"). A configuration or a round
violating either rule is *illegal*.

**Rounds (FSYNC).** In each round, simultaneously for all three robots:

1. *Look.* A robot at `p` sees the **view** `v(p)`: the five nodes `p, p+E, p+N,
   p+W, p+S`, each labelled with the colour of the robot standing there, or with
   `0` ("empty") if nobody stands there. The robot also sees its own colour.
   There are no towers and no obstructions.
2. *Compute.* The robot outputs a pair `(d, c')` where `d` is one of
   `{E,N,W,S,Idle}` and `c'` is its new colour. The rule is a transition function
   `T : Views -> {Idle,E,N,W,S} x {1,2}`; the same table is used by all robots.
3. *Move.* The robot moves one step in the direction `d` (or stays if
   `d = Idle`), and its light becomes `c'`.

**Orientation (no chirality, self-inconsistent).** The view a robot *perceives*
is `f(v(p))` for an element `f` of the dihedral group `D_4` of the square,
centred at the robot. The adversary picks `f` **independently for each robot in
each round**. The robot computes `(d,c') = T(f(v(p)))` and the **global** move is
`f^{-1}(d)`.

**Equivariance.** We may assume that the rule table is `D_4`-equivariant, i.e.
defined on one representative of each `D_4`-orbit of views and extended by the
group action. Then for a global view `v` with stabiliser `Stab(v)`, the set of
global moves the adversary can force is the `Stab(v)`-orbit of the prescribed
move; in particular the move is **forced** if `Stab(v)` is trivial, and otherwise
the adversary has a genuine choice. The stabilisers (from Lemma 1 of the
structural report, with `Idle` added as in Lemma 2.2 of the meetings report) are:

| view | `|Stab|` | the moves the adversary can force |
|---|---|---|
| V0: no occupied neighbour | 8 | `Idle`, or **any** of the four directions |
| V1: one neighbour (any colour) | 2 | `Idle`; *towards* (forced); *away* (forced); *perpendicular* (the adversary picks which) |
| V2p-diff: two perpendicular neighbours of **different** colours | 1 | `Idle`, or one of the four, **all forced** |
| V2p-eq: two perpendicular neighbours of the **same** colour | 2 | `Idle`; *towards one of them*; *away from both* (the adversary picks which) |
| V2o-diff: two **opposite** neighbours of **different** colours | 2 | `Idle`; the two along-line moves (forced, one each); *perpendicular* (the adversary picks the side) |
| V2o-eq: two **opposite** neighbours of the **same** colour | 4 | `Idle`, or **any** of the four directions |

**Initial configuration.** `Init` is a map from tori to non-empty sets of
configurations; it may depend on the torus. We use the standard consequence
(every configuration reachable from an initial configuration is a legal initial
configuration), so an impossibility proof may start from any reachable
configuration.

**PTE (perpetual torus exploration).** `A` solves PTE on `T` if in **every**
execution of `A` on `T`, every node of `T` is occupied infinitely often. To show
that `A` does *not* solve PTE it suffices to exhibit **one** execution in which
some node is occupied only finitely often, or in which the visited set is
contained in a proper subset of `T`.

### 1.1 What is used from the earlier files (not re-proved here)

* **Theorem 1 (isolation trap)** of the structural report: if the three robots
  are pairwise non-adjacent, the adversary can keep the visited set inside three
  rows, so PTE fails. We use the conclusion of the theorem (both of its cases:
  the "no pinned robot" case, in which the adversary moves all three East in
  every round, and the "some robot is pinned" case), not its case analysis.
* **Theorem 2 (travelling pair)** of the structural report, in particular Part 1
  (a same-coloured adjacent pair cannot travel), Part 3 (rigidity) and Part 4
  (the lone robot is frozen, and lies on the line of the pair or at distance 1
  from it).
* **Theorem 3 (the pair must turn)** and **Theorem 4 (the side meeting)** of the
  structural report, with the four corrections of the referee report; in
  particular Theorem 4, Part 1: at a side meeting the lone robot must have the
  **leader's** colour, and Theorem 4, Part 3, first bullet: if the lone robot
  does **not** change colour in the first round of a side meeting, the
  configuration is fatal (the argument is reproduced in Lemma E.1 below,
  because we use it).
* **Theorem 8.1 of the meetings report**: if an execution of a correct algorithm
  contains a side meeting and survives it, then from that meeting on the
  execution follows the **spacing-3 pattern** (STP3) of Definition 6.1 of the
  structural report, up to the choice of the turn direction.
* **Lemma 4.1 (confined lone robot) and Lemma 3.3(b) of the cluster/meetings
  reports**: an adjacent pair of *different* colours whose rules are `towards`
  and `away` marches rigidly along its line, and a third robot at perpendicular
  distance `>= 2` from that line is then confined to its own line; the visited
  set is contained in two lines. (We use the corresponding statement for a pair
  whose rules are *not* `{towards, away}`: such a pair is fatal by the 16-case
  analysis of Lemma 3.3(b).)

### 1.2 The standard chain, in one place

We use the following picture of the standard travelling pattern (STP3) of
Definition 6.1 of the structural report, in the local frame in which the pair
marches **East** along the row `y = 0`. Write `c_T` for the colour of the
**trailer** `T` (the robot whose rule for "one neighbour of the other colour" is
*towards*) and `c_L` for the colour of the **leader** `L` (whose rule is
*away*). The two colours are different, and the *roles are determined by the
colours*: since `sigma` never changes the colour (Lemma G below), the robot of
colour `c_T` is always the trailer and the robot of colour `c_L` is always the
leader or the lone robot.

```
   P1  sweep:  the pair {T,L} marches East along y = 0,
               the lone robot Z (colour c_L) is frozen at (x0,1)

   P2  side meeting, round 1:   L -> (x0,-1)   T -> (x0,0)   Z stays, colour c_L -> c_T
       side meeting, round 2:   L -> (x0,-2)   T stays (x0,0) Z stays, colour c_T -> c_L

   P3  transverse:  the new pair {T,Z} marches North along the column x = x0
                    (T is the trailer, Z the leader), L stays at (x0,-2);
                    the phase ends when the leader Z stands at (x0,-3)

   P4  head-on meeting:  Z -> (x0+-1,-3)  (the adversary picks the side)
                          T -> (x0,-3)    (the trailer follows)
                          L stays at (x0,-2), colour c_L -> c_T

   P5  one more round:      T -> (x0+-1,-3)  (towards the old leader Z)
                            Z -> (x0+-2,-3)  (away from the trailer T)
                            L stays at (x0,-2), colour c_T -> c_L

   P6  next sweep:  the pair {T,Z} marches East along the row y = -3,
                    L frozen at (x0,-2), until the leader Z reaches (x0,-3).
```

Two **lengths** of this pattern are used in Section 7 and are computed here
once and for all.

**Lemma 0 (the lengths of the standard chain).** In the pattern above, the
sweep `P1`/`P6` lasts exactly `C - 2` rounds and the transverse `P3` lasts
exactly `R - 4` rounds; moreover the lone robot is *alone* (its view is V0) in
**every** round of the sweep and in **every** round of the transverse.

*Proof.* *The sweep.* At the beginning of `P6` the pair is at `T = (x0+1,-3)`,
`Z = (x0+2,-3)` and marches East; the sweep ends when the leader `Z` stands at
the foot `(x0,-3)` of the perpendicular from the lone robot, i.e. after
`(x0+2) + k = (x0) (mod C)`, i.e. `k = C-2` rounds. (If the adversary turns the
other way at `P4`, the pair starts at `x0-1, x0-2` and marches West: again
`C-2` rounds.) *The lone robot is alone during the sweep:* at the start of the
sweep it stands at `(x0,-2)` and the pair at `(x0+1,-3), (x0+2,-3)`, at distance
`2` and `3` from it; during the sweep the pair moves along the row `y = -3`, so
the distance from `(x0,-2)` to the nearer member is `>= 2` until the leader
reaches the foot `(x0,-3)`, at which point the side meeting starts and the lone
robot is adjacent to the leader (so it is not alone in that round). Hence the
lone robot is alone in exactly the `C-2` rounds of the sweep.
*The transverse.* At the beginning of `P3` the pair is at `T = (x0,0)`,
`Z = (x0,1)` and marches North; the phase ends when the leader `Z` stands at
`(x0,-3) = (x0,R-3)`, i.e. after `R-4` rounds. *The lone robot is alone during
the transverse:* the lone robot is at `(x0,-2) = (x0,R-2)` and the two members of
the pair are at `y = j-1` and `y = j` with `j <= R-4` at the start of the round,
so the distance to the nearer member is `>= 2`; at the start of the head-on
meeting the leader stands at `(x0,R-3)`, adjacent to the lone robot, and the
lone robot is not alone in that round. Hence the lone robot is alone in exactly
the `R-4` rounds of the transverse. (All the distances used are at most `4`, so
the wrap-around does not interfere for `C, R >= 6`.) ∎

(Checked by hand-trace; see Section 10.)

---

## 2. The rules and the bits

Because the rule table is defined on orbits and the two colours play different
roles, we name the rules as in the meetings report. For `c in {1,2}`:

| symbol | the view it is attached to | the move it may prescribe | the **bit** |
|---|---|---|---|
| `sigma(c)` | own `c`, exactly one neighbour, of the **other** colour | `towards` / `away` / `perpendicular` / `Idle` | keep or **flip** |
| `tau(c)` | own `c`, exactly one neighbour, of the **same** colour | `towards` / `away` / `perpendicular` / `Idle` | keep or **flip** |
| `pi(c)` | own `c`, **no** occupied neighbour | `Idle` or a direction | keep or **flip** |
| `rho(c)` | own `c`, two **perpendicular** neighbours of **different** colours | forced: `to_self` / `to_other` / `from_self` / `from_other` / `Idle` | keep or **flip** |
| `rho'(c)` | own `c`, two **perpendicular** neighbours of the **same** colour | `to_any` / `from_both` / `Idle` | keep or **flip** |
| `rho''(c)` | own `c`, two **opposite** neighbours of **different** colours | `to_self` / `to_other` / `perpendicular` / `Idle` | keep or **flip** |
| `rho'''(c)` | own `c`, two **opposite** neighbours of the **same** colour | `Idle` or a direction | keep or **flip** |

Fourteen rules, fourteen bits. We write a rule as, e.g., "`sigma(c_T)` =
*towards*, keep" or "`tau(c_L)` = `Idle`, **flip**"; "flip" means that the robot
takes the *other* colour, "keep" that it keeps its own.

**Remark 2.1 (the bit is part of the rule).** The view of a robot is (own
colour, the colours of the occupied neighbours), and a rule is chosen by the
pair (own colour, pattern of occupied neighbours); so the colour-change bit is
part of the rule of that view, and it is *not* a separate decision. Also, since
there are only two colours, a rule's colour action is either "keep" or "flip".

**Remark 2.2 (which of the fourteen rules can occur at all).** In the standard
chain of Section 1.2 the only views that occur are V0, V1-same, V1-other,
V2o-diff and V2p-diff. (We checked them one by one: in the travelling
configuration every robot sees at most one neighbour; after round 1 of the side
meeting the trailer sees two **perpendicular** neighbours of **different**
colours; after round 2 it sees two **opposite** neighbours of **different**
colours; at the head-on meeting the leader sees two **opposite** neighbours of
**different** colours; after the head-on meeting the trailer sees two
**perpendicular** neighbours of **different** colours.) In particular **`rho'`
and `rho'''` never occur in the standard chain**: the configurations in which
they would occur — a bent cluster whose two arms have the same colour, and a
straight cluster whose two ends have the same colour — are exactly the
configurations that the cluster report proves to be fatal whatever the rules
(Lemma 5.1 and Theorem 6.1 there). We return to this in Section 6.

**The colour bookkeeping of the standard chain.** Reading the chain of
Section 1.2 with the bits of Lemmas E–G:

| phase | the trailer `T` | the leader | the lone robot |
|---|---|---|---|
| before `P1` | `c_T` | `L` of colour `c_L` | `Z` of colour `c_L` |
| after `P2` (2 rounds) | `c_T` at `(x0,0)` | `Z` of colour `c_L` at `(x0,1)` | `L` of colour `c_L` at `(x0,-2)` |
| after `P3` | `c_T` | `Z` of colour `c_L` | `L` of colour `c_L` |
| after `P4` | `c_T` at `(x0,-3)` | `Z` of colour `c_L` at `(x0+-1,-3)` | `L` of colour **`c_T`** at `(x0,-2)` |
| after `P5` | `c_T` at `(x0+-1,-3)` | `Z` of colour `c_L` at `(x0+-2,-3)` | `L` of colour `c_L` at `(x0,-2)` |

The two facts that the table records and that we use below are:

* **(B1)** at every **side** meeting the lone robot has the **leader's** colour
  (`c_L`), by Corollary 5.4 of the meetings report (and Theorem 4, Part 1 of the
  structural report);
* **(B2)** at every **head-on** meeting the lone robot has the **leader's**
  colour as well — this is Corollary A.2 below, proved in this file (the meetings
  report had only the side-meeting half).

---

## 3. What "the same-colour rule" means in the standard chain

The rule `tau(c)` (own colour `c`, one neighbour of the same colour) is used in
the standard chain in three places, and in all three the robot that uses it is
the **lone robot** `Z` (or the old leader `L`):

* in round 1 of the side meeting, the lone robot `Z` (colour `c_L`) sees the
  leader `L` (colour `c_L`) to the South;
* in round 2 of the side meeting, the lone robot `Z` (now of colour `c_T`) sees
  the trailer `T` (colour `c_T`) to the South;
* in the round `P5`, the old leader `L` (now of colour `c_T`) sees the trailer
  `T` (colour `c_T`) to the South.

So the three uses are the two colours of `tau` applied to the lone robot, plus
one use of `tau(c_T)` applied to the old leader. The move prescribed by
`tau(c_L)` and by `tau(c_T)` is `Idle` in the standard chain (the lone robot
must not leave the line, and the old leader must not move), and the meetings
report's Theorem 7.1 and Section 10, item 2, record that the other readings of
the *move* are fatal or open. Our statements about the bit of `tau` are made in
the branch where the move is `Idle`; in the other branches the robot moves and
the bit is irrelevant.

---

## 4. Item (O3b), part 3: the head-on meeting with the lone robot of the trailer's colour

This is item 5 of Section 10 of the meetings report. It asks what happens when
the lone robot that meets the pair head-on has the **trailer's** colour
`c_T` (the meetings report expected "a rigid line of three robots"; we show
something sharper).

**Definition 4.1 (head-on meeting).** A *meeting* is a round in which the lone
robot `Z` is adjacent to one of the two members of the pair. It is a
**head-on meeting** if `Z` is **on the line of the pair**, in front of the
leader. (It is a *side meeting* if `Z` is at perpendicular distance 1 from the
line of the pair.)

**Lemma A (the head-on meeting with the lone robot of the trailer's colour is
fatal).** Suppose an execution of a correct algorithm reaches a head-on meeting
in which the pair `{T, L}` is marching rigidly in the direction `d` (`T` is the
trailer of colour `c_T`, `L` the leader of colour `c_L != c_T`, and
`sigma(c_T)` = *towards*), and the lone robot `Z`, of colour **`c_T`**, stands
on the line of the pair in front of the leader. Then the round in question is
**illegal**: the trailer and the lone robot both move into the leader's vacated
node. In particular `A` does not solve PTE.

*Proof.* Write `p` for the node of the leader `L` at the beginning of the round,
and `d` for the direction of the march. The three robots stand at

```
   T (colour c_T)  at  p - d        L (colour c_L)  at  p        Z (colour c_T)  at  p + d
```

(they are three consecutive nodes of the line, in this order, because the meeting
is a head-on one and the pair is rigid). We compute the two views.

* `T`'s view: `T` sees only `L` (the node `p - d` has `p` as its only occupied
  neighbour, since `Z` is at distance 2), and `L` has colour `c_L != c_T`. So
  `T`'s view is V1-other, and `T` applies `sigma(c_T)` = *towards* — the move
  is **forced** (Lemma 1 of the structural report, case 1) — and `T` moves to
  `p`.
* `Z`'s view: `Z` sees only `L` (the node `p + d` has `p` as its only occupied
  neighbour, since `T` is at distance 2), and `L` has colour `c_L != c_T` (the
  colour of `Z` is `c_T`). So `Z`'s view is V1-other as well, and `Z` applies
  the *same* rule `sigma(c_T)` = *towards*; the move is forced, and `Z` moves
  to `p` as well.

`T` and `Z` therefore land on the same node `p`: a **collision**, forbidden by
exclusivity. The round is illegal, so the execution is not an execution of a
legal algorithm, and `A` does not solve PTE. ∎

**Corollary A.1 (the meetings report's conjecture is not what happens).** The
configuration produced at a head-on meeting with `c_Z = c_T` is *not* a rigid
line of three robots: the trailer and the lone robot *collide*. The meetings
report's own remark — "the rule `sigma(c_T)` = towards sends it into the
leader's vacated node" — already contains the collision; it was not noticed
because the report was looking for a "rigid line".

**Corollary A.2 (the colour of the lone robot at a head-on meeting).** In a
correct algorithm, at every head-on meeting the lone robot has the **leader's**
colour `c_L`.

*Proof.* The leader of a rigidly marching pair is the robot whose rule
`sigma` is *away*; the trailer is the robot whose rule is *towards*; the two
roles are determined by the colours (the trailer has colour `c_T`, the leader
has colour `c_L != c_T`). If the lone robot had colour `c_T`, Lemma A applies
and the algorithm is refuted. ∎

**Remark A.3 (the same conclusion without the marching hypothesis).** If the
head-on meeting is *not* preceded by a rigid march (e.g. it is the first
configuration of the execution), the three robots form a straight cluster whose
two ends have the same colour `c_T`; the cluster report's Theorem 6.1 proves
that such a configuration is fatal whatever the rules, and in particular the
reading `sigma(c_T)` = *towards* gives the very same collision. So the case is
fatal in all readings. ∎

**Remark A.4 (what this closes).** The meetings report lists, as its item 5 of
Section 10, the analysis of Theorem 6.2 with `c_Z = c_T`; it is closed now. It
also had to be closed because the colour bookkeeping of the standard chain needs
it: the lone robot's colour at the head-on meeting has to be the leader's colour,
otherwise the pattern could not exist at all.

---

## 5. Three configurations that are fatal, whatever the bits

The three lemmas of this section are the workhorses of the bit analysis. They
are stated in the exact form in which they are needed, so that no step of the
argument depends on a case that we have not checked.

**Lemma B (a same-coloured pair that cannot move).** Suppose that the two rules
`tau(1)` and `tau(2)` both prescribe `Idle` **and change the colour**. Let
three robots of the same colour `c` be placed so that two of them, `A` and `B`,
are adjacent and the third, `Z`, is adjacent to neither. Then `A` does not solve
PTE.

*Proof.* `A` and `B` have the same view (own colour `c`, one neighbour of
colour `c`), so they apply the same rule `tau(c)` = `Idle` + flip: in that
round they both stay where they are and both take the other colour `c'`. In the
next round their view is again "own colour `c'`, one neighbour of colour `c'`"
(the two of them flipped simultaneously, so they are again of the same colour),
so they apply `tau(c')` = `Idle` + flip and flip back. Inductively **the pair
never moves and only oscillates between the two colours**.

The third robot `Z` is alone (it is adjacent to neither member of the pair), so
its view is V0 and its rule is `pi(c_Z)`, for one of the two colours. The
adversary keeps `Z` inside a set of **two** nodes. Indeed, write `z` for the
node of `Z` and choose a direction `d` such that neither `z` nor `z+d` is
adjacent to a member of the pair. Such a direction always exists: the only
nodes all four of whose neighbours are adjacent to the pair are the two nodes
of the pair themselves (this is a check of the eight nodes adjacent to the
pair), and `Z` occupies neither of them. Now, whenever `Z`'s rule prescribes a
move, the adversary sends `Z` to the *other* of the two nodes `z` and `z+d`;
whenever the rule prescribes `Idle`, `Z` stays where it is. (The rule of `Z`
may change from one round to the next, because `Z` may change its colour; the
adversary's prescription above is valid in either case, since in both cases the
adversary chooses the direction of the move.) The two nodes `z` and `z+d` stay
adjacent to neither member of the pair for ever, so `Z` never enters the pair's
view, and the three robots stay forever in a set of at most four nodes.

The visited set is therefore finite and PTE fails. ∎

**Lemma C (the straight same-coloured cluster).** Suppose `tau(1)` and `tau(2)`
both prescribe `Idle` + flip. Let three robots of the same colour `c` stand on
three consecutive nodes of a row or of a column, with the middle robot `M` in
the middle. Then `A` does not solve PTE.

*Proof.* Use local coordinates: `W = (-1,0)`, `M = (0,0)`,
`E = (1,0)`, all of colour `c`. The two ends see the middle (of the same
colour), so they apply `tau(c)` = `Idle` + flip; the middle sees two **opposite**
neighbours of the same colour, so it applies `rho'''(c)`, whose move is `Idle` or
any of the four directions (the adversary's choice).

*Case 1: the middle moves.* The adversary sends it to `(0,1)` or `(0,-1)` (both
choices are legal: the ends do not move). The three robots are then at
`(0,1), (-1,0), (1,0)`, at pairwise distances `2, 2, 2`: they are pairwise
non-adjacent, so the isolation trap applies. FATAL.

*Case 2: the middle stays.* Then the two ends stay and flip to `c'`. In the
next round the two ends see the middle (of the *other* colour) and apply
`sigma(c')`, while the middle still sees two opposite neighbours of the same
colour and applies `rho'''(c)`.

* `sigma(c')` = *towards*: both ends move into the middle's node: a
  **collision**.
* `sigma(c')` = *away*: the ends move to `(-2,0)` and `(2,0)`. The middle
  applies `rho'''(c)`: if it stays, the three are at pairwise distances
  `2, 2, 4`; if it moves, the adversary sends it to `(0,1)` or `(0,-1)`, giving
  the distances `3, 3, 4`. Either way they are pairwise non-adjacent: the
  isolation trap. FATAL.
* `sigma(c')` = *perpendicular*: the adversary makes both ends move to the same
  side, `(-1,1)` and `(1,1)`. If the middle stays, the distances are `2, 2, 2`;
  if it must move, the adversary sends it to `(0,-1)`, giving the distances
  `3, 3, 2`. Either way: the isolation trap. FATAL.
* `sigma(c')` = `Idle`: the ends stay and flip back to `c`; the configuration
  returns to the one of the present round, so the three robots never move and
  the visited set is three nodes. FATAL.

In all cases the algorithm is refuted. ∎

**Lemma D (the bent same-coloured cluster).** Suppose `tau(1)` and `tau(2)`
both prescribe `Idle` + flip. Let three robots of the same colour `c` occupy
three cells of a `2 x 2` block, with the corner robot `K` at the corner. Then
`A` does not solve PTE.

*Proof.* Local frame: `K = (0,0)` (the corner), `Z = (1,0)` (the east arm),
`L = (0,1)` (the north arm), all of colour `c`. The two arms see the corner (of
the same colour) and apply `tau(c)` = `Idle` + flip; the corner sees two
**perpendicular** neighbours of the same colour and applies `rho'(c)`, whose
move is `Idle`, *towards one of the arms* (the adversary's choice) or *away from
both* (the adversary's choice).

*Case 1: the corner moves to an arm.* The arm does not move (it applies
`tau(c)` = `Idle`), so the corner lands on the arm's node: a **collision**.
FATAL.

*Case 2: the corner moves away from both arms.* The adversary chooses the side:
say the corner moves to `(-1,0)`. The three robots are then at `(-1,0)`,
`(1,0)`, `(0,1)`, at pairwise distances `2, 2, 2`: pairwise non-adjacent, the
isolation trap. FATAL.

*Case 3: the corner stays.* The two arms stay and flip to `c'`. In the next
round the arms see the corner (of the other colour) and apply `sigma(c')`,
while the corner still sees two perpendicular neighbours of the same colour and
applies `rho'(c)`.

* `sigma(c')` = *towards*: both arms move into the corner's node: a
  **collision**.
* `sigma(c')` = *away*: the east arm moves to `(2,0)` and the north arm to
  `(0,2)`. The corner applies `rho'(c)`: if it stays, the three are at pairwise
  distances `2, 2, 4`; if it moves to an arm's vacated node, say `(1,0)`, then
  the corner is adjacent to the east arm (now at `(2,0)`) and the north arm (at
  `(0,2)`) is isolated, at perpendicular distance `2` from the line `y = 0` of
  that pair; the pair marches rigidly (if its rules are `towards`/`away`) and
  the third robot is confined to its own line, and if the rules are not
  `towards`/`away` the pair is fatal by the 16-case analysis of Lemma 3.3(b)
  of the cluster report. Either way FATAL. (If the corner moves *away* from
  both, the three are at pairwise distances `3, 3, 4`: the isolation trap.)
* `sigma(c')` = *perpendicular*: the adversary makes the arms diverge, the east
  arm to `(1,-1)` and the north arm to `(-1,1)`. If the corner stays, the
  distances are `2, 2, 4`; if it moves to an arm's vacated node, the resulting
  adjacent pair is at perpendicular distance `2` from the third robot and the
  previous sub-case applies. Either way FATAL.
* `sigma(c')` = `Idle`: the arms stay and flip back to `c`; the configuration
  returns to the one of the present round: the three robots never move and the
  visited set is three nodes. FATAL.

In all cases the algorithm is refuted. ∎

**Remark 5.1 (what Lemmas B–D do *not* say).** They are stated for the
"same-colour rules = `Idle` + flip" regime, which is the regime of the
standard chain (Lemma E.2 below). The general statement — a same-coloured pair
or cluster is fatal for *arbitrary* bits — is plausible and is what one would
like, but the other readings of the same-colour rule (`away`, `perpendicular`)
lead to configurations in which the third robot may become adjacent to one of
the two members of the pair, and the analysis then continues in a new
configuration; we did not carry that analysis out in general, and we do not
claim it. What is *not* open is the part we need: in the standard chain the
same-colour rules are "`Idle` + flip", and Lemmas B, C, D apply verbatim.

**Remark 5.2 (a by-product, and its exact scope).** Lemma B is the corrected
version of the single residual case of the cluster report: its Theorem 2 was
stated conditionally ("unless the rule for the view 'own colour c, one neighbour
of colour c' is 'Idle and change the colour'"), and its Section 6(a) claimed
that in that case "the pair changes colour and stays in place; the
configuration is then a Type B configuration with a *differently coloured*
pair". That claim is **wrong**: the two robots of a same-coloured pair have the
*same* view, so they apply the *same* rule and flip *simultaneously*; the pair
remains same-coloured and merely oscillates. The correct conclusion is Lemma B:
the pair never moves, and the third robot is confined, so the configuration is
fatal.

Consequently, the `B+` lines of the tables of Lemmas 5.5 and 5.6 of the
cluster report are closed **in the regime in which the two same-colour rules
are "`Idle` + change the colour"**, which is the regime of the standard chain
and the only regime in which the tables are used in the arguments of Section 6.
If the *other* same-colour rule (`tau` of the colour that is not the pair's)
is `away` or `perpendicular`, the cluster report's conditionality is not
removed by this file; see Section 9, item 4. In the regime of the standard
chain, however, the cluster report's Theorem 2 (and with it item (O1) of the
structural report) is unconditional.

---

## 6. Item (O3b), part 2: the bits of the rules of the standard chain

We now determine, one rule at a time, whether its bit can be on in a correct
algorithm. Throughout, the algorithm is in the standard chain (Theorem 8.1 of
the meetings report: an execution of a correct algorithm that contains a side
meeting follows the spacing-3 pattern from then on), and the chain is described
in Section 1.2.

**Lemma E (the bits of `sigma` and `tau`).**

*E.1.* In the standard chain, `tau(c_L)` prescribes `Idle` **and changes the
colour**, and `tau(c_T)` prescribes `Idle` **and changes the colour**.

*Proof.* *The move is `Idle`.* In the standard chain the lone robot must not
leave the line of the pair (it is the landmark that the pair laps), and the old
leader must not move in the round `P5` (the pair is formed at `(x0+-1,-3)` and
`(x0+-2,-3)` and the old leader stays at `(x0,-2)`). This is the reading
"the same-colour rule is `Idle`" of Theorem 7.1 of the meetings report; the
other readings are fatal (`towards`: a collision; `away`: Theorem 7.2 of the
meetings report) or open (`perpendicular`, item 2 of Section 10 there).

*The bit of `tau(c_L)` is flip.* Suppose it were *keep*. Then in round 1 of the
side meeting the lone robot `Z` keeps the colour `c_L`, and the configuration
after that round is: `T` (colour `c_T`) at `(x0,0)`, `L` (colour `c_L`) at
`(x0,-1)`, `Z` (colour `c_L`) at `(x0,1)`. In the next round:

* `Z`'s view is "own `c_L`, one neighbour of colour `c_T` (`T`) at `S`", i.e.
  the *leader's* view, whose rule is *away*; so `Z` moves North to `(x0,2)`.
* `L`'s view is "own `c_L`, one neighbour of colour `c_T` (`T`) at `N`", so `L`
  moves South to `(x0,-2)`.
* `T`'s view is "own `c_T`, two **opposite** neighbours of the **same** colour
  `c_L`", so `T` applies `rho'''(c_T)` and the adversary sends it East or West
  (Lemma 1 of the structural report, V2o-eq).

The three robots are then at `(x0,2)`, `(x0,-2)` and `(x0+-1,0)`, at pairwise
distances `min(4, R-4) >= 2`, `3` and `3`: they are pairwise non-adjacent, and
the isolation trap applies. So the bit of `tau(c_L)` is **flip**. (This
reproduces Theorem 4, Part 3, first bullet, of the structural report; we
reproduce it because we use it, and because it is the only place where the
colour of the lone robot at the side meeting is used.)

*The bit of `tau(c_T)` is flip.* It is used in the round `P5`, where the old
leader `L` (of colour `c_T`, because it just flipped at the head-on meeting)
sees the trailer `T` (of colour `c_T`) to the South. The move is `Idle` (the old
leader must stay at `(x0,-2)`). If the bit were *keep*, `L` would stay of colour
`c_T` and the **next** side meeting would have a lone robot of colour `c_T`,
i.e. of the **trailer's** colour; at that meeting the two arms of the `L`-shape
(the trailer, of colour `c_T`, and the lone robot, of colour `c_T`) would have
the same colour, and such a meeting is fatal (Theorem 5.1 of the cluster report,
i.e. Corollary 5.4 of the meetings report). Hence the bit is **flip**. ∎

*E.2.* In the standard chain, the two rules `tau(1)` and `tau(2)` both
prescribe `Idle` + flip.

*Proof.* E.1 identifies `tau(c_L)` and `tau(c_T)`; these are the two rules
`tau(1)`, `tau(2)` (the two colours). ∎

**Lemma F (the bits of `rho` and `rho''`).**

*F.1.* `rho''(c_T)` prescribes `Idle` and **does not** change the colour.

*Proof.* The move is `Idle`: this is the reading of `rho''(c_T)` in the
second round of the side meeting that leads to the standard travelling
configuration (Theorem 4, Part 3, of the structural report and Theorem 7.1 of
the meetings report); the other readings are a collision (*towards `Z`*), the
all-isolated configuration (*perpendicular*), or the spacing-2 pattern
(*towards the leader*), which is obstructed (Theorem 5 of the structural report
as corrected by the referee).

Suppose the bit changed the colour. Then in round 2 of the side meeting the
trailer `T` would take the colour `c_L`, and the configuration after that round
would be: `T` (colour `c_L`) at `(x0,0)`, `Z` (colour `c_L`, it has just
flipped back) at `(x0,1)`, `L` (colour `c_L`) at `(x0,-2)`. The two robots `T`
and `Z` are adjacent and of the same colour, and `L` is adjacent to neither
(distance `2` from `T` and `3` from `Z`): this is the configuration of
**Lemma B**, whose hypotheses hold because of Lemma E.2 (the two same-colour
rules are "`Idle` + flip"). Hence the algorithm is refuted. ∎

*F.2.* `rho''(c_L)` prescribes a **perpendicular** move and **does not** change
the colour.

*Proof.* The move is perpendicular: it is the leader's move at the head-on
meeting, whose two along-line moves are illegal (the trailer moves into the
leader's node, and the lone robot does not move) — Theorem 6.2 of the meetings
report, and (C5) of the structural report. The adversary chooses the side.

Suppose the bit changed the colour. Then at the head-on meeting the leader
would take the colour `c_T`, and the configuration after that meeting would be:
`T` (colour `c_T`) at `(x0,-3)`, `Z` (colour `c_T`, it just flipped) at
`(x0+-1,-3)`, `L` (colour `c_T`, it just flipped) at `(x0,-2)`. These three
robots occupy three cells of a `2 x 2` block — the corner is `T` at `(x0,-3)`,
the arms are `Z` to the East and `L` to the North — and they are all of the same
colour: this is the configuration of **Lemma D**, whose hypotheses hold because
of Lemma E.2. Hence the algorithm is refuted. ∎

*F.3.* `rho(c_L)` (the leader's rule at a side meeting) prescribes the retreat
(*away from the lone robot*) and **does not** change the colour.

*Proof.* The move is the retreat: Theorem 4, Part 2, of the structural report
and Corollary 5.4 of the meetings report (the other two legal readings of the
forced move are a swap and "the pair continues straight", which is fatal by
Theorem 3).

Suppose the bit changed the colour. Then in round 1 of the side meeting the
leader `L` would take the colour `c_T`, and the configuration after that round
would be: `T` (colour `c_T`) at `(x0,0)`, `L` (colour `c_T`) at `(x0,-1)`,
`Z` (colour `c_T`, because `tau(c_L)` flips, Lemma E.1) at `(x0,1)`. These three
robots stand on three consecutive nodes of the column `x = x0`: this is the
configuration of **Lemma C**, whose hypotheses hold because of Lemma E.2.
Hence the algorithm is refuted. ∎

*F.4.* `rho(c_T)` (the trailer's rule in the round `P5`) prescribes *towards
the other-coloured neighbour* and **does not** change the colour.

*Proof.* The move: in the round `P5` the trailer `T` sees the old leader `Z`
(of colour `c_L`) to the East and the old leader `L` (of colour `c_T`) to the
North; its view is V2p-diff, so the move is forced, and the only legal one is
*towards `Z`* (the other three legal moves give a collision — *towards `L`*,
where `L` does not move — or the all-isolated configuration — *away from `L`* or
*away from `Z`*). This is Theorem 6.2, point 5, of the meetings report.

Suppose the bit changed the colour. Then in the round `P5` the trailer `T`
would take the colour `c_L`, and the configuration after that round would be:
`T` (colour `c_L`) at `(x0+-1,-3)`, `Z` (colour `c_L`) at `(x0+-2,-3)`,
`L` (colour `c_L`, it just flipped back by `tau(c_T)`) at `(x0,-2)`. The two
robots `T` and `Z` are adjacent and of the same colour, and `L` is adjacent to
neither (distance `2` from `T` and `3` from `Z`): this is the configuration of
**Lemma B** (whose hypotheses hold by Lemma E.2). Hence the algorithm is
refuted. ∎

**Lemma G (the bits of `sigma`).** In the standard chain, `sigma(c_T)` and
`sigma(c_L)` **do not** change the colour.

*Proof.* During the sweep the third robot is adjacent to neither member of the
pair (it is at perpendicular distance 1 from the line of the pair, and the pair
marches along that line), so it is isolated. If `sigma(c_T)` changed the
colour, then in the next round the pair `{T, L}` would be a **same-coloured**
adjacent pair with an isolated third robot: the trailer has just taken the
leader's colour `c_L`, and the lone robot is of colour `c_L` as well, so all
three robots have the same colour. By **Lemma B** (whose hypotheses hold by
Lemma E.2) the algorithm is refuted. The same for `sigma(c_L)`. ∎

(This re-proves Observation 2.3 of the meetings report, and does it in the
branch in which the same-colour rules are "`Idle` + flip"; the meetings report's
own proof of the claim about `rho(c_L)` had a small gap, which is closed by
Lemma F.3 above.)

**Remark 6.1 (the two rules that never occur).** By Remark 2.2, the rules
`rho'(c)` and `rho'''(c)` are attached to views that occur only in
configurations which are fatal whatever the rules (the `L`-shape with the arms
of the same colour — Lemma 5.1 of the cluster report — and the straight cluster
with the two ends of the same colour — Theorem 6.1 of the cluster report). Their
bits are therefore **not constrained** by the analysis above, and we do not
constrain them: they cannot help a correct algorithm, because the
configurations in which they are used are already fatal. (In the two lemmas in
which they do occur inside our arguments — Lemmas C and D — we allowed them to
be arbitrary, so the conclusions of those lemmas do not depend on their bits.)

**Remark 6.2 (the summary of the standard chain's table).** The rules of the
standard chain, with their bits, are therefore

| rule | move | bit | why |
|---|---|---|---|
| `sigma(c_T)` | *towards* | keep | Thm 2 Pt 2 (move), Lemma G (bit) |
| `sigma(c_L)` | *away* | keep | Thm 2 Pt 2 (move), Lemma G (bit) |
| `tau(c_T)` | `Idle` | **flip** | Lemma E.1 |
| `tau(c_L)` | `Idle` | **flip** | Lemma E.1 |
| `rho''(c_T)` | `Idle` | keep | Lemma F.1 |
| `rho''(c_L)` | *perpendicular* | keep | Lemma F.2 |
| `rho(c_L)` | *away from the lone robot* | keep | Lemma F.3 |
| `rho(c_T)` | *towards the other-coloured neighbour* | keep | Lemma F.4 |
| `pi(c_L)` | `Idle` | keep (see Lemma H) | Thm 2 Pt 4 (move), Lemma H (bit) |
| `pi(c_T)` | `Idle`? | **not settled** | Section 9 |
| `rho'(c)` | – | not settled (never occurs) | Remark 6.1 |
| `rho'''(c)` | – | not settled (never occurs) | Remark 6.1 |

---

## 7. Item (O3b), part 1: the bit of the "alone" rule

The rule `pi(c)` is attached to the view "own colour `c`, **no** occupied
neighbour". Theorem 2, Part 4, of the structural report shows that its **move**
must be `Idle` (for the colour of the lone robot): a lone robot that could be
moved by the adversary would be kept away from the pair and confined to its own
row, and the visited set would then be contained in two rows. The **bit** was
not settled. We settle it, up to one exception.

**Lemma H (the "alone" bit).** Let `A` be a correct algorithm on the `C x R`
torus, with `3 | C` and `3 | R`. Suppose the execution follows the standard
chain (Section 1.2) from some side meeting on. Then

1. the rule `pi(c_L)` prescribes `Idle`, and
2. if it also **changes the colour**, then `C` and `R` are both **even**; since
   `3 | C` and `3 | R`, this means `6 | C` and `6 | R`.

Consequently: **if `3 | C`, `3 | R` and one of `C, R` is an odd multiple of 3
(e.g. `9 x 9`, `6 x 9`, `15 x 15`, `9 x 12`), then the bit of `pi(c_L)` is
off**: the correct algorithm prescribes "`Idle`, keep" for the view "own colour
`c_L`, no occupied neighbour".

*Proof.* *1.* The lone robot is frozen, by Theorem 2, Part 4, of the structural
report (the rule prescribed for the view "own colour `c`, no neighbour" is
`Idle` for the colour of the lone robot). In the standard chain the lone robot
has the colour `c_L` (Section 1.2 and (B1)), so `pi(c_L)` prescribes `Idle`.

*2.* Suppose the bit changes the colour. Then in every round in which the lone
robot is alone, its colour flips.

Consider the standard chain, and look at the lone robot. By (B1) and (B2) its
colour at **every** meeting must be the leader's colour `c_L`: at a side
meeting this is Corollary 5.4 of the meetings report (otherwise the two arms of
the `L`-shape have the same colour, which is fatal), and at a head-on meeting
this is Corollary A.2 above (otherwise Lemma A applies and the algorithm
collides). In the standard chain the leader always has the colour `c_L`
(the roles are determined by the colours, and `sigma` keeps the colour, Lemma G).

Now count the rounds in which the lone robot is alone, between two meetings:

* **the transverse `P3`**: by Lemma 0 the lone robot is alone in exactly the
  `R-4` rounds of the transverse. At the beginning of `P3` (i.e. at the end of
  round 2 of the side meeting) the lone robot is the old leader `L`, of colour
  `c_L`: it has not changed colour during the side meeting, because its rule
  there is `sigma(c_L)`, which keeps the colour (Lemma G). At the head-on
  meeting it must have the colour `c_L` again. Since its colour flips once per
  alone-round, `R-4` must be **even**.
* **the sweep `P1`/`P6`**: by Lemma 0 the lone robot is alone in exactly the
  `C-2` rounds of the sweep. At the beginning of the sweep (i.e. at the end of
  the round `P5`) the lone robot is again the old leader `L`, of colour `c_L`:
  it has just flipped back, by `tau(c_T)` = `Idle` + flip (Lemma E.1). At the
  side meeting it must have the colour `c_L` again. Hence `C-2` must be
  **even**.

So `R` and `C` are even; with `3 | C` and `3 | R` this is `6 | C` and
`6 | R`. ∎

**Remark 7.1 (why the exception is not an artefact of the *first* cycle).** The
argument of Lemma H is made in the steady state, but it also applies to the
first cycle: the first *transverse* has the same length `R-4` (it is fixed by
the geometry: the pair starts at `(x0,0), (x0,1)` and laps the column), and the
second *sweep* has the same length `C-2`. Only the first sweep, whose length is
chosen by the algorithm through the initial configuration, is free — and it
does not help, because the other two lengths are forced.

**Remark 7.2 (the algorithm may not choose the parity).** One might hope to
escape the parity obstruction by choosing the initial configuration so that the
first sweep has the "right" parity. The steady-state cycle has a fixed
geometry, so this does not help: the obstruction comes from the *cycle*, not
from the first round.

**Remark 7.3 (the other colour).** The rule `pi(c_T)` — the "alone" rule of
the **trailer's** colour — is never used in the standard chain: the trailer is
always adjacent to the leader (the pair is rigid), so it is never alone. It can
only be used *before* the first meeting, in a configuration in which the lone
robot has the colour `c_T`; the algorithm can then choose the parity of the
first sweep through the initial configuration. We therefore do not settle that
bit; see Section 9.

---

## 8. The conclusion

**Which bits are forced off** (in the standard chain, i.e. in the branch that a
correct algorithm must follow by Theorem 8.1 of the meetings report):

| rule | the bit in a correct algorithm | justification |
|---|---|---|
| `sigma(c_T)`, `sigma(c_L)` | **off** (keep) | Lemma G |
| `tau(c_T)`, `tau(c_L)` | **on** (flip) | Lemma E.1 |
| `rho(c_T)`, `rho(c_L)` | **off** (keep) | Lemma F.3, F.4 |
| `rho''(c_T)`, `rho''(c_L)` | **off** (keep) | Lemma F.1, F.2 |
| `pi(c_L)` | **off** (keep), unless `6 | C` and `6 | R` | Lemma H |
| `pi(c_T)` | **not settled** | Remark 7.3 |
| `rho'(c)`, `rho'''(c)` | **not settled, and irrelevant** (the views they are attached to occur only in fatal configurations) | Remark 6.1 |

**The head-on meeting with the lone robot of the trailer's colour is fatal**
(Lemma A): it produces a collision, not a rigid line.

**A by-product:** the residual case of the cluster report (its Section 7, item
1) is closed *in the regime of the standard chain* (Remark 5.2), where the two
same-colour rules are "`Idle` + change the colour; in that regime the cluster
report's Theorem 2 — and with it item (O1) of the structural report — is
unconditional.

**What this adds to the obstruction.** The standard chain, which is the only
pattern a correct algorithm can follow, has a completely determined rule table,
*including* the colour actions. In particular the colour of the lone robot is
pinned: it is `c_L` at every meeting, and the two `tau` rules are the only ones
that change a colour. This is what makes the parity argument of Section 7
possible, and the parity argument is the first *obstruction to the bit* (rather
than to the moves) that we have found.

---

## 9. The cases I could **not** close, and what would close them

1. **The "perpendicular" reading of `tau(c_L)` (and of `tau(c_T)`).** This is
   item 2 of Section 10 of the meetings report and it is a question about the
   *move*, not about the bit: if `tau(c_L)` prescribes a perpendicular move, the
   lone robot leaves the line at the side meeting and the whole chain changes.
   All the bit conclusions of Section 6 are stated in the branch where the move
   is `Idle`. *What would close it:* the analysis of the chain that starts with
   a lone robot that leaves the line (the meetings report says: the analysis of
   the `L`-shape for the mirror image of the meeting of Theorem 6.2, plus the
   geometry of the resulting sweep-line spacing).
2. **The bit of `pi(c_T)`** (the "alone" rule of the trailer's colour). It is
   only exercised before the first meeting, in a configuration in which the lone
   robot has the trailer's colour, and the algorithm controls the parity of the
   first sweep through the initial configuration. *What would close it:* an
   argument that the initial configuration cannot be chosen with the required
   parity (item (O5) of the structural report), or a case analysis of the
   pre-first-meeting configurations with the bits.
3. **The bit of `pi(c_L)` on the tori with `6 | C` and `6 | R`** (`6 x 6`,
   `6 x 12`, `12 x 12`, ...). The parity argument of Lemma H is silent there,
   because the standard chain's cycle lengths (`C-2` and `R-4`) are even. *What
   would close it:* some other obstruction that does not depend on the parity of
   the cycle — e.g. an obstruction on the *first* cycle, whose first sweep is
   the only length the algorithm controls.
4. **The general statements of Lemmas B, C, D** (same-coloured pair / cluster
   with *arbitrary* bits), and with them the *full* removal of the cluster
   report's conditionality: Lemma B is proved in the regime in which the two
   same-colour rules are "`Idle` + change the colour, and the other readings
   (`away`, `perpendicular`) of the same-colour rule of the *other* colour were
   not carried through in general (Remark 5.1). The version proved is the one
   needed (the same-colour rules are "`Idle` + flip). *What would close it:* the
   full enumeration, as in the tables of the cluster report, with the bits.
5. **The bits in the open branches of the cluster analysis** (the meetings
   report, Section 10, items 1, 2 and 3: the `staircase` variant of the pair's
   rules, the `P-line`/`P-off` configurations with the roles reversed, and the
   `I`-shape with the lone robot of the trailer's colour — the last one is now
   closed by Lemma A). *What would close it:* the same case analyses, with the
   bits.
6. **Statement S of the structural report** ("no algorithm explores a `C x R`
   torus with `3 | C`, `3 | R`") is **not** proved by this file. The reduction
   of *every* correct algorithm to the standard chain still rests on items (O1)
   — now unconditional thanks to Remark 5.2 — (O2), (O3a), (O4) and (O5) of
   the structural report, of which (O2) and (O4) are closed by the meetings
   report and (O5) is untouched. This file closes (O3b) *for the standard
   chain* and closes the meetings report's item 5.

---

## 10. The computer check (not a proof)

I ran one small script
(`search/torus-two-colours-colours/check_geometry.py`, about 120 lines, a
fraction of a second of CPU on one core). It implements the *positions* of the
three robots along the standard chain of Section 1.2 — whose moves were derived
by hand in the earlier reports — and it prints

* the length of the transverse and of the sweep, and the number of rounds in
  which the lone robot is alone (the number of times `pi` is applied to it);
* the pairwise distances and the adjacency relations in the three configurations
  that the bit arguments of Section 6 use (after round 2 of the side meeting,
  after the head-on meeting, and after the round `P5`).

On the tori `6 x 6`, `6 x 9`, `9 x 9`, `9 x 12`, `12 x 12`, `15 x 9` and
`6 x 12` it confirms exactly the hand-derived numbers of Lemma 0:

```
   transverse length = R-4,   alone rounds of the lone robot = R-4
   sweep      length = C-2,   alone rounds of the lone robot = C-2
   after the side meeting r2: the pair {T,Z} is adjacent, the third robot is
                                isolated (distances 1, 2, 3)
   after the head-on meeting: a bent cluster (the corner adjacent to both arms)
   after P5:                 the pair {T,Z} is adjacent, the third robot is
                                isolated (distances 1, 2, 3)
```

No output of the script is used as a step of any proof; the proof of Lemma 0 is
the hand computation in Section 1.2, and the script only re-does the arithmetic
of the three distances and of the two phase lengths.

---

## 11. Confidence

* **The model, the view table, the role bookkeeping (B1), the standard chain
  (Section 1.2) and Lemma 0 (the phase lengths):** high confidence (95 %). The
  phase lengths are a two-line computation and they were checked by a script;
  the role bookkeeping is the colour bookkeeping of the meetings report's
  Theorem 8.1, read off the chain.
* **Lemma A (the head-on meeting with `c_Z = c_T` is a collision):** high
  confidence (95 %). The argument is three lines: both `T` and `Z` see only
  the leader, both have the trailer's colour, both apply `sigma(c_T)` =
  *towards*, and both move into the leader's node. The only point that could
  fail is the assumption that the pair is rigidly marching when the head-on
  meeting occurs, and Remark A.3 covers the non-marching case by the cluster
  report's Theorem 6.1.
* **Lemmas B, C, D (the same-coloured configurations are fatal):** confidence
  85 %. Each is a small case analysis on the *moves*, and the moves do not
  depend on the bits; the delicate points are (i) the confinement argument in
  Lemma B (the third robot must be kept non-adjacent to the frozen pair while
  it oscillates, and the direction has to be chosen once and for all), and
  (ii) the "all-isolated" conclusions in Lemmas C and D, which are one distance
  computation each. Both lemmas were restricted to the regime that the
  standard chain actually uses ("`Idle` + flip), and Remark 5.1 states the
  restriction explicitly.
* **Lemmas E–G (the bits of `sigma`, `tau`, `rho`, `rho''`):** confidence
  85-90 %. Each of the six conclusions reduces to one of the three
  configurations of Lemmas B, C, D, and I have checked the three
  configurations and their distances by hand (and the two of them that the
  script prints, again by hand). The main risk is not in the reasoning but in
  the *bookkeeping*: in particular in the fact that the lone robot's colour at
  the side meeting must be `c_L` (B1) and at the head-on meeting must be `c_L`
  (B2, Corollary A.2), on which everything rests.
* **Lemma H (the "alone" bit):** confidence 90 % for the statement and its
  proof, and about 70 % for the *scope* of the conclusion. The parity argument
  is a two-line computation on the phase lengths of Lemma 0, but the passage
  from "the lone robot must be `c_L` at every meeting" to "the number of
  alone-rounds must be even" relies on the *whole* standard chain being
  followed, i.e. on Theorem 8.1 of the meetings report, which is itself
  conditional on the "`Idle`" reading of `tau` (item 1 of Section 9). I am
  confident that the bit is off on the tori with `3 | C`, `3 | R` and one of
  `C, R` an odd multiple of 3; I am **not** claiming it on the tori with
  `6 | C` and `6 | R`.
* **The general claims** (the same-colour pair / cluster with arbitrary bits,
  the bits of `pi(c_T)`, `rho'`, `rho'''`, and the bits in the open branches of
  the cluster analysis): not claimed; see Section 9.
* **Statement S:** **still not proved.** What this file adds is that the
  standard chain's rule table is completely determined, *including* the colour
  actions, that the one configuration the meetings report left open (the
  head-on meeting with the lone robot of the trailer's colour) is fatal by a
  collision, that the last conditional case of the cluster report is closed,
  and that the first obstruction to a *bit* (as opposed to a move) exists: the
  parity of the cycle.
