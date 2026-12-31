# Three oblivious robots, one colour, towers allowed: what the structure of the model already forbids

Follow-up to `proof/grid-two-robots.md` (two robots are impossible; three robots with two colours
succeed) and `proof/grid-three-robots.md` (three robots with three colours succeed). This note
attacks the open question of `proof/grid-two-robots.md`, Section 7, item 1:

> can THREE robots with ONE colour (oblivious), with TOWERS ALLOWED, solve terminating exploration on
> grids in the Nagahama-Ooshita-Inoue model (FSYNC, phi = 1, no common chirality)?

**Outcome, in one paragraph.** The full statement G (three oblivious robots cannot solve terminating
grid exploration) is **not proved here**. What is proved is a sharp structural restriction on what such
an algorithm would have to do, sharper and more specific than the expectation recorded in
`proof/grid-two-robots.md` ("any 1-colour algorithm must move all three robots as one collinear unit,
which keeps no marker"). Concretely: with three robots and one colour (i) no robot can ever
distinguish a tower from a lone robot, so the multiplicity that towers provide is *useless* as an
identity resource; (ii) every interior view of the three robots is mirror-symmetric, so the
algorithm can never make a left/right decision away from a wall; (iii) the only configuration in
which the three robots can make *deterministic* progress in the interior, without being destroyed by
the scheduler, is a **dumbbell** (a tower of two robots plus a lone robot adjacent to it); and (iv)
from three of the six interior configuration types (the isolated trio, the tower of two with a
distant third robot, and the tower of three) the scheduler can drive the three robots into a
configuration in which they are pairwise isolated and at distance `>= 3` from every wall, from which
it can keep the visited set inside six nodes; from the remaining three (the dumbbell, the line of three and the L) it either
does the same or forces the three robots into the dumbbell regime, in which the visited set is
confined to one line. Thus a correct one-colour three-robot algorithm would have to keep the robots
in a narrow set of shapes and would have to spend all of its "asymmetry budget" at the walls.
Section 6.2 states exactly what is still missing (the wall phase, the residual interior class, and
the count of excursions into the interior).

Everything below is by hand. The only computation is a 20-line script that checks the
classification of views of Section 4 (Section 7).

---

## 1. The model

I use the model of Nagahama, Ooshita and Inoue (IJNC 12(1):73-102, 2022, Sections 2.1-2.3), exactly as
pinned down in `proof/grid-two-robots.md`, Section 1, and `proof/grid-three-robots.md`, Section 1. I
restate it, and I make the one convention explicit that the whole argument rests on (the
"stabiliser convention" for the scheduler's frame choice).

**Grid.** An anonymous `m x n` grid, `m, n >= 1`; rows `0..m-1` from north, columns `0..n-1` from
west. Robots do not know `m` or `n`. A node is on the **boundary** if it lies in row `0`, row
`m-1`, column `0` or column `n-1`. The **distance of a node to a wall** is
`min(row, m-1-row, col, n-1-col)`. A robot **sees a wall** iff it is at distance 1 from some wall;
equivalently, iff it is on the boundary.

**Robots, lights, towers.** `k` identical robots, each with a light of one of `c` colours and no other
memory. With `c = 1` the robots are **oblivious**: a robot's behaviour does not depend on its own
colour. The robots see, within distance `phi = 1`: the number of robots on their own node (so they
detect **towers**) and the number of robots on each of their four neighbours; a neighbour that does
not exist is shown as a wall. There is no opacity: a robot sees every node within distance 1.

**Views and the scheduler's choice (the convention).** A robot's *local pattern* is

    lambda = (lambda_N, lambda_E, lambda_S, lambda_W),   lambda_d in {wall, 0, 1, 2, 3},

where `lambda_d` is the number of robots on the neighbour in direction `d` (a neighbour holds at most
`2` other robots), together with the number `own` of robots on the robot's own node. With one colour
the whole view is determined by `(own, lambda)`. Let `D4` be the group of the 8 symmetries of the
square acting on the four directions, and let

    Stab(lambda) = { g in D4 : lambda(g(d)) = lambda(d) for every direction d }

be the **stabiliser** of the pattern.

An algorithm is a table that assigns to every canonical view a *direction* (or "stay"); the rule is
written in the canonical frame of the view. The scheduler may apply to each robot, in each round, any
symmetry of the robot's view, i.e. any element of `Stab(lambda)`; the robot then moves in the image
of the rule's direction. Two robots on one node obtain their views independently and may be given
different symmetries. This is exactly the convention of `proof/grid-two-robots.md` Section 1 and of
its machine-checked simulator `search/grid2/model.py` (the `actions` / `actions_amb` functions, where
the adversary's choice set is `{ g(d) : g in Stab(lambda) }`).

**Scheduler.** FSYNC: every robot performs Look-Compute-Move in every round, simultaneously.

**Goal.** *Terminating exploration*: every node is visited, and eventually no robot moves. The
algorithm chooses the initial configuration (a designated start) and must work on every grid of the
family and from that start.

**Conventions used below.** A *frame* of a configuration is a position of the three robots together
with the multiplicities. A robot is **isolated** if no other robot is at distance `<= 1` from it. A
configuration is **collinear** if the three robots lie on one row or one column. A **dumbbell** is a
tower of two robots together with a lone robot at distance 1 from the tower. The **deep region** is
the set of nodes at distance `>= 5` from every wall; a robot in it sees no wall, and after two
moves it is still at distance `>= 3` from every wall (so it still sees no wall).

---

## 2. The literature

I re-checked the grid literature in October 2026 (OpenAlex full-text and citation-graph queries,
the local PDF corpus in `../MobilityMatters/papers`, and the survey file
`../MobilityMatters/data/problems/exploration-luminous.json`). The picture is
the same as in `proof/grid-two-robots.md` Section 2; nothing new touches the one-colour question.

| Paper | Model | Result | Bears on this note? |
|---|---|---|---|
| Bramas, Lafourcade, Devismes, TCS 977:114162 (2023), ICDCN 2021; HAL hal-04206069 | FSYNC, phi = 1, **common chirality** (the scheduler may only rotate, not reflect), **exclusive** (no co-location), **opaque**, **perpetual** exploration | Thm 1: 1 robot never suffices. Thm 3: 2 robots with 2 colours fail. **Thm 4: 3 robots with 1 colour fail.** The proof rests on a "Lemma 4": no execution reaches a configuration in which the three robots are *isolated* and see no wall, because from there the scheduler can keep them in a bounded region | **Closest published result.** It is in a *different* model: chirality (fewer scheduler choices, more algorithm choices), exclusive (no towers), opaque, perpetual. Thm 4 does not transfer as stated. But its *mechanism* (the isolation trap) does transfer, and I prove it here (Lemma 5) in our model, where it is even easier (no chirality) |
| Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021 (LNCS 12754, 95-110) | FSYNC, phi = 1, **no chirality**, exclusive, perpetual | Thm 1: 2 robots never suffice, for any number of colours. Thm 2: 3 robots with 3 colours suffice | Predecessor of the two-robot impossibility; not about one colour |
| Nagahama, Ooshita, Inoue, IJNC 12(1):73-102 (2022), arXiv 2102.06006 | FSYNC, phi = 1 or 2, **towers allowed**, **terminating**, designated corner start | FSYNC, phi = 1, no chirality: 4 robots/3 colours (Alg. 4, Section 4.2.6), 5 robots/2 colours (Section 4.2.8). FSYNC, **phi = 2**, no chirality: 3 robots/2 colours, and **4 oblivious robots/1 colour** (Section 4.2.4, obtained from the phi = 2, 2-colour algorithm by replacing the robot of colour W by *two robots of colour G*, i.e. by a tower) | The source of the model. **Note the tower trick:** the literature already replaces a coloured robot by a tower of two identical robots, but only at phi = 2. Section 4.2.4 is the only published one-colour terminating grid result, and it needs phi = 2 and 4 robots |
| Darwich, Ulucan, Bramas, Lamani, Durand, Lafourcade, TCS 976:114143 (2023) | Torus, FSYNC, phi = 1 | 3 robots/3 colours without chirality; conjectures 3 colours necessary | Torus, perpetual: no |
| Bramas et al., SSS 2024 / TCS 1082:116072 (2026) | ASYNC, exclusive, perpetual | phi = 1 impossible; co-location "may help" | Different scheduler and goal: no |
| Bramas et al., DAM 2025; Beedroids FUN 2022; 77 Shades FUN 2026; Kondo-Kim-Katayama IEICE 2026 D-1-04; Altisen et al. ICDCS 2026; triangular-grid papers (ICDCN 2025) | infinite grid, 3D, phi = 2, obstacles, triangular grids | none | No |

**Forward citations.** OpenAlex gives 10 citing works for Bramas et al. (TCS 2023) and 9 for Rauch
et al. (NETYS 2021); the 2025-2026 entries are on triangular grids, obstacle avoidance, infinite
grids and asynchronous settings. **No paper found** claims or discusses "three robots, one colour,
terminating, grid, towers".

**Verdict.** The exact question (three oblivious robots, one colour, towers, terminating, phi = 1,
no chirality) is not answered in the literature, as far as I could check. Confidence about 85 %; the
residual risk is Japanese domestic reports (IEICE/IPSJ technical reports) and the Kondo-Kim-Katayama
abstract, which I could not read (403). Note in particular that Bramas et al.'s Thm 4 does **not**
give the answer: it is in the *chirality* model (so the scheduler has fewer choices) and in the
*exclusive* model (so the towers that break the three-robot symmetry types are forbidden).

**A remark on Bramas et al.'s Lemma 4.** Their Lemma 4 ("no execution contains a configuration where
the three robots are isolated and do not see any wall") is proved with the claim that "there exist
three transformations such that ... they are still isolated and inside R". That claim is not true for
every configuration (for the three robots on a diagonal `(0,0), (1,1), (2,2)` the middle robot has
no isolated destination on its own; it needs the other two to move simultaneously, which the paper
does not spell out). The *conclusion* of Lemma 4 is nevertheless correct, and in our model it has a
short proof that I give below (Lemma 5): the scheduler makes the three robots oscillate between the
configuration and its translate.

---

## 3. Method

The argument is a structural analysis of the local rules available to an oblivious robot in a
one-colour world, followed by an adversary argument in the interior of the grid.

* **Section 4** classifies all views that three robots with one colour can have, computes the
  scheduler's choice set for each, and extracts three corollaries: no interior chirality, the
  rigidity of forced moves, and the uselessness of multiplicity as an identity resource. This is the
  technical core, and it is the part I check by machine (Section 7).
* **Section 5** turns the classification into an adversary: the isolation trap (Lemma 5), the
  deep-region analysis (Lemma 6) and the behaviour of the dumbbell (Lemma 7).
* **Section 6** combines them into the necessary conditions that any correct one-colour
  three-robot algorithm must satisfy, and states the gap.

---

## 4. The structure of one-colour views of three robots

Throughout, directions are numbered `0 = N, 1 = E, 2 = S, 3 = W`.

### Lemma 1 (the scheduler's choice set)

Let a robot stand at `p` with local pattern `(own, lambda)`. Let the rule of the algorithm prescribe
the direction `d` (in the canonical frame of the view). Then the direction actually taken is
`g(d)` for some `g` in `Stab(lambda)`; in particular

* if `g(d) = d` for all `g` in `Stab(lambda)`, the move is **forced**;
* otherwise the scheduler chooses among `|{ g(d) : g in Stab(lambda) }| >= 2` directions, and if the
  orbit has size 2 the two directions are **mirror images** of each other in the axis that realises
  the stabiliser.

*Proof.* Immediate from the convention of Section 1: the scheduler picks the frame, the frame is an
element of the stabiliser of the view, and the move is the image of the rule's direction. QED

### Lemma 2 (all views of three robots with one colour)

Write a pattern as `own | lambda_N lambda_E lambda_S lambda_W`, using `W` for a wall and `0,1,2` for
the number of robots on the neighbour. A pattern is **feasible** if `own + sum of the neighbour
counts <= 3` (there are only three robots).

The feasible patterns are exactly the following, with the stabiliser order and the orbits of the
four directions given (an orbit `{a,b}` is a two-element mirror choice, an orbit `{a,b,c,d}` means
the scheduler may pick any direction; a *forced* direction is a singleton orbit).

**Interior patterns (no wall visible).** There are exactly eight:

| `own` | pattern | `|Stab|` | orbits | forced directions |
|---|---|---|---|---|
| 1 | `0,0,0,0` (robot alone) | 8 | `{0,1,2,3}` | none |
| 1 | `0,0,0,1` (one neighbour holds 1 robot) | 2 | `{0,2} {1} {3}` | `1` and `3`: the axis through the neighbour |
| 1 | `0,0,0,2` (one neighbour holds a tower of 2) | 2 | `{0,2} {1} {3}` | the axis through the neighbour |
| 1 | `0,0,1,1` (two neighbours hold 1 robot each, adjacent) | 2 | `{0,1} {2,3}` | none |
| 1 | `0,1,0,1` (two neighbours hold 1 robot each, opposite) | 4 | `{0,2} {1,3}` | none |
| 2 | `0,0,0,0` (tower of 2, nothing adjacent) | 8 | `{0,1,2,3}` | none |
| 2 | `0,0,0,1` (tower of 2, one robot adjacent) | 2 | `{0,2} {1} {3}` | the axis through the neighbour |
| 3 | `0,0,0,0` (tower of 3) | 8 | `{0,1,2,3}` | none |

**Patterns with a wall.** A robot on a side sees one wall; a robot on a corner sees two. The
feasible wall patterns are those of the table above in which one or two entries are `W`; for
completeness the ones that occur are

| `own` | pattern | `|Stab|` | orbits | comment |
|---|---|---|---|---|
| 1 | `0,0,0,W` (alone on a side) | 2 | `{0,2} {1} {3}` | the wall direction and its opposite are fixed; the two along-wall directions form the mirror choice |
| 1 | `0,0,W,W` (alone on a corner) | 2 | `{0,1} {2,3}` | the two empty (interior) directions form the mirror choice; the two walls are fixed |
| 1 | `0,0,1,W` | 1 | `{0} {1} {2} {3}` | **asymmetric**: the rule alone decides the move |
| 1 | `0,1,1,W`, `0,1,W,W`, `0,0,2,W` | 1 | `{0} {1} {2} {3}` | asymmetric |
| 2 | `0,0,1,W` | 1 | `{0} {1} {2} {3}` | asymmetric |
| 2 | `0,0,W,W`, `0,W,0,W` | 2 resp. 4 | `{0,1} {2,3}` resp. `{0,2} {1,3}` | mirror choices |
| 3 | `0,0,W,W`, `0,W,0,W` | 2 resp. 4 | `{0,1} {2,3}` resp. `{0,2} {1,3}` | mirror choices |

The four patterns with `|Stab| = 1` are the only ones in which the *rule alone* determines the move;
in each of them the pattern contains a wall, i.e. the asymmetry is bought with a wall.

*Proof.* A pattern is determined, up to the symmetries of the square, by the multiset of its four
entries and their arrangement. Because there are only three robots, `own + sum lambda <= 3`, and the
cases are as listed. The stabiliser and the orbits are computed directly: `Stab(lambda)` is the set
of the eight symmetries that fix the pattern; its action on the four directions gives the orbits,
and a direction is *forced* iff its orbit is a singleton. For the interior patterns: a pattern with
all four entries equal (`0,0,0,0`, with `own` = 1, 2 or 3) is fixed by all of `D4`; a pattern with
exactly one nonzero entry is fixed by the reflection in the axis through that entry (in the
canonical form the nonzero entry sits at index 3, and the two reflections fix directions 1 and 3);
a pattern with two equal nonzero entries in adjacent positions is fixed by the reflection in the
corresponding diagonal; a pattern with two equal nonzero entries in opposite positions is fixed by
the Klein four-group. A pattern containing a wall and three different values is fixed by no
nonidentity symmetry, and the remaining cases are the ones tabulated. QED

(The table is checked by the script of Section 7.)

### Corollary 3 (no chirality in the interior; multiplicity is not an identity)

**(a)** Every feasible *interior* pattern of Lemma 2 has a reflection in its stabiliser. In
particular, the scheduler's choice set for any interior move is a set of mirror-image directions
(a pair) or all four directions; it is never a singleton *unless* the rule prescribes one of the
two directions of the axis through a unique occupied neighbour.

**(b)** *No robot can ever see a tower and a lone robot in two different directions.* Indeed, if a
robot sees `2` robots in one direction and `1` robot in another, then those two neighbours plus the
robot itself are four distinct robots. With three robots this is impossible, so the patterns
`0,0,2,1` and its variants never occur: the asymmetric interior patterns of Lemma 2 are absent, and
the only asymmetric patterns of Lemma 2 all contain a wall.

*Proof.* (a) is the table of Lemma 2: the stabilisers of the eight interior patterns have orders
`8, 2, 2, 2, 4, 8, 2, 8`, and each of them contains a reflection (the Klein four-group contains two
reflections). (b) is the counting argument, plus the feasibility condition of Lemma 2. QED

Corollary 3(b) is the precise reason why the "tower trick" of Nagahama et al. (Section 4.2.4: replace
a coloured robot by two robots of another colour) does not work at `phi = 1` with three robots: with
`phi = 1` and three robots, **a tower is not identifiable**: whenever a robot sees a tower, it sees
nothing else, and vice versa. The only extra information a tower carries is *co-location*, and
co-location is exactly what destroys the two symmetric interior types of Lemma 2 (the line of three
and the L) in the scheduler's favour, not in the algorithm's.

### Lemma 4 (rigidity: what a forced move can be)

Let a robot be in the interior (no wall visible).

1. If it has **no** occupied neighbour, its view is `1 | 0,0,0,0` and the scheduler may send it in
   any of the four directions: **no move is forced**.
2. If it has **exactly one** occupied neighbour, then the forced directions are the two directions
   of the axis through that neighbour (towards it, away from it); the two perpendicular directions
   form the scheduler's mirror choice. So a forced move is *along the line through the unique
   neighbour*.
3. If it has **two** occupied neighbours, no direction is forced: the scheduler chooses between the
   two occupied directions and the two empty ones (for the opposite case) or between the two pairs
   (for the adjacent case).

*Proof.* Lemma 2, restricted to the eight interior patterns, and the observation that a direction is
forced iff its orbit is a singleton. In case 2 the stabiliser is the reflection in the axis through
the unique occupied neighbour, which fixes exactly that axis. In case 3 the stabiliser is a diagonal
reflection (adjacent neighbours) or the Klein four-group (opposite neighbours), neither of which
fixes a direction. QED

**Interpretation.** In the interior, a robot can be *forced* to do something only along a line
determined by a unique neighbour; every other decision is a coin flip between two mirror images.
With three robots and one colour the three robots therefore behave like a rigid body that can only
move along its own axes, plus a scheduler that chooses the side whenever the body wants to turn.
This is the "side memory" phenomenon of Rauch et al. and of `proof/grid-two-robots.md` Theorem 1,
now in a one-colour, tower-allowing model.

---

## 5. The adversary

### Lemma 5 (the isolation trap)

Suppose that at some time the three robots are pairwise isolated (pairwise distance `>= 2`) and at
distance `>= 3` from every wall. Then the scheduler can keep the whole execution inside a set of at
most six nodes: there is an execution in which the three robots oscillate between a configuration `C`
and a configuration `C'`, where `C'` is the translate of `C` by one step, and the visited set is
`C union C'` (at most six nodes).

*Proof.* All three robots see the same view: `1 | 0,0,0,0` (they are alone, and they see no wall).
Hence the same rule applies to all three, and by Lemma 1 (pattern `1 | 0,0,0,0`, stabiliser `D4`)
the scheduler may move each of them in any of the four directions, independently.

The scheduler moves all three robots by the *same* direction `d`. The relative positions are
unchanged, so the three robots are still pairwise isolated; and since each of them was at distance
`>= 3` from every wall, after the move each is still at distance `>= 2` from every wall, so none of
them sees a wall. In the new configuration `C'` the three robots have the same view again, so the
scheduler moves all three by `-d`, returning to `C`. The configuration alternates between `C` and
`C'`, and the visited set is `C union C'`, of size at most 6. (If the rule for the view
`1 | 0,0,0,0` is "stay", the three robots never move at all, which is even better.) QED

**Remark (a stronger version).** The hypothesis "distance `>= 3` from every wall" can be weakened to
"the robots see no wall", i.e. "distance `>= 2`"; then the scheduler has to choose the three
directions separately, avoiding the directions that would lead a robot onto the node of a wall
(at most two per robot) and avoiding the pairs of directions that would make two robots at distance 2
or 3 move towards each other. That version needs a short case analysis on the safe directions of
the three robots, which I did not write out; the weaker version proved above is the one used in
Lemma 6, where the trap is always reached after a single round and the robots are therefore still at
distance `>= 3` from every wall.

**Consequence.** A correct algorithm must never reach a configuration in which the three robots are
pairwise isolated and at distance `>= 3` from every wall. On a large grid such a configuration is
fatal: the visited set is bounded by six nodes, so most nodes are never visited and the algorithm
does not solve terminating exploration. (Compare Bramas et al.'s Lemma 4, whose conclusion is the
same but whose model is different: their proof is in the chirality + exclusive model, and their
hypothesis is the slightly stronger "see no wall".)

### Lemma 6 (the deep region: what the scheduler can do)

Let the three robots be in the deep region (all at distance `>= 5` from every wall), so that they see
no wall, and so that after two rounds they are still at distance `>= 3` from every wall and can be
trapped by Lemma 5. Classify the configuration by the
adjacency structure of the three robots (`~` means distance 1):

* **(T1)** no two robots are adjacent and none is co-located;
* **(T2)** a tower of two robots and a lone robot at distance `>= 2` from the tower;
* **(T3)** a **dumbbell**: a tower of two robots and a lone robot at distance 1 from it;
* **(T4)** a tower of three robots;
* **(T5)** three distinct nodes with exactly one adjacent pair;
* **(T6)** three distinct nodes with two adjacent pairs (a straight line of three, or an L).

These six types exhaust the possibilities (three robots on a grid: the adjacency graph of the three
positions is either empty, a single edge, or a path of two edges; co-location is the "tower" case).

**(T1) is fatal** by Lemma 5.

**(T4) is fatal.** The three robots of the tower have the view `3 | 0,0,0,0`, whose stabiliser is
`D4`: the scheduler may send each of the three robots to any of the four neighbours, independently.
It sends them to three distinct neighbours, say `p+N, p+E, p+S`, which are pairwise at distance 2:
the result is of type (T1) with no wall in sight, hence fatal by Lemma 5. (If the rule is "stay",
the robots never move: also fatal.)

**(T2) is fatal, in one round.** The two robots of the tower see nothing (the lone robot is at
distance `>= 2`, so no neighbour of the tower holds a robot) and have the view `2 | 0,0,0,0`, whose
stabiliser is `D4`: the scheduler may move each of them to any neighbour, independently. It sends
them to `p+N` and `p+S` (opposite directions), where `p` is the tower's node. The lone robot also
sees nothing (the tower is at distance `>= 2`, hence not adjacent) and has the view `1 | 0,0,0,0`,
so the scheduler may move it to any of its four neighbours. It chooses one that is at distance `>= 2`
from `p+N` and from `p+S`: such a neighbour exists, because a node `X` forbids at most one of the
neighbours of `s` whenever `dist(s,X) >= 1` (if `dist(s,X) = 1` the only forbidden neighbour is `X`
itself; if `dist(s,X) = 2` it is the one "towards" `X`; if `dist(s,X) >= 3` it forbids none), and
`dist(s, p+N) >= 1` and `dist(s, p+S) >= 1` hold because `dist(s,p) >= 2`. At most two of the four
neighbours are forbidden. The two tower robots are at distance 2 from each other. The result is of
type (T1) with no wall in sight: fatal by Lemma 5.

**(T3) (the dumbbell) is the only survivor.** Let the tower be at `p` and the lone robot at `p+u`.
The tower's robots have the view `2 | 0,0,0,1` (one neighbour, the lone robot) and the lone robot
has the view `1 | 0,0,0,2` (one neighbour, the tower). By Lemma 1 each of them has a choice set
equal to one of: "towards the other" (forced), "away from the other" (forced), or "one of the two
perpendicular directions" (the scheduler's mirror choice). The outcomes are:

* tower "towards" and lone "away": the dumbbell **translates rigidly** by `+u` (the tower to `p+u`,
  the lone robot to `p+2u`); the shape is preserved and the axis is preserved;
* tower "towards" and lone "towards": both land on `p+u`: a tower of three, type (T4), fatal;
* tower "away" and lone "away": the tower at `p-u`, the lone at `p+2u`, distance 3: type (T2), fatal;
* tower "away" and lone "towards": the dumbbell translates rigidly by `-u` (with the tower leading);
* tower "towards" and lone "perpendicular": the axis rotates by 90 degrees and the dumbbell
  translates perpendicular to its old axis; the *side* of the rotation is the scheduler's choice;
* tower "away" and lone "perpendicular", or tower "perpendicular" and lone "away": the tower and
  the lone robot end up 3 apart: type (T2), fatal;
* tower "perpendicular" and lone "towards": the axis rotates by 90 degrees, the side being the
  scheduler's choice;
* tower "perpendicular" and lone "perpendicular": if the scheduler takes the *same* perpendicular
  direction for both, the dumbbell translates perpendicular to its axis; if it takes opposite
  directions, the two parts end up 3 apart: type (T2), fatal.

So from a dumbbell the scheduler can always either reach a fatal configuration (types (T1), (T2),
(T4)) or keep the three robots in the dumbbell regime, in which the dumbbell translates along a
line, possibly with 90-degree rotations whose side the scheduler chooses, or oscillates in place.

**(T6), the L-shape `{A at p, B at p+u, C at p+v}` with `u` perpendicular to `v`.** The corner `A`
sees two occupied neighbours at right angles, i.e. it has the canonical view `1 | 0,0,1,1`, whose
stabiliser is the reflection in the corresponding diagonal; its choice set is "the two occupied
directions" or "the two empty ones". The two arms `B` and `C` each see one robot and are rigid along
their own axis, with the choice sets "towards the corner", "away from the corner", and the two
perpendicular directions. The scheduler's best play is to take an *empty* direction for the corner
(`-u` or `-v`) and to move the two arms *away* from the corner: then the three robots are pairwise at
distance 2 or more (e.g. at `p-u`, `p+2u`, `p+2v`), i.e. type (T1): fatal. This is possible unless
one of the arms is prescribed "towards the corner" (and then that arm lands on the corner's node,
giving type (T5), unless the other arm lands there as well, giving the dumbbell (T3)). If the corner
takes an *occupied* direction it lands on the node of an arm, and the configuration becomes a pair
plus a lone robot (type T5), a tower plus a lone robot (type T2), or the dumbbell (type T3).
**So the L-shape is never better for the algorithm than type (T5), type (T3) or type (T1).**

**(T6), the straight line `{A at p, B at p+u, C at p+2u}`.** The middle robot `B` sees two occupied
neighbours in opposite directions, i.e. it has the canonical view `1 | 0,1,0,1`, whose stabiliser is
the Klein four-group; its choice set is "the two occupied directions" (onto `A` or onto `C`) or "the
two empty (perpendicular) directions". The two ends are rigid along the line, with the choice sets
"towards the middle", "away from the middle", and the two perpendicular directions. If the middle
robot is prescribed a perpendicular direction, the scheduler takes it (to `p+u+v` or `p+u-v`); then
each end has to move to a node that is not adjacent to the middle robot's new node, and the scheduler
can do so unless an end is prescribed "towards the middle" (such an end would land at `p+u`, which is
adjacent to the middle robot's new node). If both ends can move, the three robots end up pairwise at
distance 2 or more, i.e. type (T1): fatal. Otherwise the outcome is of type (T5) (a pair plus a lone
robot), type (T2) (a tower plus a lone robot) or type (T3) (the dumbbell, when one end lands on the
middle robot's node while the other end moves away). **The line is therefore never better for the
algorithm than type (T5), type (T3) or type (T1).**

**(T5) `{A at p, B at p+u, C at s}` with `dist(s,p) >= 2` and `dist(s,p+u) >= 2`.** The robot `C`
sees nothing and is free (Lemma 2: the view `1 | 0,0,0,0`). `A` and `B` each see one robot and are
rigid along the axis of the pair.

* If `dist(s,p) >= 3` and `dist(s,p+u) >= 3`: the scheduler moves `A` to `p-u` and `B` to `p+2u`
  ("away from each other"; if a rule prescribes "towards the other" instead, the two robots meet
  and the configuration becomes type (T2), which is fatal). The two robots are then 3 apart, and the
  scheduler moves `C` to a neighbour of `s` that is at distance `>= 2` from both `p-u` and `p+2u`;
  as in (T2) above, each of `p-u` and `p+2u` forbids at most one of the neighbours of `s`, so a
  good one exists. The result is of type (T1): fatal, in one round.
* If `dist(s,p) = 2` or `dist(s,p+u) = 2`: the scheduler moves `C` to a common neighbour of `C` and
  the pair member at distance 2, choosing one that is not the node of the other pair member (such a
  neighbour always exists: two nodes at distance 2 have two common neighbours, at most one of which
  is the node of the other pair member). The result is an L-shape or a line through the pair, i.e.
  type (T6), which by the two paragraphs above is never better for the algorithm than type (T5),
  type (T3) or type (T1).

**Summary of Lemma 6.** In the deep region, the scheduler can always reach one of the following,
and it can do so in at most two rounds:

* **(i)** the isolation trap of Lemma 5 (visited set bounded by six nodes); or
* **(ii)** the dumbbell regime of Lemma 7 (the dumbbell translates along a line, possibly turning
  with an adversarial side, or oscillates in a bounded set); or
* **(iii)** the residual class of types (T5) and (T6), in which two of the robots stay adjacent and
  the third one keeps its distance. In that class the pair can only translate along its own axis
  (its members either swap or translate, since a perpendicular move breaks the pair and gives type
  (T1), (T2) or (T3)), so the three robots stay in the neighbourhood of one line; but the *axis* of
  the pair is not pinned down, and I do not claim a global confinement for this class
  (see Section 6.2).

In no case can the three robots make a *left/right* decision in the interior: by Corollary 3(a)
every interior choice is a mirror choice, and the scheduler takes it.

### Lemma 7 (the dumbbell regime is confined)

Suppose the three robots are always in the dumbbell configuration (a tower of two and a lone robot
adjacent to it) and the configuration is always rigid in the sense of Lemma 6(T3). Then the visited
set is contained in the union of

* a single row or a single column (the line along which the dumbbell translates), and
* at most six further nodes (the cells of the oscillation, or of the four-cycle, if the dumbbell
  rotates instead of translating).

In particular, if the dumbbell stays in the deep region forever, the visited set is contained in one
line and a bounded set.

*Proof.* By Lemma 6(T3) the dumbbell either (a) translates rigidly along its axis, in which case the
axis never changes and all visited nodes lie on that line; (b) oscillates between two configurations
that differ by a swap of the tower and the lone robot, in which case the visited set is the two
configurations (at most six nodes); or (c) rotates by 90 degrees at every step, in which case the
lone robot performs a walk that alternates a horizontal and a vertical step. In case (c) the
scheduler chooses the side of every rotation, and it can choose them so that the walk goes around a
unit square (east, north, west, south, east, ...), which is again a bounded set of nodes. QED

**The wall.** When the dumbbell reaches a wall, the views change (the wall is visible) and the
algorithm's wall rules take over. The scheduler's options there are: the lone robot may be forced
back (its view is `1 | 0,0,0,2` plus a wall, whose stabiliser is a single reflection, so the forced
directions are the axis through the tower and the wall, and the two perpendicular directions are a
mirror choice); the tower may be forced onto the lone robot, away from it, or perpendicular. In
short, at a wall the dumbbell may bounce, may turn (a 90-degree turn whose *side* is the
scheduler's choice), may split, or may form a tower of three. **Every one of these is a
mirror-choice-or-forced decision, and in particular the direction of a turn is always the
scheduler's.** If the dumbbell always turns at a wall, then after the first turn it lives on the
border of the grid (a turn at the east wall puts it on the east border column, a turn at the north
wall puts it on the north border row, and so on), so the visited set is contained in the border frame
plus the initial line.

---

## 6. What the argument proves, and what it does not

### 6.1 The results

**Theorem A (necessary conditions for a correct one-colour three-robot algorithm).**
Let `A` be an algorithm with three robots, one colour, towers allowed, in the model of Section 1, and
suppose that `A` solves terminating exploration on all grids of some family. Then, in every
execution of `A` on a large grid:

1. the three robots never reach a configuration in which they are pairwise isolated and at
   distance `>= 3` from every wall (Lemma 5);
2. whenever the three robots are all in the deep region, then within two rounds the configuration
   is one of: the isolation trap of (1); the dumbbell regime of Lemma 7; or the residual class of
   types (T5)/(T6) of Lemma 6, in which two robots stay adjacent and the third keeps its distance;
3. in particular, whenever the three robots are all in the deep region, no robot can make a
   left/right decision: every interior choice is a mirror choice, and the scheduler takes it
   (Corollary 3(a), Lemma 4);
4. in the dumbbell regime the visited set is contained in one line and at most six further nodes
   (Lemma 7), and if the dumbbell turns at every wall it never leaves the border frame.

*Proof.* Immediate from Lemmas 5, 6, 7 and Corollary 3. QED

**Theorem B (the dumbbell regime does not explore).**
Let the three robots always be in the dumbbell configuration and always move rigidly (Lemma 7). Then
the visited set is contained in one line plus six nodes. In particular, on a grid with `m, n >= 12`
such an algorithm does not solve terminating exploration, since some node off that line is never
visited.

*Proof.* Lemma 7. QED

**Corollary (the report's expectation, sharpened).** The expectation recorded in
`proof/grid-two-robots.md` Section 7 item 1 was that "any 1-colour algorithm must move all three
robots as one collinear unit, which keeps no marker". This is confirmed and sharpened: the rigid
collinear unit that survives the scheduler's attack in the interior is not any collinear trio but
specifically the **dumbbell** (a tower of two robots with a lone robot next to it); from the other
five interior configuration types the scheduler either reaches the isolation trap within two rounds
or forces the three robots into the dumbbell regime. And
the reason a unit cannot keep a marker is now precise (Corollary 3(b)): with three robots and one
colour, *a tower cannot be told apart from a lone robot*, so the only asymmetry available in the
interior is the shape of the formation itself, and every formation of three robots that is not
collinear is destroyed by the scheduler.

### 6.2 The gap: what is still missing

Statement G ("three oblivious robots with one colour cannot solve terminating grid exploration") is
**not proved**. The missing pieces are three, and they are the same kinds of pieces that the
two-robot proof of `proof/grid-two-robots.md` also had to fight:

* **(G-a) The wall phase.** Lemma 6 covers the deep region (the interior, at distance `>= 5` from
  every wall). Near the walls the views are asymmetric (Lemma 2: the four patterns with a trivial
  stabiliser all contain a wall), so the algorithm has strictly more power there, and the scheduler's
  choice sets are larger (`{0,1,2,3}` in the asymmetric cases). A complete argument has to analyse
  the configurations in which at least one robot is within distance 3 of a wall, with the same
  "strip state" machinery as `proof/grid-two-robots.md` Lemmas 5-6, but now for three robots and
  for the six types of Lemma 6. I did not do this. The *shape* of the argument is favourable: the
  wall phase is where the visited set is automatically confined to a frame, so one only has to show
  that the robots cannot use the wall phase to re-enter the deep region in a *useful* way; Lemma 6
  says that the only useful way is the dumbbell, and Lemma 7 confines the dumbbell to the border
  frame after the first turn.
* **(G-b) The residual interior class.** In Lemma 6(iii) the three robots form a pair plus a distant
  third robot, and the pair drifts along its own axis. I do not show that the axis cannot change,
  and therefore I do not claim that the visited set of that class is confined to a line.
* **(G-c) The number of excursions.** Even if the deep region only contributes lines and bounded
  sets (Lemmas 6 and 7), the robots may enter and leave the deep region many times, and each
  excursion may contribute a different line. The two-robot proof bounds the number of such
  macro-steps by a finite-state argument (its Lemma 6, the "strip states" and the greedy choice of
  the axis). That argument has to be redone here, for three robots; the state space is larger but
  still finite (there are no colours, so a state is three positions modulo a translation and a
  reflection).

All three gaps are "global" rather than "local": the local structure (Lemmas 1-4) is completely
pinned down, and the isolation trap (Lemma 5) and the dumbbell confinement (Lemma 7) are proved.

### 6.3 How the answer would look, in either direction

* If the wall phase cannot be escaped (as I expect, given that every interior decision is a mirror
  choice and the walls are the only source of asymmetry), then G is true and the lower bound
  "three robots with one colour cannot do terminating grid exploration" joins Theorem 1 of
  `proof/grid-two-robots.md`; the survey's `grid-fsync-stop` variant would then read "4 robots and 3
  colours, or 5 robots and 2 colours; three robots need at least 2 colours".
* If the wall phase *can* be escaped, the escape must use the one asymmetry that the deep region
  does not have: a wall in the view. Since with three robots a tower is invisible as such
  (Corollary 3(b)), such an algorithm would have to build its "marker" out of the *geometry* of the
  formation plus a wall, and the marker would have to survive the scheduler's mirror choices. That
  is a design problem, and it is the natural next step: one could try to write down a one-colour
  three-robot algorithm and see where it breaks.

---

## 7. Computer check

One small script, used to check the classification on which the whole argument rests (Lemma 2 and
Corollary 3). It enumerates all `5^4` neighbour patterns and the three values of `own`, computes the
canonical form, the stabiliser, the orbits of the four directions and the forced directions, and
reports the feasible patterns (those with `own + sum <= 3`) and, among them, the interior ones that
have a reflection in their stabiliser. Output: the table of Lemma 2, and

    interior feasible patterns whose stabiliser has NO reflection: 0

which is Corollary 3(a). The check took 0.03 s of CPU on one core. The script (run outside the
repository, from a temporary directory) is:

```python
"""Check the hand-made classification of 1-colour views of 3 robots (phi = 1)."""
import itertools

ENC = {"wall": (99,), 0: (0,), 1: (1,), 2: (2,), 3: (3,)}
DEC = {v: k for k, v in ENC.items()}
ROT = [tuple((i + k) % 4 for i in range(4)) for k in range(4)]
REFL = [tuple((k - i) % 4 for i in range(4)) for k in range(4)]
SYMS = ROT + REFL

def canon(pat):
    e = [ENC[v] for v in pat]
    best = min(tuple(e[g[i]] for i in range(4)) for g in SYMS)
    return tuple(DEC[v] for v in best)

def stabiliser(c):
    return [g for g in SYMS if all(c[g[i]] == c[i] for i in range(4))]

def orbits(c):
    st = stabiliser(c)
    out = []
    for d in range(4):
        o = frozenset(g[d] for g in st)
        if o not in out: out.append(o)
    return out

rows = set()
for vals in itertools.product(["wall", 0, 1, 2, 3], repeat=4):
    for own in (1, 2, 3):
        rows.add((own, canon(vals)))

def feasible(c, own):
    return own + sum(v for v in c if v != "wall") <= 3

print("FEASIBLE patterns (own + sum(neighbours) <= 3).")
for own, c in sorted(rows, key=lambda t: (t[0], tuple(ENC[v] for v in t[1]))):
    if not feasible(c, own): continue
    ors = orbits(c)
    forced = [d for d in range(4) if frozenset([d]) in ors]
    print("%3d  %-22s |stab|=%d  orbits=%s  forced=%s" %
          (own, ",".join(str(v) for v in c), len(stabiliser(c)),
           [sorted(o) for o in ors], forced))

bad = 0
for own, c in rows:
    if "wall" in c or not feasible(c, own): continue
    if not any(g in REFL for g in stabiliser(c)): bad += 1
print("interior feasible patterns whose stabiliser has NO reflection:", bad)
```

No other computation was used; the adversary arguments of Section 5 are by hand.

---

## 8. Caveats

* **The model.** I use the Nagahama-Ooshita-Inoue model with towers, no opacity, and the
  stabiliser convention for the scheduler's frame choice (Section 1). Two consequences worth
  flagging. (i) *Towers are used essentially*: the dumbbell of Lemma 6(T3) is the only surviving
  interior configuration, and it exists because two robots may share a node. In the exclusive model
  the dumbbell does not exist, and by Corollary 3(b) the interior becomes even more hostile: with
  three robots and one colour and no co-location, the only interior configurations are the isolated
  trio, the line of three and the L, and the last two are driven by the scheduler into the trap or
  into the residual class of type (T5) (Lemma 6; the dumbbell (T3) and the towers (T2), (T4) are
  excluded by the model). So excluding the exclusive model makes the impossibility *easier*, not
  harder. (ii) *Independent frames for the two robots of
  a tower*: the scheduler chooses the frame of each robot separately, which is what allows the
  tower to split (Lemma 6, types T2 and T4). If co-located robots with equal views were forced to
  move identically, a tower would move as a rigid pair; the isolation trap of Lemma 5 would still
  work (its three robots are isolated, hence not co-located), but the analyses of types T2 and T4
  would have to be redone, and the two tower robots could no longer be separated. This is the same
  caveat as in `proof/grid-two-robots.md` Section 6.
* **Chirality.** Everything above is in the *no chirality* model, where the scheduler may apply any
  of the 8 symmetries of the view. Bramas et al.'s Theorem 4 is in the *chirality* model, where the
  scheduler may apply only the 4 rotations; their result therefore does not transfer, and their
  Lemma 4 mechanism is the one I re-prove here (Lemma 5) in the stronger setting. Conversely, my
  results say nothing about the chirality model with one colour and three robots: with chirality the
  interior patterns that are asymmetric in a *directional* sense become usable, and Bramas et al.
  prove that even then three oblivious robots fail (in the exclusive, perpetual model).
* **The "deep region" threshold.** Lemma 6 is stated for the deep region (distance `>= 5` from
  every wall), which is what two rounds of moves plus the hypothesis of Lemma 5 need. The threshold
  is not sharp and plays no role in the qualitative statement.
* **What Lemma 6 does *not* claim.** Lemma 6 is a statement about the *scheduler's* options; it
  does not claim that the algorithm has no other behaviour. In the types (T5) and (T6) the outcome
  depends on the rules of the algorithm, and I have only shown that those outcomes are never better
  for the algorithm than type (T5), type (T3) or type (T1); the residual class is listed in the gap
  (G-b).
* **Confidence.** Lemmas 1-5 and Corollary 3 are mechanical and (for Lemma 2) machine-checked:
  confidence 95 %. Lemma 6 is a hand case analysis whose delicate points are the line and the
  L-shape (type T6), where the outcome depends on the rules and where I only claim "no better than
  type (T5), type (T3) or type (T1)": confidence 80 %. Theorem A and Theorem B follow from them and are solid given
  Lemma 6: confidence 80 %. **Statement G itself: not established; my honest expectation is that it
  is true, at the level of 70 %, with the wall phase (G-a) being the place where the argument would
  have to be completed.**

---

## 9. What remains open

1. **Statement G.** Not proved. The three missing pieces are the wall phase (G-a), the residual
   interior class (G-b), and the count of excursions into the deep region (G-c); see Section 6.2.
2. **A one-colour three-robot algorithm.** If one exists, it must (i) never let the three robots be
   pairwise isolated while they are at distance `>= 3` from every wall, (ii) keep them in the dumbbell
   or in the residual
   (T5)/(T6) class whenever they are in the deep region, and (iii) use the walls as its only source
   of asymmetry. Section 6.3 lists the design constraints. I do not know whether such an algorithm
   exists; the natural attempt (a dumbbell sweeping columns, using the third robot as a marker)
   fails at the first step, because with three robots the marker cannot be recognised
   (Corollary 3(b)).
3. **The exclusive model.** With one colour, three robots and no co-location, the interior is even
   more constrained (only the line of three and the L survive as shapes, and the scheduler drives
   both into the trap or into the residual class). A short impossibility proof for that model would
   be a useful complement.
4. **The phi = 2 comparison.** Nagahama et al. (Section 4.2.4) obtain four oblivious robots at
   phi = 2 by replacing a coloured robot with a tower. The present analysis says why the same trick
   needs phi = 2: at phi = 2 a robot sees the *shape* of a two-robot cluster from a distance, which
   at phi = 1 it cannot do.
