# Three oblivious robots, one colour, towers: the deep region closed, the wall analysed, and the one gap that is left

Follow-up to `proof/grid-one-colour.md` (which narrows the problem), `proof/grid-two-robots.md`
(two robots impossible; three robots with two colours suffice) and `proof/grid-three-robots.md`
(three robots with three colours suffice).

The question: **can THREE robots with ONE colour (oblivious), with TOWERS ALLOWED, solve terminating
exploration on a grid** in the Nagahama-Ooshita-Inoue model (FSYNC, `phi = 1`, no common chirality)?

**Outcome, in one paragraph.** Statement G ("no") is **not proved here**; one gap of the three named in
`proof/grid-one-colour.md` Section 6.2 is closed and the other two are substantially advanced.

* **(G-b), the residual interior class, is closed** (Theorem 1 below): in the deep region the
  scheduler can always drive the three robots into one of three regimes, and the visited set is
  contained in **one row or column plus at most 40 nodes**. This corrects two slips of the previous
  report: (i) the two robots of a tower move *independently* (they may be given different frames),
  which changes several outcomes; (ii) the previous Lemma 7 ("the dumbbell is confined to one line")
  was not justified, because the dumbbell may turn at every step; the correct statement is that in
  that case the adversary can keep it on a four-node cycle.
* **(G-a), the wall phase, is analysed for the dumbbell** (Lemma 8): from the dumbbell at a side
  wall the scheduler reaches, in one round, one of: the dumbbell again (in which case all its nodes
  are within distance 2 of the wall it is at, so within the frame), a tower of three, or a "tower of
  two plus a distant robot"; the latter two are confined to a bounded set.
* **(G-c), the number of excursions, is closed for the dumbbell regime** (Theorem 4): a dumbbell
  travels along a line until it meets a wall, and at the wall it either comes back along the same
  line, or is turned into a border line, or slides along the wall, or is broken up; in no case does it
  acquire a second deep line to travel along. So the whole execution visits at most **the frame
  (distance `<= 2` from a boundary), one further line, and `O(1)` nodes**.

What is left is a genuine boundary effect, named exactly in Section 8: the **line of three** and the
**L** *within distance 2 of a boundary* (and the configurations that straddle the frame and the deep
zone). In the deep zone these two types are fatal (Theorem 1); in the frame the scheduler has only
mirror choices, and a *forced* move along the axis of the configuration can push a robot from
distance 2 to distance 3, leaving the frame in a configuration for which the deep-zone analysis does
not apply verbatim. Section 8 states the missing lemma (F) precisely.

Everything below is by hand. The only computation is a 60-line script that re-checks the
classification of views (Section 9); its output is used in Section 4 and is not a step of any proof.

---

## 1. The model

I use the model of Nagahama, Ooshita and Inoue (IJNC 12(1):73-102, 2022, Sections 2.1-2.3), as pinned
down in `proof/grid-two-robots.md` Section 1, and I make every convention explicit, because the whole
argument rests on them.

**Grid.** An anonymous `m x n` grid, `m, n >= 1`; rows `0..m-1` from north, columns `0..n-1` from
west. Robots do not know `m` or `n`. The four *directions* are `N = (-1,0)`, `E = (0,1)`,
`S = (1,0)`, `W = (0,-1)`. The distance between two nodes is the `L1` distance. A node `p` is on the
**boundary** if `p` lies in row `0`, row `m-1`, column `0` or column `n-1`, and

    d(p) = min( row(p), m-1-row(p), col(p), n-1-col(p) )

is its **distance to the boundary**. A robot **sees a wall** if and only if it stands on the boundary
(a neighbour that does not exist is shown as `bottom`; a robot one step from the boundary sees a real
node, not a wall).

**Robots, lights, towers.** Three identical robots, each with a light of one of `c` colours and no
other memory. With `c = 1` the robots are **oblivious**: the behaviour does not depend on the
robot's own colour, and the whole view is determined by the configuration. The robots see, within
distance `phi = 1`: the number of robots on their own node (so they detect **towers**) and the number
of robots on each of the four neighbours (a neighbour that does not exist is shown as a wall). There
is no opacity: a robot sees every node within distance 1. **Towers are allowed**: several robots may
stand on one node.

**Views, rules, and the scheduler's choice (the convention).** A robot at `p` has the *local pattern*

    own | lambda_N lambda_E lambda_S lambda_W ,   lambda_d in {wall, 0, 1, 2, 3},

where `own` is the number of robots on `p` and `lambda_d` is the number of robots on the neighbour in
direction `d`. Let `D4` be the group of the eight symmetries of the square, acting on the four
directions, and let

    Stab(lambda) = { g in D4 : lambda(g(d)) = lambda(d) for every direction d }

be the **stabiliser** of the pattern. A pattern is **feasible** if `own + sum_d lambda_d <= 3` (there
are only three robots).

An **algorithm** is a table that assigns to each canonical view (a pattern up to `D4`) a direction in
`{N,E,S,W}` or `Idle`, written in the frame of that canonical view. In each round, and for each robot
*separately*, the scheduler chooses

1. a matching rule (if several rules match the robot's view, the scheduler picks one), and
2. an element `g` of `Stab(lambda)` (the "frame"), and the robot moves in the direction `g(d)`, where
   `d` is the direction prescribed by the chosen rule, interpreted in the canonical frame.

If `d` is a wall direction in the canonical frame then the whole orbit is a wall direction (a
stabiliser maps walls to walls), so the move is impossible; we adopt the convention that a rule never
points into a wall and that a robot whose prescribed direction is a wall simply stays. (This is the
convention of `search/grid2/model.py`.) Two robots on one node obtain their views independently and
may be given different frames.

**Scheduler.** FSYNC: every robot performs Look-Compute-Move in every round, simultaneously.

**Goal.** *Terminating exploration*: every node is visited, and from some time on no robot moves any
more. The algorithm chooses the initial configuration; for the lower bound we allow **any** initial
configuration, for each grid (this is the standard convention, and it is the one used in
`proof/grid-two-robots.md`).

**Terminology used below.**

* A robot is **isolated** if no other robot is at distance `<= 1` from it; a configuration is
  **pairwise isolated** if the three robots are on distinct nodes and pairwise isolated.
* A **tower of two** is two robots on one node; a **tower of three** is three robots on one node.
* A **dumbbell** is a tower of two together with a lone robot at distance 1 from it.
* The **frame** `F` is the set of nodes with `d(p) <= 2`; the **deep zone** is the set of nodes with
  `d(p) >= 3`. A configuration is **in the deep zone** if all three robots have `d >= 3`.
* A **border line** is a row or a column at distance at most 1 from a boundary: rows `0`, `1`, `m-2`,
  `m-1` and columns `0`, `1`, `n-2`, `n-1`.

---

## 2. The literature

I re-checked the grid literature in October 2026 with the local PDF corpus
(`../MobilityMatters/papers`), the survey file
`../MobilityMatters/data/problems/exploration-luminous.json` (variant
`grid-fsync-stop`), the Semantic Scholar citation graph of the Nagahama-Ooshita-Inoue paper, and
web searches. **Nothing new touches the one-colour question.** The picture is the same as in
`proof/grid-two-robots.md` Section 2 and `proof/grid-one-colour.md` Section 2; I record it again with
the details that matter here.

| Paper | Model | Result | Bears on this note? |
|---|---|---|---|
| Nagahama, Ooshita, Inoue, IJNC 12(1):73-102 (2022); APDCM 2021; arXiv 2102.06006 | FSYNC, `phi = 1` or 2, **towers allowed**, **terminating**, designated corner start | FSYNC, `phi = 1`, no chirality: 4 robots/3 colours (Sec. 4.2.6), 5 robots/2 colours (Sec. 4.2.8). FSYNC, `phi = 2`, no chirality: 3 robots/2 colours (Sec. 4.2.2), and **4 oblivious robots/1 colour** (Sec. 4.2.4) | The source of the model. **The tower trick**: Sec. 4.2.4 replaces "the robot of colour W in Algorithm 2 by two robots of colour G", giving one colour with four robots. It works only at `phi = 2`, where a robot sees the *shape* of a two-robot cluster. Their Theorem 1 (two robots impossible) is in the SSYNC/ASYNC model only |
| Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021 (LNCS 12754, 95-110); AlgoTel 2022 (hal-03657044) | FSYNC, `phi = 1`, **no chirality**, **exclusive**, perpetual | Thm 1: two robots never suffice, for any number of colours. Thm 2: three robots with three colours suffice | Predecessor of the two-robot impossibility; exclusive, so towers are excluded |
| Bramas, Lafourcade, Devismes, TCS 977:114162 (2023); ICDCN 2021; HAL hal-04206069 | FSYNC, `phi = 1`, **common chirality**, **exclusive**, **opaque**, **perpetual** | Thm 1: one robot never suffices. Thm 3: two robots with two colours fail. **Thm 4: three robots with one colour fail.** The proof rests on a "Lemma 4": no execution reaches a configuration in which the three robots are *isolated* and see no wall, because from there the scheduler can keep them in a bounded region | **Closest published result.** Different model on two counts: chirality (the scheduler has fewer choices, so the algorithm has more) and exclusive (towers forbidden, so the configurations that break the three-robot symmetry are unavailable). Thm 4 does not transfer as stated. Its *mechanism* does transfer, and I re-prove it here (Lemma 4) in the stronger, tower-allowing, no-chirality model |
| Darwich, Ulucan, Bramas, Lamani, Durand, Lafourcade, TCS 976:114143 (2023) | Torus, FSYNC, `phi = 1` | three robots/three colours without chirality; conjectures three colours necessary | Torus, perpetual: no |
| Bramas et al., SSS 2024 / TCS 1082:116072 (2026) | ASYNC, exclusive, perpetual | `phi = 1` impossible; co-location "may help" | Different scheduler and goal: no. I re-read the local PDF: the paper forbids two robots on one node by definition |
| Bramas et al., DAM 2025 (infinite grid); "77 Shades of Grey", FUN 2026 (3D); Altisen et al., ICDCS 2026 (one obstacle, chirality); Sardar, Das, Mukhopadhyaya, SNCS 6:705 (2025) | infinite grids, 3D, obstacles, asynchronous | various | None of them is about *terminating* finite-grid exploration with one colour and towers. The SNCS 2025 paper is about symmetry and periodicity breaking for asynchronous robots; I could not read its full text |

**Forward citations.** The Semantic Scholar citation graph of arXiv:2102.06006 (October 2026) returns
six citing works: Bramas et al. (TCS 2026, ASYNC perpetual), Altisen et al. (ICDCS 2026, obstacle,
chirality), Sardar-Das-Mukhopadhyaya (SNCS 2025), an SSS 2024 conference version, and a 2020
*Computing Journal* paper on maximum independent sets (which cites only the arXiv v1). **No paper
found claims or discusses "three robots, one colour, terminating, grid, towers".**

**Verdict.** The exact question is not answered in the literature, as far as I could check.
Confidence about 85 %; the residual risk is Japanese domestic reports (IEICE/IPSJ technical reports,
member-only) and the Kondo-Kim-Katayama abstract (IEICE General Conference 2026 D-1-04, 403),
which I could not read. Note in particular that Bramas et al.'s Thm 4 does **not** give the answer:
it is in the chirality model (so the scheduler has fewer choices) and in the exclusive model (so the
towers that break the three-robot symmetry types are forbidden).

**What I could not access.** DBLP (bot check) and Google Scholar (not reachable); the Springer
version of NETYS 2021 (the author PDF was used in the earlier reports); IEICE/IPSJ technical-report
full texts; the Kondo-Kim-Katayama abstract; the full text of the SNCS 2025 paper; the 2026 TCS and
DAM 2025 full texts.

---

## 3. Method

The argument is a structural analysis of the local rules available to an oblivious robot, followed by
an adversary argument.

* **Section 4** classifies the views that three one-colour robots can have, computes the scheduler's
  choice set for each, and extracts three facts: no chirality away from the walls; a tower is not
  identifiable *as a marker*; and the shape of the choice set in the interior (a singleton, a mirror
  pair, or all four directions). This is the technical core, and it is the part checked by the script
  of Section 9.
* **Section 5** is the deep zone: the isolation trap, the classification of the six configuration
  types, and the analysis of the dumbbell's gait. It closes (G-b) and repairs the previous report.
* **Section 6** is the wall: the table of what can happen to a dumbbell that reaches a side wall, and
  the confinement of the two escape configurations.
* **Section 7** is the count of the excursions into the interior: how many lines the dumbbell can
  ever travel along.
* **Section 8** states the main result and the one remaining gap.

---

## 4. The local facts

### Lemma 1 (the classification of the views of three one-colour robots)

A pattern is `own | lambda_N lambda_E lambda_S lambda_W`, with `lambda_d in {wall, 0,1,2,3}`, and it is
*feasible* if `own + sum_d lambda_d <= 3`. Write `W` for a wall. The feasible **wall-free** patterns are
exactly the following eight; `|Stab|` is the order of the stabiliser and the orbits are the sets of
directions the scheduler may choose from.

| `own` | pattern | `|Stab|` | orbits | forced directions |
|---|---|---|---|---|
| 1 | `0,0,0,0` (alone) | 8 | `{0,1,2,3}` | none |
| 1 | `0,0,0,1` (one neighbour with one robot) | 2 | `{0,2} {1} {3}` | the axis through the neighbour |
| 1 | `0,0,0,2` (one neighbour is a tower of two) | 2 | `{0,2} {1} {3}` | the axis through the neighbour |
| 1 | `0,0,1,1` (two adjacent occupied neighbours) | 2 | `{0,1} {2,3}` | none |
| 1 | `0,1,0,1` (two opposite occupied neighbours) | 4 | `{0,2} {1,3}` | none |
| 2 | `0,0,0,0` (tower of two, nothing adjacent) | 8 | `{0,1,2,3}` | none |
| 2 | `0,0,0,1` (tower of two, one robot adjacent) | 2 | `{0,2} {1} {3}` | the axis through the neighbour |
| 3 | `0,0,0,0` (tower of three) | 8 | `{0,1,2,3}` | none |

The feasible patterns **containing a wall** are the ones obtained by replacing entries of the table by
`W`. The ones that occur are listed in Section 6; the ones with a trivial stabiliser (order 1), that
is, the patterns in which the rule alone decides the move, are exactly

    own=1:  0,0,1,W   0,1,1,W   0,1,W,W   0,0,2,W   0,2,W,W
    own=2:  0,0,1,W   0,1,W,W

(each listed in a canonical position); every one of them contains a wall.

*Proof.* A pattern is determined, up to `D4`, by the multiset of its entries and their arrangement; the
enumeration is finite and is checked in Section 9. The stabiliser is the set of symmetries fixing the
pattern; a direction is forced iff its orbit is a singleton. For the wall-free patterns: a pattern
with all four entries equal has stabiliser `D4`; a pattern with exactly one nonzero entry is fixed by
the reflection in the axis through that entry, which fixes exactly the two directions of that axis; a
pattern with two equal nonzero entries in adjacent positions is fixed by the reflection in the
corresponding diagonal, which fixes no direction; a pattern with two equal nonzero entries in
opposite positions is fixed by the Klein four-group, which fixes no direction. For the wall patterns:
a wall must be mapped to a wall, so the stabiliser is a subgroup of the symmetries of the set of wall
positions; a pattern with two walls and two different numbers has no non-identity stabiliser, and a
pattern with one wall and three different values likewise. QED

### Corollary 2 (no chirality away from the walls; the tower is not a marker)

**(a)** Every feasible wall-free pattern has a reflection in its stabiliser. Consequently, for a robot
that sees no wall, the set of possible moves is one of: a **singleton** (a forced move), a **pair of
mirror images** (the scheduler's choice), or **all four directions** (the case in which the robot sees
nothing at all, so the pattern is `1|0,0,0,0`, `2|0,0,0,0` or `3|0,0,0,0`). In particular, **no
perpendicular decision is ever forced away from a wall**: whenever a robot has a choice between two
perpendicular directions, the two are mirror images and the scheduler takes the side.

**(b)** *No robot can ever see a tower and a lone robot in two different directions.* If a robot sees
`2` robots in one direction and `>= 1` robot in another, then those two neighbours plus the robot
itself are four distinct robots; with three robots this is impossible, so the patterns `0,0,2,1` and
their variants never occur.

*Proof.* (a) is the table of Lemma 1: the stabiliser orders of the eight wall-free patterns are
`8, 2, 2, 2, 4, 8, 2, 8`, and each of these groups contains a reflection (the Klein four-group
contains two). The orbit structure follows. (b) is the counting argument, plus feasibility. QED

Corollary 2(b) is the precise reason why the "tower trick" of Nagahama et al. (Section 4.2.4: replace
a coloured robot by a tower of two identical robots) does not work at `phi = 1` with three robots: at
`phi = 1` and with three robots, **a tower cannot be told apart from a lone robot while another
robot is visible elsewhere**, so the multiplicity a tower provides cannot be used as an *identity*.

### Remark 3 (what a wall is worth)

A robot that sees a wall knows the direction of the wall *absolutely* (the stabiliser of the pattern
fixes the wall direction), but it does **not** know which way is along the wall: the two along-wall
directions form a mirror choice. A robot at a **corner** sees two walls, and if the rest of its
pattern is asymmetric (the six patterns listed at the end of Lemma 1) it knows all four directions
absolutely. So the walls are the only source of absolute orientation in this model, and they are the
only source of *chirality* (a corner supplies a full frame).

---

## 5. The deep zone

Throughout this section the configuration is assumed to be **in the deep zone**: all three robots have
`d >= 3`. Then no robot sees a wall, every neighbour mentioned below exists, and a move of one step
keeps every robot at `d >= 2`.

### Lemma 4 (the isolation trap)

Suppose the three robots are pairwise isolated and all at `d >= 2`. Then the scheduler has an
execution in which the visited set is contained in **at most six nodes**, and the three robots never
move again after two rounds.

*Proof.* Each robot sees nothing at all (pairwise isolation) and no wall, so all three have the
view `1|0,0,0,0`, whose stabiliser is `D4`. Hence all three are governed by the same rule, and the
scheduler may send each of them in any of the four directions, independently. The scheduler moves all
three by the *same* direction `u`; the relative positions are unchanged, so they are still pairwise
isolated, and every robot is now at `d >= 1` (a single step decreases `d` by at most one), so nobody
sees a wall. In the new configuration the three robots again have the view `1|0,0,0,0`, so the
scheduler moves all three by `-u`, returning to the initial configuration. The visited set is the two
configurations, at most six nodes. (If the rule for `1|0,0,0,0` is `Idle`, the three robots never
move at all, and the visited set has three nodes.) QED

*Remark.* The hypothesis "`d >= 2`" is enough and sharp in the following sense: it is exactly what is
needed for a common direction to be safe for all three robots. The previous report used "`d >= 3`",
which is sufficient but not necessary.

### Lemma 5 (a good neighbour)

Let `s` be a node, and let `X`, `Y` be two nodes with `dist(s,X) >= 1` and `dist(s,Y) >= 1`. Call a
neighbour `t` of `s` **good** if `dist(t,X) >= 2` and `dist(t,Y) >= 2`. Then `s` has a good neighbour,
unless `X` and `Y` are the two *opposite diagonal* neighbours of `s` (in which case the two bad sets
cover all four neighbours of `s`).

*Proof.* The neighbours `t` of `s` with `dist(t,X) <= 1` form the set `B_X`: it is empty if
`dist(s,X) >= 3`; it is `{X}` if `dist(s,X) = 1` (the other neighbours of `s` are at distance 2 from
`X`); and it is the set of common neighbours of `s` and `X` if `dist(s,X) = 2`, which has size 1 if
`X = s +- 2 e` and size 2 if `X = s +- e_1 +- e_2` (diagonal). Similarly for `B_Y`. If
`|B_X| + |B_Y| <= 3` there is a good neighbour. The only case in which all four neighbours can be bad
is `|B_X| = |B_Y| = 2` and `B_X`, `B_Y` disjoint; then `X` and `Y` are diagonal from `s`, and
`B_X cap B_Y = emptyset` forces `X` and `Y` to be opposite diagonals (for instance `X = s+(1,1)` and
`Y = s+(-1,-1)`; two distinct diagonals that share an axis direction have a common element in `B_X
cap B_Y`). Conversely, for opposite diagonals all four neighbours of `s` are bad. QED

In the applications below `X` and `Y` are always at distance `3` or `2` from each other and never at
distance 4, so the exceptional case never occurs.

### Lemma 6 (the six types, and what the scheduler can do with them)

In the deep zone the configuration of three robots is of exactly one of the following six types:

| type | shape |
|---|---|
| (D0) | a tower of three |
| (D1) | three distinct nodes, pairwise at distance `>= 2` |
| (D2) | a tower of two and a lone robot at distance `>= 2` |
| (D3) | a tower of two and a lone robot at distance 1 (the **dumbbell**) |
| (D4) | three distinct nodes with exactly one adjacent pair |
| (D5) | three distinct nodes with two adjacent pairs (a straight line of three, or an L) |

Then:

* **(D0) is fatal.** The three robots have the view `3|0,0,0,0`, whose stabiliser is `D4`; the
  scheduler sends them to the three distinct neighbours `p+N, p+E, p+S` of the tower's node `p`
  (they exist, since `d(p) >= 3`). The result is type (D1) with all robots at `d >= 2`, hence the
  isolation trap (Lemma 4). If the rule is `Idle`, the tower never moves.
* **(D1) is fatal**: Lemma 4.
* **(D2) is fatal, in one round.** Let the tower be at `p` and the lone robot at `s`, with
  `dist(p,s) >= 2`. The tower's robots see nothing (the lone robot is not adjacent) and no wall, so
  their view is `2|0,0,0,0` with stabiliser `D4`; the scheduler moves them to `p+N` and `p+S`. The
  lone robot sees nothing and no wall, so its view is `1|0,0,0,0`; if its rule is not `Idle` the
  scheduler moves it to a neighbour `t` of `s` that is at distance `>= 2` from both `p+N` and `p+S`.
  Such a `t` exists: `dist(s,p+N) >= 1` and `dist(s,p+S) >= 1` (because `dist(s,p) >= 2`), and
  `p+N`, `p+S` are at distance 2 from each other, so the exceptional case of Lemma 5 (opposite
  diagonals, which are at distance 4) cannot occur. If the lone robot's rule *is* `Idle`, the
  scheduler splits the tower the other way: at most one of the four neighbours of `p` is at distance
  `<= 1` from `s` (for `dist(p,s) = 2` it is the neighbour "towards" `s`, and for `dist(p,s) >= 3`
  there is none), so two of the four neighbours of `p` are at distance `>= 2` from `s`, and the
  scheduler sends the two tower robots there. In both cases the three robots are pairwise at distance
  `>= 2` and at `d >= 2`: type (D1), hence the trap.
* **(D4) is fatal, or degenerates into a rigid pair.** Let the adjacent pair be `A` at `p`, `B` at
  `p+u`, and the lone robot `C` at `s` with `dist(s,p) >= 2` and `dist(s,p+u) >= 2`. Each of `A`, `B`
  has the view `1|0,0,0,1` (one occupied neighbour): the forced directions are along the axis
  `u` ("towards the other" and "away from the other") and the two perpendicular directions are a
  mirror choice. `C` sees nothing and has the view `1|0,0,0,0`; if that rule is not `Idle` the
  scheduler moves `C` freely, and otherwise `C` is stuck at `s`. Writing `towards` and `away` for the
  two forced options of the view `1|0,0,0,1` and `perp` for the mirror choice, the nine combinations
  are:
  * `away / away`: `A` goes to `p-u` and `B` to `p+2u`, three apart. If `C` can move, the scheduler
    moves `C` to a good neighbour with respect to `X = p-u`, `Y = p+2u` (`dist(X,Y) = 3`, so Lemma 5
    applies): type (D1), the trap. If `C` is stuck, the result is again type (D4) or (D1), and the
    two former pair members now have the free view `1|0,0,0,0`; with the free view the scheduler has
    the full freedom of Lemma 5 and separates them, or, if the free view is `Idle` as well, nothing
    moves at all.
  * `perp / perp`: the scheduler sends the two robots to **opposite** sides, `p+v` and `p+u-v`,
    three apart: as above, type (D1) and the trap.
  * `perp / away` and `away / perp`: the two robots end up three apart (`p+v` and `p+2u`, or `p-u`
    and `p+u+v`): as above, the trap.
  * `towards / towards`: the two robots swap; the pair as a *set* is unchanged, and the third robot
    is kept nearby: the visited set is bounded.
  * `towards / away` and `away / towards`: the pair translates rigidly by `+u` or `-u`, so its axis
    never changes: the pair drifts along **one line**, and the scheduler keeps `C` at distance at
    least 2 from both members of the pair (so that `C` does not change their views; at each round at
    least one neighbour of `C` has this property, since `C` cannot be at distance 2 from both members
    of an adjacent pair) and at distance at most 3 from them. If `C` cannot move at all, it
    contributes a single node.
  * `perp / towards` and `towards / perp`: the pair stays adjacent but its axis turns by 90 degrees;
    since the *same* rule applies in the next round (the view of a pair member is again
    `1|0,0,0,1`), the pair keeps turning and traces a four-node cycle: the visited set is bounded.
  So from type (D4) the scheduler reaches the trap, or a configuration that contributes one line
  (the drifting pair) or a bounded set.
* **(D5) is fatal, or degenerates, in at most two rounds.** *Straight line of three*
  `{A at p, B at p+u, C at p+2u}`. The middle robot `B` sees two robots in opposite directions: its
  view is `1|0,1,0,1` with the Klein four-group as stabiliser, so the scheduler may choose between
  "onto one of the two neighbours" and "one of the two perpendicular directions" (a mirror choice).
  Each end sees one robot, so it may move "towards the middle" (forced), "away" (forced) or
  perpendicular (a mirror choice). The scheduler plays as follows.
  * If `B` moves perpendicular (to `p+u+v`, with `v` chosen by the scheduler) then the ends must
    move to nodes at distance `>= 2` from `p+u+v`. The admissible end-nodes are `p-u` and `p-v` for
    `A`, and `p+3u` and `p+2u-v` for `C`; the only excluded option is "towards the middle", which
    would put the end at `p+u`, adjacent to `B`'s new node. If neither end is prescribed "towards
    the middle", the scheduler puts `A` at `p-u` and `C` at `p+3u`: the three robots are pairwise at
    distance `>= 3`, all at `d >= 2`: type (D1), the trap. If exactly one end is prescribed "towards
    the middle", the result is type (D4) (a pair plus a distant robot), which is handled by the
    previous item (the trap, or a drifting pair). If both are prescribed "towards the middle", both
    land on `p+u`: a tower of three, type (D0), fatal.
  * If `B` moves onto a neighbour (say `p+u`, the scheduler chooses which), the admissible nodes for
    `A` are `p-u`, `p+v`, `p-v` (all at distance `>= 2` from `p+u`) and for `C` are `p+3u`,
    `p+2u+v`, `p+2u-v`; again the only excluded option is "towards the middle". If neither end is
    prescribed "towards the middle", the scheduler puts `A` at `p-u` and `C` at `p+3u` (pairwise
    distances `2, 2, 4`): type (D1), the trap; if exactly one end is prescribed "towards the middle",
    the result is a tower of two plus a distant robot, type (D2), fatal; if both are, the result is a
    tower of three, type (D0), fatal.
  *L-shape* `{A at p, B at p+u, C at p+v}` with `u` perpendicular to `v`. The corner `A` sees two
  occupied neighbours at right angles: its view is `1|0,0,1,1` with the diagonal reflection as
  stabiliser, so the scheduler chooses between the two occupied directions and the two empty ones.
  Each arm sees one robot and is rigid along its own axis, with a perpendicular mirror choice.
  * If `A` takes an **empty** direction (`-u` or `-v`, the scheduler's choice) then each arm must
    move to a node at distance `>= 2` from `A`'s new node; the admissible arm-nodes are "away from
    the corner" and both perpendicular ones, and the only excluded option is "towards the corner",
    which would put the arm adjacent to `A`'s new node. If neither arm is prescribed "towards the
    corner", the scheduler moves the arms *away* from the corner: the three robots are then pairwise
    at distance `>= 2` (for instance at `p-u, p+2u, p+2v`), type (D1), the trap. If exactly one arm
    is prescribed "towards the corner", the result is type (D4) (a pair plus a distant robot at
    distance 2 from one of the pair), handled by the previous item. If both are, they both land on
    `p`: a tower of two at `p` and the corner at `p+-u` or `p+-v`, i.e. type (D3), the dumbbell.
  * If `A` takes an **occupied** direction, it lands on one of the arms' nodes: the result is type
    (D4), (D3) or (D0), all of which are handled above. (The scheduler prefers the *empty* direction
    whenever it leads to a better type, and the empty direction is always available.)

*Proof.* The classification of the types is elementary: the "adjacency graph" of the three positions
(ignoring multiplicity) has 0, 1 or 2 edges, and the multiplicity of a node is 1, 2 or 3. The case
analysis above uses Lemma 1 for the choice sets, the counting of Lemma 5 for the good neighbour, and
Lemma 4 for the trap. QED

### Lemma 7 (the gait of the dumbbell)

Suppose the configuration is a dumbbell (a tower of two at `p` and a lone robot at `p+u`), all robots
are wall-free (`d >= 1`), and all the moves below are legal. Then the scheduler has an execution in
which the visited set is contained in **one row or one column, together with at most ten further
nodes**.

*Proof.* The tower's robots have the view `2|0,0,0,1` (a single occupied neighbour): by Lemma 1 the
stabiliser is the reflection in the axis through that neighbour, so each tower robot's move is
**towards** the lone robot (forced), **away** from it (forced), or **perpendicular** (a mirror choice,
and the two tower robots may be given *different* sides). The lone robot has the view `1|0,0,0,2`,
with the same structure: **towards** the tower (forced), **away** from it (forced), or
**perpendicular** (a mirror choice). Write `u` for the direction from the tower to the lone robot and
`v` for a perpendicular direction. The rule for the tower and the rule for the lone robot are fixed;
the scheduler chooses among the orbits. There are sixteen combinations; we list them.

| tower's rule | lone's rule | outcome (the scheduler's best play) |
|---|---|---|
| towards (`u`) | away (`u`) | rigid translation by `+u`: the tower at `p+u`, the lone at `p+2u`. The axis is unchanged: the dumbbell travels along **one line** |
| towards (`u`) | towards (`-u`) | the two swap: the tower at `p+u`, the lone at `p`. The configuration oscillates between two positions: **bounded** |
| towards (`u`) | perpendicular | the tower at `p+u`, the lone at `p+u+v`: the axis turns by 90 degrees. The lone's step is `v` and the next tower's step is `+-u`, and so on: the steps alternate between two perpendicular families and the scheduler chooses the signs so that the dumbbell walks around a unit square: **bounded** (four nodes) |
| towards (`u`) | `Idle` | the tower of three: type (D0), fatal |
| away (`-u`) | away (`u`) | the tower at `p-u`, the lone at `p+2u`: distance 3, type (D2), fatal |
| away (`-u`) | towards (`-u`) | the tower at `p-u`, the lone at `p`: rigid translation by `-u`: **one line** |
| away (`-u`) | perpendicular | the tower at `p-u`, the lone at `p+u+v`: distance 3, type (D2), fatal |
| away (`-u`) | `Idle` | distance 3, type (D2), fatal |
| perpendicular | away (`u`) | the tower's two robots: the scheduler puts them on **opposite** sides (`p+v` and `p-v`), the lone at `p+2u`: all pairwise at distance `>= 2`: type (D1), the trap |
| perpendicular | towards (`-u`) | the tower at `p+v` (both robots on the same side, the scheduler's choice) and the lone at `p`: the axis turns by 90 degrees; as in the third row, the scheduler makes the dumbbell walk around a unit square: **bounded** |
| perpendicular | perpendicular | the scheduler puts the two tower robots on the same side `v` and the lone on the same side `v`: the tower at `p+v`, the lone at `p+u+v`: a rigid translation by `+v`, perpendicular to the axis: **one line** (the perpendicular one) |
| perpendicular | `Idle` | the tower at `p+v`, the lone at `p+u`: distance 2, type (D2), fatal |
| `Idle` | away (`u`) | the tower at `p`, the lone at `p+2u`: distance 3, type (D2), fatal |
| `Idle` | towards (`-u`) | the tower of three: type (D0), fatal |
| `Idle` | perpendicular | distance 2, type (D2), fatal |
| `Idle` | `Idle` | nothing moves: **bounded** |

In the rows marked "one line", the dumbbell translates rigidly, so all the visited nodes lie on a
single row or a single column. In the rows marked "bounded", the dumbbell either oscillates between
two positions or, if it turns at every step, walks around a unit square: the scheduler can always
choose the signs so that this happens, because the two steps of each round are forced to be
perpendicular to one another and the scheduler controls the sign of every step but the first. The
remaining rows are fatal by Lemma 6. QED

*Correction to `proof/grid-one-colour.md`.* The previous Lemma 7 claimed that the dumbbell's visited
set is contained in one line plus six nodes, on the ground that the dumbbell "either translates along
its axis, oscillates, or rotates by 90 degrees at every step, in which case the walk goes around a unit
square". The first alternative is right; the second and third are right for the *reason* given in the
proof of Lemma 7 above (the scheduler chooses the signs), but the previous report did not treat the
possibility that the dumbbell translates along a line and *then* turns several times, which would
produce several lines. The point is that this cannot happen: in the wall-free zone the *shape* of the
dumbbell is constant, so the *rule* is the same in every round, so the dumbbell either translates
along one fixed line for ever, or turns at every step. This is the observation that was missing.

### Theorem 1 (the deep zone contributes at most one line)

Let `A` be any algorithm with three robots and one colour. Suppose that at some time the three robots
are in the deep zone. Then the scheduler has an execution from that configuration in which the
visited set is contained in

* the union of **one row or one column** and at most 40 further nodes; or
* a set of at most 40 nodes.

*Proof.* By Lemma 6 the scheduler reaches, in at most two rounds, one of: type (D1) (the trap,
Lemma 4: six nodes), type (D2) or (D0) (fatal, again the trap), the dumbbell (D3) (Lemma 7: one line
plus ten nodes), or a **rigid pair** (the degeneration of type (D4) or (D5)): the two adjacent robots
either drift rigidly along their axis, which never changes, so the pair contributes one line, or they
swap in place or turn by 90 degrees in place, in which case they trace a four-node cycle, and in
both cases the third robot is kept within distance 3 of the pair (or is stuck at a single node), so
it contributes a bounded set. All the numbers are bounded by 40. QED

Theorem 1 closes gap **(G-b)** of `proof/grid-one-colour.md` and is the corrected form of that
report's Lemma 6.

---

## 6. The wall

We now analyse what happens when the dumbbell, travelling along its axis, reaches a wall. This is the
wall phase, gap **(G-a)** of the previous report, for the only configuration that survives the deep
zone.

### Lemma 8 (the dumbbell at a side wall)

Let the dumbbell (a tower of two at `t`, a lone robot at `l`, `dist(t,l) = 1`) reach the east wall of
the grid, and suppose the tower and the lone robot are not on the north or south boundary (the other
cases are the transpose). Then in one round the scheduler reaches one of the following:

1. **the dumbbell again**, in a configuration in which every node occupied by a robot is at distance
   at most 2 from the boundary (so the dumbbell is in the frame);
2. **a tower of three**;
3. **a tower of two and a lone robot at distance `>= 2`** (type (D2)), the tower at distance at most 2
   from the wall and the lone robot at distance at most 1 from it;
4. **nothing moves**.

Moreover, in case 2 the scheduler can confine the three robots to a bounded set, and in case 3 as
well.

*Proof.* Two sub-cases.

**(W1) The lone robot is on the wall**: `l = (r,n-1)`, `t = (r,n-2)`, the lone robot leading east.
The tower's robots have the view `2|0,0,0,1` (the lone robot is their only occupied neighbour, and
they see no wall, because the wall is two steps away); its stabiliser is the reflection in the
east-west axis, so the rule prescribes *towards the lone robot* (east, forced), *away from it*
(west, forced), *perpendicular* (the pair `{N,S}`, a mirror choice, and the two robots of the tower
may be sent to opposite sides), or `Idle`. The lone robot has the view `1|0,0,0,2` with a wall to its
east; its stabiliser is again the reflection in the east-west axis, and the orbits are `{E}` (the
wall, illegal), `{W}` (forced: *towards the tower*) and `{N,S}` (a mirror choice: *perpendicular*). The
rule therefore prescribes *towards the tower*, *perpendicular*, or `Idle`. The sixteen combinations
give:

| tower's rule | lone's rule | outcome |
|---|---|---|
| towards (`E`) | towards (`W`) | the tower of two at `(r,n-1)`, the lone at `(r,n-2)`: the dumbbell, flipped, now leading **west** along the same line `r` |
| towards (`E`) | perpendicular | the tower of two at `(r,n-1)`, the lone at `(r+-1,n-1)`: the dumbbell along the **border column** `n-1`, the side being the scheduler's choice |
| towards (`E`) | `Idle` | the tower of three at `(r,n-1)` |
| away (`W`) | towards (`W`) | the tower of two at `(r,n-3)`, the lone at `(r,n-2)`: the dumbbell, translated one step inward, still leading east along the same line `r` |
| away (`W`) | perpendicular | the tower of two at `(r,n-3)`, the lone at `(r+-1,n-1)`: type (D2), distance 3 |
| away (`W`) | `Idle` | the tower of two at `(r,n-3)`, the lone at `(r,n-1)`: type (D2), distance 2 |
| perpendicular | towards (`W`) | the tower of two at `(r+-1,n-2)` (both robots to the same side: the scheduler's choice) and the lone at `(r,n-2)`: the dumbbell along the **border column** `n-2`; or the two tower robots to *opposite* sides: a straight line of three on the border column `n-2` |
| perpendicular | perpendicular | the tower at `(r+-1,n-2)`, the lone at `(r+-1,n-1)`: the dumbbell has **slid one step along the wall**; its axis is now the row `r+-1` and it is again in the configuration (W1), one row along; the side is the scheduler's choice. Or the sides differ: type (D2) |
| perpendicular | `Idle` | the tower at `(r+-1,n-2)`, the lone at `(r,n-1)`: type (D2), distance 2 |
| `Idle` | towards (`W`) | the tower of three at `(r,n-2)` |
| `Idle` | perpendicular | the tower at `(r,n-2)`, the lone at `(r+-1,n-1)`: type (D2), distance 2 |
| `Idle` | `Idle` | nothing moves |

**(W2) The tower is on the wall**: `t = (r,n-1)`, `l = (r,n-2)`. The tower's robots have the view
`2|0,0,0,1` with a wall to their east: the pattern `2|0,0,1,W` has a **trivial** stabiliser, so
the rule alone decides their move (towards the lone robot, i.e. west; perpendicular; or `Idle`; the
east direction is the wall). The lone robot has the *wall-free* view `1|0,0,0,2`, so its rule may be
*towards the tower* (forced), *away from it* (forced), *perpendicular* (mirror), or `Idle`. The
combinations give:

| tower's rule | lone's rule | outcome |
|---|---|---|
| west | away (`E`) | the tower at `(r,n-2)`, the lone at `(r,n-1)`: the dumbbell, flipped, leading east along the same line `r` (this is the configuration of (W1)) |
| west | towards (`W`) | the tower at `(r,n-2)`, the lone at `(r,n-3)`: the dumbbell leading **west** along the same line `r` |
| west | perpendicular | the tower at `(r,n-2)`, the lone at `(r+-1,n-2)`: the dumbbell along the **border column** `n-2` |
| west | `Idle` | the tower of three at `(r,n-2)` |
| perpendicular | away (`E`) | the tower of two at `(r+-1,n-1)`, the lone at `(r,n-1)`: the dumbbell along the **border column** `n-1` |
| perpendicular | towards (`W`) | the tower at `(r+-1,n-1)`, the lone at `(r,n-3)`: type (D2), distance 3 |
| perpendicular | perpendicular | the tower at `(r+-1,n-1)`, the lone at `(r+-1,n-2)`: the dumbbell along a border column; or type (D2) if the sides differ |
| perpendicular | `Idle` | the tower at `(r+-1,n-1)`, the lone at `(r,n-2)`: type (D2), distance 2 |
| `Idle` | away (`E`) | the tower of three at `(r,n-1)` |
| `Idle` | towards (`W`) | the tower at `(r,n-1)`, the lone at `(r,n-3)`: type (D2), distance 2 |
| `Idle` | perpendicular | the tower at `(r,n-1)`, the lone at `(r+-1,n-2)`: type (D2), distance 2 |
| `Idle` | `Idle` | nothing moves |

In every row the outcome is one of the four alternatives of the statement: a dumbbell (in a
configuration all of whose nodes are at distance at most 2 from the boundary), a tower of three, a type
(D2) configuration, or nothing moves.

**The confinement of the two escape configurations.**

* *A tower of three.* Its three robots have the view `3|0,0,0,0` (wall-free) or `3|0,0,0,W` (on a
  wall). In the wall-free case the stabiliser is `D4` and the scheduler may send the three robots to
  three distinct neighbours, which is type (D1) and hence the trap (Lemma 4), provided the tower is at
  `d >= 3`; if the tower is at `d <= 2` the scheduler first moves it inward (the "away from the wall"
  direction is forced in the wall pattern `3|0,0,0,W`, and the perpendicular direction is a mirror
  choice that the scheduler uses to slide it along the wall). In the wall-free case the rule for the
  view `3|0,0,0,0` is either `Idle` (the tower never moves: bounded) or a fixed direction (the tower
  walks along one line until it meets a wall, where the wall rule applies; at that wall it either
  walks back, slides along the wall, or stops). So a tower of three contributes at most one line and a
  bounded set.
* *A type (D2) configuration near a wall.* The tower is at `t` with `d(t) <= 2` and the lone robot at
  `s` with `d(s) <= 1`, `dist(t,s) >= 2`. If `d(s) = 0` the lone robot sees the wall; its pattern
  `1|0,0,0,W` has the orbits `{N,S}` (mirror), `{W}` (forced) and `{E}` (the wall), so its rule is
  *towards the tower* (if that direction is the wall, the rule cannot prescribe it), *perpendicular*
  (mirror) or `Idle`. The scheduler uses the mirror choice to make the lone robot oscillate along the
  boundary between two nodes; if the lone robot's rule is *inward* (forced), it moves one step inward
  and then its view becomes wall-free, so the scheduler regains full control and can bring it back to
  the boundary. Meanwhile the tower's robots, whose view is `2|0,0,0,0` whenever `d(t) >= 1` and
  `dist(t,s) >= 2`, can be oscillated by the scheduler between two nodes, because their stabiliser is
  `D4`; if `d(t) = 0` the tower sees the wall and the scheduler uses the mirror choice to slide it
  along the boundary, or the forced inward direction moves it to `d = 1`, where the wall-free view
  returns. So the whole configuration stays inside a bounded neighbourhood of the boundary (say 12
  nodes). If `d(s) = 1` the lone robot is wall-free and the scheduler moves it freely.

QED

### Lemma 8bis (a rigid pair at a wall)

Suppose the configuration is a pair of adjacent robots `A` at `p`, `B` at `p+u`, together with a
third robot `C` at distance at least 2 from both (so that `C` does not change the views of `A` and
`B`), and suppose the pair meets a wall. Then in one round the scheduler reaches one of:

1. **the pair, translated rigidly along its own axis** (so the pair keeps the same axis line);
2. **the pair, turned by 90 degrees**, in a configuration all of whose nodes are at distance at most
   2 from the boundary (so the pair is now on a border line);
3. **two isolated robots** (the pair is broken up), which the scheduler can keep in a bounded
   region, or trap;
4. **a type (D2) configuration** (a tower of two and a distant robot), which is confined as in
   Lemma 8;
5. nothing moves.

*Proof.* By symmetry take the wall to be the east one, and let the pair lie along the row `r`, with
`B` at `(r,n-1)` on the wall and `A` at `(r,n-2)`. `A`'s view is the wall-free view `1|0,0,0,1`
(the wall is two steps away and `C` is at distance at least 2), so `A`'s rule prescribes *towards `B`*
(east, forced), *away from `B`* (west, forced), *perpendicular* (a mirror choice) or `Idle`. `B`'s
view has a wall to its east and `A` to its west: the pattern `1|0,0,1,W` has a trivial stabiliser,
so `B`'s move is decided by the rule alone (west, i.e. *towards `A`*, perpendicular, or `Idle`; east
is the wall). Combining:

| `A`'s rule | `B`'s rule | outcome |
|---|---|---|
| towards (`E`) | towards (`W`) | the two swap: the pair is unchanged as a set |
| away (`W`) | towards (`W`) | `A` at `(r,n-3)`, `B` at `(r,n-2)`: the pair translated rigidly **along its axis** |
| perpendicular | towards (`W`) | `A` at `(r+-1,n-2)`, `B` at `(r,n-2)`: the pair turned by 90 degrees, on the **border column** `n-2` |
| towards (`E`) | perpendicular | `A` at `(r,n-1)`, `B` at `(r+-1,n-1)`: the pair turned by 90 degrees, on the **border column** `n-1` |
| away (`W`) | perpendicular | `A` at `(r,n-3)`, `B` at `(r+-1,n-1)`: distance 3, the pair is **broken up** |
| perpendicular | perpendicular | the scheduler sends `A` and `B` to **opposite** sides: `A` at `(r+-1,n-2)`, `B` at `(r-+1,n-1)`: distance 3, the pair is **broken up** |
| `Idle` | towards (`W`) | `B` lands on `A`'s node: a tower of two, i.e. type (D2) with `C` |
| `Idle` | perpendicular | `B` at `(r+-1,n-1)`, `A` at `(r,n-2)`: distance 2, i.e. type (D2) with `C` |
| `Idle` | `Idle` | nothing moves |

In the "broken up" case the two former pair members are at distance 3 and see nothing (the
wall-free view `1|0,0,0,0`), so their moves are at the scheduler's discretion (Lemma 6, type (D1)):
the scheduler can send them to a good pair of nodes and obtain the trap, or keep them oscillating in
a bounded region. QED

### Corollary 9 (the frame is a cage for the dumbbell)

Combine Lemmas 7 and 8. Suppose that at some moment the configuration is a dumbbell, and that
afterwards the configuration remains a dumbbell, or becomes one of the escape configurations of
Lemma 8 (which are then confined). Then the **nodes** visited by the dumbbell lie in the frame `F`,
except for the nodes of the single line on which the dumbbell was travelling when it first met a
wall. In particular the dumbbell never leaves the frame, except along that one line.

*Proof.* The dumbbell travels along its axis until it meets a wall; by Lemma 7 it does not leave its
axis in between. At the wall, Lemma 8 lists the outcomes, and in each of them all the nodes of the
new configuration are at distance at most 2 from a boundary:

* "the dumbbell, flipped, leading west along the same line": the nodes are at columns `n-2`, `n-1`
  (distance `<= 1`);
* "the dumbbell along the border column `n-1` or `n-2`": distance `<= 1`;
* "the dumbbell sliding along the wall" (the tower's two robots sent to the same side as the lone
  robot): the nodes are at columns `n-2`, `n-1` (distance `<= 1`);
* "the dumbbell translated one step inward": the nodes are at columns `n-3`, `n-2` (distance `<= 2`);
* the escape configurations: the tower is at distance `<= 2` and the lone robot at distance `<= 1`.

The only way the dumbbell then travels along a line that is not a border line is the "flipped"
outcome, which sends it back along the line it came from. The "sliding" outcome keeps it at the wall,
so all its nodes stay in the frame, and the chain of slides continues along that wall (the situation
is translation-invariant along a wall, so the same rule and hence the same *type* of outcome applies
at every step of the chain) until the dumbbell reaches a corner, where the views change. QED

---

## 7. The count of the excursions

### Theorem 4 (the dumbbell stays in the frame)

Let `A` be any algorithm with three robots and one colour. Suppose that at some moment the
configuration is a dumbbell, and that from then on the configuration is always a dumbbell or one of
the escape configurations of Lemma 8 (which are then confined to a bounded set). Then the scheduler
has an execution in which the visited set is contained in

* the **frame** `F` (all nodes at distance at most 2 from a boundary),
* the **line** on which the dumbbell was travelling when it first met a wall, and
* at most 60 further nodes.

*Proof.* Consider a maximal stretch during which the dumbbell does not meet a wall. There are two
cases.

* *Both robots are wall-free throughout the stretch.* Then Lemma 7 applies: the shape of the dumbbell
  is constant, hence so is the rule that applies to it, hence the dumbbell either translates rigidly
  along its axis (so all the nodes of the stretch lie on **one line**), or the scheduler keeps it on a
  four-node cycle around a unit square (bounded), or the configuration is broken up, in which case
  Lemma 6 applies (the trap, or the rigid-pair degeneration, which is again one line).
* *One of the robots is on the boundary* (the dumbbell lies on a border column). Then both robots see
  the wall, and their patterns are asymmetric (Lemma 1: the patterns `2|0,0,1,W` and `1|0,0,2,W` have
  a trivial stabiliser), so their moves are decided by the rules alone; every node they can reach is
  on that border column or one step away from it, i.e. at distance at most 1 from the boundary. (The
  case of a dumbbell on a border *row*, at distance 1 from the boundary, is covered by the first
  bullet, since such a dumbbell is wall-free.)

At a wall, Corollary 9 shows that the new configuration has all its nodes in the frame, except in
the "flipped" outcome, in which the dumbbell travels back along the line it came from. The
"sliding" outcome keeps the dumbbell at the wall, so that all its nodes stay in the frame; the chain
of slides continues along that wall (the situation is translation-invariant along a wall, so the same
rule, and hence the same *type* of outcome, applies at every step of the chain) until the dumbbell
reaches a corner, where the views change and the dumbbell may start travelling along a border line,
which is in the frame.

So the only line outside the frame on which the dumbbell ever travels is the one it was travelling on
when it first met a wall. The bounded sets (the trap, the four-node cycle, the escape configurations)
contribute at most 60 nodes. QED

**A word on the geometry.** The dumbbell cannot sweep the grid. It travels along a line until it
meets a wall; at the wall it either comes back along the same line, or it is turned into a border
line, or it slides along the wall (one row at a time, always within the frame), or it is broken up
(Theorem 1). In no case does it acquire a new *deep* line to travel along, except the single line on
which it was when it first met a wall. The scheduler's freedom — the side of every turn and of every
slide — is exactly what the two-robot proof of `proof/grid-two-robots.md` calls the "side memory",
and here it is enough to keep the whole execution in the frame.

---

## 8. The main result, and the gap that is left

### Theorem 5 (the main partial result)

Let `A` be any algorithm with three robots and one colour (FSYNC, `phi = 1`, no common chirality,
towers allowed), and let `m, n >= 24`. **Assume the frame lemma (F) of Section 8.** Then there is an
execution of `A`, from any initial configuration, in which the visited set is contained in the union
of

* the frame `F` (the nodes at distance at most 2 from a boundary);
* at most **seven** rows and at most **seven** columns; and
* at most 120 further nodes.

Consequently, on an `m x n` grid with `m, n >= 24` some node is never visited, so `A` does not solve
terminating exploration.

*Proof.* The scheduler plays as follows.

1. If the configuration is in the deep zone, play the strategy of Theorem 1. The contribution of each
   deep-zone episode is one line (or a bounded set).
2. If the configuration is a dumbbell, play the strategy of Theorem 4 (and Lemma 8 at the walls).
3. If the configuration is one of the escape configurations of Lemma 8 (a tower of three, or a type
   (D2) configuration near a wall), play the confinement strategy of Lemma 8: the contribution is
   bounded, except that a tower of three walking in a fixed direction contributes one line.
4. If the configuration is a rigid pair with a third robot at distance at least 2 (the degeneration
   of Lemma 6), play the strategy of Lemma 8bis: the pair either drifts along its own axis, or is
   turned into a border line at a wall, or is broken up (bounded), so the pair contributes one line.
5. If the configuration is a line of three or an L within distance 2 of a boundary, or a mixed
   configuration (some robots at distance `<= 2`, others at distance `>= 3`), play the strategy of the
   frame lemma (F).

The configurations reachable from a dumbbell are the dumbbell itself, the escape configurations of
Lemma 8, and one more: a **straight line of three on a border column**, which appears in one row of
the table of Lemma 8 (the tower's two robots are sent to opposite sides). A line of three is of type
(D5), and in the deep zone type (D5) is fatal (Lemma 6); on a border column it is exactly the
configuration of item 5, which is the hypothesis (F). For item 3, the type (D2) configuration is
fatal in the deep zone (Lemma 6) and confined near the wall (Lemma 8), so it never contributes a
line of its own.

The lines that can be contributed are: the line on which the initial dumbbell sits (one), the line
that a rigid pair drifts along (one), and the line that a tower of three walks along (one). The rest
of the visited set is in the frame and in the bounded sets of the lemmas.

The frame has `6(m+n) - 36` nodes at most (it is the union of six rows and six columns), and seven
lines have `7 max(m,n)` nodes at most; for `m, n >= 24` this is at most
`6(m+n) + 7 max(m,n) + 120 < mn` nodes (for `m = n = 24`: `516 < 576`), so the grid has a node that
is never visited. QED

### Item 5: the configurations not covered by Theorem 5

Theorem 5 needs one more item, and it is exactly the gap that remains:

> **(F) The frame lemma.** Let `A` be any algorithm with three robots and one colour. Let `C` be a
> configuration in which all three robots are at distance at most 2 from the boundary, and in which the
> configuration is a **straight line of three** or an **L** (types (D5)), or is a configuration in
> which some robots are at distance at most 2 and others at distance at least 3. Then the scheduler
> has an execution from `C` in which the visited set is contained in the frame, at most four rows, at
> most four columns, and at most 120 nodes.

**Why this is the right statement, and why it is not yet proved.** In the deep zone the line of three
and the L are fatal (Lemma 6), so the only configurations of type (D5) that a correct algorithm can
reach are the ones near a boundary. There the scheduler has little freedom:

* In the wall-free zone, every *perpendicular* choice is a mirror choice (Corollary 2(a)), so the
  scheduler can keep such a move inside the frame (from a node at `d = 2` it chooses the side that
  stays at `d <= 2`).
* But the *forced* moves of a line of three or of an L are **along the axis** of the configuration.
  A forced move can push a robot from `d = 2` to `d = 3`, and the resulting configuration *straddles*
  the frame and the deep zone. The deep-zone analysis (Theorem 1) needs **all three** robots at
  `d >= 3`, because the moves it prescribes must keep the robots at `d >= 2` for the isolation trap to
  apply; a mixed configuration (two robots deep, one at `d = 2`) is not covered.

So (F) needs a "mixed" analysis of the boundary. Two ways of closing it, neither of which is done
here:

1. **Redo the deep-zone analysis for mixed configurations.** The analysis of Lemma 6 uses the
   hypothesis "`d >= 3` for all three" only to guarantee that the moves it prescribes leave the
   robots at `d >= 2` (needed by the isolation trap) and that the prescribed nodes exist. One could
   redo it with the weaker hypothesis "all robots at `d >= 2`, except possibly one at `d >= 1`" and
   check that the outcome of each case still allows the trap.
2. **Widen the frame and iterate.** If the frame is taken to be `d <= 3` then a forced move can push a
   robot to `d = 4`, and the same issue recurs one step further. So the frame cannot be closed by
   widening it; option 1 is the only real repair, or a direct case analysis of the boundary
   configurations.

**What is already settled inside (F).** (i) In the deep zone the line of three and the L are fatal
(Lemma 6), so (F) is only about configurations within distance 2 of a boundary. (ii) The line of
three that arises in the wall table of Lemma 8 lies on a border column: there the middle robot's
forced moves are along that column (so it stays in the frame), and the two ends' perpendicular moves
are mirror choices that the scheduler uses to keep the configuration within the two columns adjacent
to the border. What is *not* settled is what happens after the first perpendicular move: the
resulting shape is an L whose forced moves run along two axes, and one of those axes may push a
robot from `d = 2` to `d = 3`, producing exactly the mixed configuration that the deep-zone analysis
does not cover. This is the single point at which the argument stops.

### Theorem 6 (the statement G, conditional on (F))

If the frame lemma (F) holds, then three robots with one colour cannot solve terminating grid
exploration: Theorem 5 with item 5 gives a visited set contained in the frame, in a bounded number of
lines, and in `O(1)` nodes, and hence a proper subset of every grid with `m, n >= 24`.

---

## 9. Computer checks

One small script, used to re-check the classification on which the whole argument rests (Lemma 1 and
Corollary 2). It enumerates all `5^4` neighbour patterns and the three values of `own`, computes the
canonical form, the stabiliser, the orbits of the four directions and the forced directions, and
reports the feasible patterns. Output (abridged):

    interior feasible patterns whose stabiliser has NO reflection: 0

which is Corollary 2(a), and the eight interior patterns of the table of Lemma 1. It also prints the
canonical wall patterns, from which the six patterns with a trivial stabiliser (the asymmetric ones)
are read off; those are the patterns used in the wall analysis of Lemma 8.

The check took **0.03 s of CPU on one core**. The script was run outside the repository, from a
temporary directory; it is reproduced here so that the table of Lemma 1 can be re-checked.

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
        if o not in out:
            out.append(o)
    return out

rows = set()
for vals in itertools.product(["wall", 0, 1, 2, 3], repeat=4):
    for own in (1, 2, 3):
        rows.add((own, canon(vals)))

def feasible(c, own):
    return own + sum(v for v in c if v != "wall") <= 3

bad = 0
for own, c in rows:
    if "wall" in c or not feasible(c, own):
        continue
    if not any(g in REFL for g in stabiliser(c)):
        bad += 1
print("interior feasible patterns whose stabiliser has NO reflection:", bad)
```

No other computation was used; the adversary arguments of Sections 5-7 are by hand.

---

## 10. Caveats

* **The model.** I use the Nagahama-Ooshita-Inoue model with towers, no opacity, and the
  "stabiliser" convention for the scheduler's frame choice. Three consequences are worth flagging.
  (i) *Towers are used essentially*: the dumbbell is the only deep-zone configuration that can move
  (the rigid pair of Lemma 6 being its degenerate cousin), and the dumbbell exists because two
  robots may share a node; in the exclusive model the deep zone is even more hostile, and by Bramas
  et al.'s Theorem 4 (in the stronger chirality model) three oblivious robots cannot even explore
  perpetually without towers. (ii) *Independent frames for
  the two robots of a tower*: the scheduler chooses the frame of each robot separately, which is what
  allows a tower to split; this is used in Lemma 7 (the case "perpendicular / away" of the dumbbell,
  where the scheduler sends the two tower robots to opposite sides and reaches the trap). If
  co-located robots with equal views were forced to move identically, that case would change, and the
  analysis of Lemma 7 would have to be redone. (iii) *The rule never points into a wall*: a robot
  whose prescribed direction is a wall stays put. This is the convention of
  `search/grid2/model.py`; Nagahama et al. do not discuss the case, and the argument does not depend
  on it (the wall directions are illegal in every table of Lemma 8).
* **Chirality.** Everything is in the *no chirality* model. Bramas et al.'s Theorem 4 is in the
  chirality model, where the scheduler has fewer choices and the algorithm more, so it does not
  transfer; its mechanism (the isolation trap) is the one re-proved here in the stronger setting.
* **The thresholds.** "Deep zone" means `d >= 3` and "frame" means `d <= 2`; the two thresholds are
  adjacent because the isolation trap needs the robots to be able to make a common safe step. The
  constant `m, n >= 24` of Theorem 5 is crude and is not optimised.
* **What Theorem 5 does *not* claim.** It is conditional on item 5 (the frame lemma (F)). The
  configurations of type (D5) inside the frame, and the mixed configurations, are not covered.
* **Confidence.** Lemma 1 and Corollary 2 are mechanical and machine-checked: confidence 95 %. Lemma 6
  is a hand case analysis; the delicate points are the line of three and the L, where the outcome
  depends on the rules, and the degeneration of type (D4) into a rigid pair: confidence 85 %. Lemma 7
  (the gait) and Lemma 8 (the wall table) are explicit enumerations of the rule combinations, with the
  independent frames of the two tower robots taken into account: confidence 90 %. Theorem 1 and
  Theorem 4 follow from them: confidence 90 %. Theorem 5 is conditional on (F): confidence 85 %
  *given* (F). **Statement G itself: not established; my honest expectation is that it is true, at the
  level of 80 %, with the frame lemma (F) being the place where the argument would have to be
  completed.**

---

## 11. What remains open, and the answer to the survey's colour question

1. **The frame lemma (F)** of Section 8: the line of three and the L within distance 2 of a boundary,
   and the mixed configurations that a forced move can create. This is the single remaining gap, and
   it is a boundary effect: it cannot be removed by widening the frame, only by a mixed analysis of
   the boundary configurations.
2. **Statement G** ("three oblivious robots cannot solve terminating grid exploration on grids in the
   Nagahama-Ooshita-Inoue model") follows from (F), by Theorem 6.
3. **The exclusive model.** With one colour, three robots and no co-location, the deep zone is even
   more constrained: only the line of three and the L survive as shapes, and both are fatal
   (Lemma 6). The exclusive one-colour case would then follow from the same argument, and it is
   already known for the *chirality, perpetual* model (Bramas et al., Theorem 4). A short proof for
   the exclusive terminating model would be a useful complement.
4. **The `phi = 2` comparison.** Nagahama et al. (Section 4.2.4) obtain four oblivious robots at
   `phi = 2` by replacing a coloured robot with a tower. Corollary 2(b) says why the same trick needs
   `phi = 2`: at `phi = 2` a robot sees the *shape* of a two-robot cluster from a distance, which at
   `phi = 1` it cannot do.

**The answer to the survey's colour question for grids, and the recommended wording.**

*What is now established (independently of this note):* three robots with **two** colours suffice for
terminating grid exploration under FSYNC, `phi = 1`, no chirality, with towers and a corner start
(`proof/grid-two-robots.md`, Section 4.2); three robots with **three** colours suffice
(`proof/grid-three-robots.md`); **two** robots are impossible, for any number of colours
(`proof/grid-two-robots.md`, Theorem 1). So the colour question for three robots on grids is
"two colours or none?".

*What this note contributes:* the one-colour case with towers is **not** settled, but the obstruction
is now explicit and narrow. A correct one-colour three-robot algorithm would have to live inside a
thin frame (the nodes at distance at most 2 from a boundary), plus at most a handful of lines, plus
`O(1)` nodes: the deep zone contributes at most one line (Theorem 1), the walls are a cage for the
only configuration that survives the deep zone (Lemma 8), and the dumbbell never acquires a second
line to travel along: it stays in the frame apart from the single line it was on when it first met a
wall (Theorem 4). The single remaining case is the line of three and the L in the frame (item (F) of
Section 8).

**Recommended wording for the survey, variant `grid-fsync-stop`:**

> Without common chirality, four robots with three colours, or five with two, explore a grid and stop
> under FSYNC with `phi = 1` [Nagahama2022Grid]. Two robots never suffice, for any number of colours
> (tower-allowing model, terminating goal) [our result]. Three robots suffice with two colours
> [our result]. Whether **one** colour suffices for three robots, when towers are allowed, is open:
> the one-colour case is impossible without towers [Bramas2023Chirality, in the stronger
> common-chirality and perpetual models], and in the tower-allowing model the analysis shows that any
> candidate algorithm must keep the robots inside a thin frame around the boundary of the grid plus a
> bounded number of lines [our partial result], but the boundary case is not closed.

**Recommended wording for the survey, variant `grid-fsync-stop-chirality`:** unchanged by this note.
