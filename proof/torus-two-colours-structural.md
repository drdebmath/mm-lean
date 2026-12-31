# Structural analysis: three robots, two colours, phi = 1, FSYNC, perpetual exploration of a torus without chirality

Companion file to `proof/torus-two-colours.md`. It does **not** modify that file; it
repeats the model so that it can be read alone, and then develops a purely
mathematical (no search) analysis of the obstruction.

**Statement S (the target).** Let `A` be any algorithm for 3 robots with 2 colours on a
`C x R` torus (`C, R >= 4`, visibility 1, FSYNC, no common chirality, self-inconsistent
frames, exclusive). If `3 | C` and `3 | R`, then `A` does not solve perpetual torus
exploration (PTE).

**What this file achieves.**

* A self-contained model, and a complete classification of the *views* of a robot and of
  the *adversary's freedom* in each view (Lemma 1). This is the technical core on which
  every later statement rests, and it is checkable by hand.
* Three general structural theorems, each proved by hand, valid for **every** algorithm:
  the **isolation trap** (Thm 1), the **travelling-pair lemma** (Thm 2), and the
  **turning lemma** (Thm 3). Together they say: *a correct algorithm must keep two
  robots glued into a rigidly translating pair and a third robot parked next to the
  pair's line; the pair must turn at every encounter; and the encounter must rotate the
  roles of the three robots* (Thm 4).
* A description and proof of the **standard travelling patterns** (the only patterns I
  can show to be non-fatal), and a proof that each of them visits only a proper subset
  of the torus whenever `3 | R` (resp. `3 | C`). This is Theorem 5. It is the source of
  the factor 3: the swept lines of the main pattern are spaced exactly 3 apart (the
  alternative pattern has them spaced 2 apart, and fails for the same reason).
* An honest account of the **gap**: I do **not** prove Statement S for arbitrary
  algorithms. What is missing is a finite but non-trivial case analysis of the remaining
  meeting outcomes (Section 7 lists them precisely).

Everything below is a mathematical argument. The only computation performed is a
30-line simulation of the already-known Algorithm B used as a *sanity check* of the
hand analysis (Section 6.3); no search was run and no output of that simulation is used
as a step of any proof.

---

## 1. The model

Fix `C, R >= 4`. The torus is `T = Z_C x Z_R`; write `v(i,j)` for the node in column `i`
and row `j` (indices mod `C` and mod `R`). The four *directions* are
`E = (1,0)`, `N = (0,1)`, `W = (-1,0)`, `S = (0,-1)`.

**Robots.** There are exactly three robots. Each carries a light of colour in
`{1,2}`. A *configuration* is a set of three pairs `(p, c)` with distinct nodes `p`;
the colour `c` is the colour of the robot at `p`. *Exclusivity*: no two robots may
occupy the same node, and (as in Darwich et al.) no two robots may traverse the same
edge in opposite directions in the same round ("no swap"). A configuration violating
either rule is *illegal*.

**Rounds (FSYNC).** In each round, simultaneously for all three robots:

1. *Look.* A robot at `p` sees the **view** `v(p)`: the five nodes `p, p+E, p+N, p+W, p+S`,
   each labelled with the colour of the robot standing there, or with `0` ("empty") if
   nobody stands there. The robot also sees its own colour. There are no towers and no
   obstructions (at visibility 1 opacity is irrelevant).
2. *Compute.* The robot outputs a pair `(d, c')` where `d` is one of `{E,N,W,S,Idle}`
   (a direction or "stay") and `c'` is its new colour. The rule is a *transition
   function* `T : Views -> {Idle,E,N,W,S} x {1,2}`; the same table is used by all
   robots. A robot's decision depends on its view only.
3. *Move.* The robot moves one step in the direction `d` (or stays if `d = Idle`), and
   its light becomes `c'`.

**Orientation (no chirality, self-inconsistent).** The view a robot *perceives* is
`f(v(p))` for an element `f` of the dihedral group `D_4` (4 rotations, 4 reflections)
of the square, centred at the robot. The adversary picks `f` **independently for each
robot in each round** ("self-inconsistent"). The robot computes `d = T(f(v(p)))` and the
**global** move is `f^{-1}(d)`.

**Initial configuration.** `Init` is a map from tori to non-empty sets of
configurations; it may depend on the torus. We use the standard consequence (Darwich
et al., and the round-2 report): *every configuration reachable from an initial
configuration is a legal initial configuration*, so an impossibility proof may start
from any reachable configuration.

**PTE (perpetual torus exploration).** `A` solves PTE on `T` if in **every** execution of
`A` on `T`, every node of `T` is occupied infinitely often. To show that `A` does *not*
solve PTE it suffices to exhibit **one** execution in which some node is occupied only
finitely often.

**Equivariance (Lemma 2).** WLOG the rule table is `D_4`-equivariant, i.e. it is defined
on one representative of each `D_4`-orbit of views and extended by the group action.
Then for a global view `v` with stabiliser `Stab(v) <= D_4`, the set of global moves the
adversary can force is the `Stab(v)`-orbit of the prescribed move. In particular:

* if `Stab(v)` is trivial the move is **forced**;
* otherwise the adversary has a genuine choice, and the size of the orbit is the number
  of possible global moves.

This is what Lemma 1 tabulates.

---

## 2. Literature

The question is the one raised by Darwich, Ooshita, Potdar & St-Hilaire, *Perpetual
exploration of a torus with luminous robots*, TCS **976** (2023) 114143 (local copy
`papers/Darwich2023Torus.pdf`): they exhibit an algorithm `A2` with **3 robots and 3
colours** that explores every torus without common chirality, and conjecture that
**three colours are necessary** when the visibility range is one.

| paper | model | result | does it answer S? |
|---|---|---|---|
| Darwich et al., SSS 2022 (LNCS 13751) | torus, FSYNC, **with** chirality | 3 robots / 2 colours (A1) | no: chirality only |
| Darwich et al., TCS 976 (2023) | adds the no-chirality case; `IT` = rotations + reflections, self-inconsistent | 3 robots / 3 colours (A2); Thm 1 (2 robots impossible), Thm 2 (3 *anonymous, oblivious* robots impossible, even with chirality); **conjecture: 3 colours are necessary** | poses the question; no lower bound on colours |
| Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021 | finite grid, FSYNC, no chirality | 2 robots impossible; 3 robots / 3 colours at `phi=1` | no (grid, walls) |
| Bramas, Devismes, Lafourcade, ICDCN 2021 / TCS 2023 | grid, chirality | 2 robots / 3 colours | no |
| Bramas, Devismes, Durand, Lafourcade, Lamani, SSS 2024 / TCS 1082 (2026) | grid, ASYNC | `phi=1` impossible in ASYNC; 3 robots / 2 colours at `phi=2` | no (ASYNC, `phi=2`) |
| Ooshita et al., OPODIS 2022 (`Ooshita2022Ring.pdf`) | **rings** | a Green–White *pair* of two differently coloured agents travels on a ring | yes, as a **tool**: it shows that a differently coloured *pair* can travel, and that the two roles must be distinguishable — the pair of Theorem 2 below |
| Ooshita et al., OPODIS 2024 / CANDARW 2025 (`Ooshita2024Crash.pdf`, `Ooshita2025Colors.pdf`) | rings, crashes | crash-tolerant ring exploration with colours | no (rings) |
| round-2 report `proof/torus-two-colours.md` | torus, FSYNC, no chirality | **Algorithm B** (3 robots, 2 colours) explores every `C x R` torus with `3 ∤ R` or `3 ∤ C`; a computer-assisted impossibility for the 45 tori with `3 | C`, `3 | R`, `6 <= C <= R <= 30` | gives the target statement for finitely many tori, by search; **this file aims at the structural reason** |

Two remarks on the state of the art that are relevant here.

* Darwich et al.'s Theorem 2 (three *anonymous* robots cannot explore a torus) is, in
  disguise, the first two of my lemmas: their case "(i) three isolated robots" is my
  Theorem 1, and their remark "the two robots that see each other cannot travel
  together in a direction (because they have the same view)" is the reason why, with
  three anonymous robots, the pair is stuck. Colours are exactly what breaks that
  argument — but only for a pair of *different* colours, and with two colours and three
  robots one of the three must share its colour with another. This is the tension that
  the rest of the file makes precise.
* The round-2 report's Algorithm B moves its whole group in steps of 3 rows per period
  and conjectures that "the translation vectors are always in `3Z x 3Z`". Section 6
  below identifies the *geometric reason* for the 3.

**What I could not access / verify in this session.** The web-search tool was
unavailable (every query was cancelled), so I could not repeat the delegated literature
check of the round-2 report. I did query the arXiv API directly (three queries:
`"torus" AND "exploration" AND "chirality"`, `abs:"perpetual exploration" AND
abs:"torus"`, `abs:"robots" AND abs:"torus" AND abs:"exploration"`); the last two
returned 0 and 2 hits respectively, and none of them is about mobile-agent exploration
of a torus. The relevant work appears only in conference proceedings (SSS, TCS, OPODIS,
NETYS, ICDCN), which are not harvested by the arXiv API. DBLP and Semantic Scholar were
not reachable (as in the round-2 report). The local PDF of Darwich et al. was read
directly, and the statements quoted above (definitions of `View`, `Algorithm`, PTE;
Theorems 1 and 2; Lemma 2) are taken from it.

**Verdict.** The question is open in the published literature; the round-2 report
already says so with ~85% confidence. My contribution here is not a literature claim but
a structural one.

---

## 3. Views, stabilisers, and the adversary's freedom

**Definition 3.1 (view).** For a robot at `p` with colour `c`, the *global view* is
`v = (c; s(p+E), s(p+N), s(p+W), s(p+S))` where `s(q)` is `0` if `q` is empty and the
colour of the robot at `q` otherwise.

`D_4` acts on views by permuting the four neighbour slots. For `g in D_4` and a
direction `d`, let `g(d)` be the image of `d`; the induced action on a view is
`(g.v)[g(d)] = v[d]`.

**Definition 3.2 (stabiliser, orbit).** `Stab(v) = { g in D_4 : g.v = v }`. If the
prescribed move (in the frame of the canonical representative of the orbit) is `m`, the
set of global moves the adversary can realise is

> `Orb(v,m) = { f^{-1}(m) : f in D_4 with f.v = v }`,

which has `|Stab(v)|` elements, and is the `Stab(v)`-orbit of `m` (the stabilisers of
`v` and of its representative are conjugate).

**Lemma 1 (classification of views).** Let a robot have global view `v` and let
`c` be its own colour. Write `S` for the set of occupied neighbours, with their colours.
There are exactly the following cases; in each case the adversary's freedom is as
stated.

| # | occupied neighbours | their colours | `|Stab(v)|` | orbits of the 4 directions |
|---|---|---|---|---|
| 0 | none | – | 8 | one orbit `{E,N,W,S}` |
| 1 | one, in direction `d` | any | 2 | `{d}`, `{-d}`, `{the two perpendicular}` |
| 2 | opposite (`d` and `-d`) | **different** | 2 | `{d}`, `{-d}`, `{the two perpendicular}` |
| 2 | opposite | **equal** | 4 | one orbit `{E,N,W,S}` |
| 2 | perpendicular (`d_1,d_2`) | **different** | 1 | `{E}`,`{N}`,`{W}`,`{S}` (all singletons) |
| 2 | perpendicular | **equal** | 2 | `{d_1,d_2}`, `{-d_1,-d_2}` |

*Proof.* `D_4` acts on the four directions as the symmetries of the square. We identify
the eight elements as the identity, the rotations `r_1,r_2,r_3` (by `90,180,270`
degrees) and the reflections `s_0` (in the axis `E-W`), `s_1` (in the axis `N-S`),
`s_2` (in the diagonal `E-N`) and `s_3` (in the diagonal `E-S`).

*Case 0.* The view is a single coloured cell; every element of `D_4` fixes it, so
`|Stab| = 8` and the four directions form one orbit.

*Case 1.* Say the occupied neighbour is at `E`. The elements fixing the pair of cells
`{centre, E}` are the identity and the reflection `s_0` (in the axis `E-W`), which
fixes `E` and `W` and interchanges `N` and `S`. Hence `|Stab| = 2` and the orbits are
`{E}`, `{W}`, `{N,S}`. (The colours of the two cells are irrelevant: the reflection
`s_0` fixes both cells.) The other directions are obtained by rotating.

*Case 2, opposite, different colours.* Say `E` has colour `c_1 != c_2 =` the colour
at `W`. The reflection `s_0` fixes both `E` and `W` and preserves the colours, so it is
in the stabiliser; `s_1` and `r_2` interchange `E` and `W` and therefore do not preserve
the colours; `s_2,s_3` send `E` to `N` or `S` and are out. So `Stab = {1, s_0}` and the
orbits are `{E}`, `{W}`, `{N,S}`: the moves *along* the line through the two neighbours
are forced, the two perpendicular ones are interchangeable.

*Case 2, opposite, equal colours.* Now also `s_1` and `r_2` preserve the view, so
`Stab` is the Klein four-group; it acts transitively on the four directions: one orbit.

*Case 2, perpendicular, different colours.* Say `E` has colour `c_1 != c_2 =` the colour
at `N`. The only element of `D_4` preserving the set `{E,N}` is `s_2`, the reflection in
the diagonal `E-N`, which interchanges `E` and `N`; since the colours differ, `s_2` is
*not* in the stabiliser. Hence `Stab = {1}` and all four directions are singletons:
**the move is forced**.

*Case 2, perpendicular, equal colours.* Now `s_2` preserves the view; the remaining
elements do not preserve the set `{E,N}`. So `Stab = {1, s_2}` and the orbits are
`{E,N}` and `{W,S}`. ∎

**Consequences used later.**

* **(C1)** A robot that sees *no* neighbour can be sent by the adversary in **any** of
  the four directions (case 0) — but only if the rule prescribes a move at all; if the
  rule prescribes `Idle` the robot does not move.
* **(C2)** A robot that sees exactly one neighbour can be sent towards it or away from
  it (both forced), or into either of the two perpendicular directions (the adversary's
  choice), but not into a mixture.
* **(C3)** A robot that sees two neighbours of *different* colours at a right angle has
  a **forced** move. This is the only way a robot's move can be completely forced, and
  it is the mechanism behind every "role rotation" below.
* **(C4)** A robot that sees two neighbours of *equal* colour at a right angle, or two
  opposite neighbours of equal colour, has the *maximum* freedom (2 or 4 choices).
* **(C5)** A robot that sees two opposite neighbours of *different* colours must be
  prescribed a perpendicular move, or else it has no legal move (both along-line
  neighbours are occupied). The perpendicular choice is then the adversary's.

**Lemma 2 (equivariance WLOG).** It suffices to consider `D_4`-equivariant rule tables.

*Proof.* Let `T` be any rule table, and let `T'` be the table defined on orbit
representatives and extended equivariance. For any global view `v` and any frame `f`,
the move that the adversary can realise under `T` is `f^{-1}(T(f(v)))`; the set of such
moves over all `f` is contained in the `Stab(v)`-orbit computed from `T'`
(by construction `T'` reproduces `T` on the representatives, and the stabiliser orbits
are the same). Hence the adversary has *at least* as much freedom under `T'` as under
`T`; so an execution that defeats `T'` is, after the same choice of frames, an
execution of `T`. If `T` explored, `T'` would explore. ∎

---

## 4. Two general structural theorems

Throughout, `A` is an algorithm that we *suppose* solves PTE on `T`; we then derive
contradictions. All statements are for `C, R >= 5` (see the remark at the end of
Theorem 1 for the small sides). Recall from the round-2 report the *adjacent-pair
lemma*: in every correct algorithm some reachable configuration has two adjacent
robots, and any reachable configuration may be taken as the initial configuration. So
it suffices to start from a configuration with an adjacent pair.

### 4.1 The isolation trap

**Theorem 1 (isolation trap).** Suppose that an execution of `A` reaches a
configuration in which the three robots are pairwise non-adjacent. Then `A` does not
solve PTE on `T`.

*Proof.* Call a robot *pinned* if its rule for the view "no occupied neighbour"
prescribes `Idle`. By (C1) every non-pinned robot can be sent by the adversary in any
of the four directions; a pinned robot cannot move at all.

We construct an infinite legal continuation in which the visited set is contained in the
union of at most three rows, which is a proper subset of `T` (as `R >= 4`).

*Case 1: no robot is pinned.* The adversary moves all three robots **East** in every
round. The configuration is therefore translated by one step East per round, so the
pairwise distances are constant: the three robots remain pairwise non-adjacent, and each
of them stays forever in the row it currently occupies. Hence the visited set is
contained in the union of the (at most three) rows in which the robots sit at that
moment. Nodes outside these rows are visited only finitely often, so PTE fails.

*Case 2: at least one robot is pinned.* Say robot 3 is pinned at `p_3`, and robots 1
and 2 are not. The adversary keeps robot 3 fixed and moves robots 1 and 2 in a **common**
direction `d` in every round, choosing `d` among the *safe* directions

> `Safe(i) = { d in {E,N,W,S} : dist(p_i + d, p_3) >= 2 }`,

where `p_i` is the current position of robot `i`; the distance is the graph distance on
the torus. We check that a common safe direction always exists.

Since `dist(p_i, p_3) >= 2`, the only moves of robot `i` that are *not* safe are those
landing at distance `<= 1` from `p_3`, i.e. `p_3 in {p_i + d + e : e in {0,E,N,W,S}}`
with `p_3 != p_i + d`. For `dist(p_i,p_3) = 2` this is at most two directions (one if
`p_3` is straight ahead of `p_i`, two if `p_3` is diagonally ahead), and for
`dist(p_i,p_3) >= 3` it is empty. Hence `|Safe(i)| >= 2`.

If `Safe(1) ∩ Safe(2) != ∅` the adversary uses a common direction; both robots are
translated by the same vector every round, so their mutual distance is constant, and by
construction both stay at distance `>= 2` from `p_3`; the three robots remain pairwise
non-adjacent, robots 1 and 2 stay in their rows, and robot 3 is fixed. The visited set
is contained in the union of three rows.

If `Safe(1) ∩ Safe(2) = ∅`, then (as both sets have at least two elements and the
unsafe sets have at most two elements) `Safe(1)` and `Safe(2)` are exactly two-element
sets of opposite compass directions; up to a symmetry of the square we may assume
`Safe(1) = {E,N}` and `Safe(2) = {W,S}`. The adversary now uses a *horizontal* safe
direction for each robot separately: robot 1 goes `E` and robot 2 goes `W`. We check that
this is legal and that the two robots stay apart.

* **No collision.** The two robots would collide only if `p_1 + E = p_2 + W`, i.e. if
  `p_2 = p_1 + 2E`. But `Safe(1) = {E,N}` says that `W` and `S` are unsafe for robot 1, so
  `p_3` lies in
  `{p_1 + (-1,0), p_1 + (-1,1), p_1 + (-1,-1), p_1 + (0,-1), p_1 + (1,-1)}`;
  and `Safe(2) = {W,S}` says that `E` and `N` are unsafe for robot 2, so `p_3` lies in
  `{p_2 + (1,0), p_2 + (1,1), p_2 + (1,-1), p_2 + (0,1), p_2 + (-1,1)}`. With
  `p_2 = p_1 + 2E` the second set becomes
  `{p_1 + (3,0), p_1 + (3,1), p_1 + (3,-1), p_1 + (2,1), p_1 + (1,1)}`, which meets the
  first set only on a 5-column torus (through `p_1 + (4,0) = p_1 + (-1,0)` and
  `p_1 + (4,1) = p_1 + (-1,1)`). So for `C >= 6` the two sets are disjoint, and the
  configuration at hand does not exist.
* **The two robots stay apart.** They move along the same line in opposite directions, so
  their horizontal distance shrinks by 2 per round and they could become adjacent. This
  cannot happen either: if `p_2 = p_1 + (a,0)` with `a >= 3`, the safety of `E` for robot 1
  forces `p_3` into the first set above, and the safety of `W` for robot 2 forces `p_3` into
  the second set with `p_2 = p_1 + (a,0)`; the two sets meet only for `a = 4` on a
  5-column torus, and for `a = 3` only on a 4-column torus. So for `C >= 6` the
  configuration does not exist; the distance between the two robots is at most 2, a distance
  of 2 would make them collide (excluded above), and a distance of 1 is excluded by the
  hypothesis that the robots are pairwise non-adjacent.

(Correction: the original version of this paragraph argued that the two "unsafe" sets are
disjoint as soon as `C >= 5`, and that moving in opposite directions makes the distance
grow. Both statements are false: the sets meet when `p_2 = p_1 + 2E`, and moving in
opposite directions can *decrease* the distance. The conclusion is right for `C >= 6`,
which is all that is needed in the setting of Statement S, where `3 | C` and `3 | R` give
`C, R >= 6`.)

In all cases the continuation is legal (no collision, no swap: the robots stay pairwise
at distance `>= 2`), and the visited set is contained in the union of at most three
rows, a proper subset of `T`. The nodes outside are occupied only finitely often, so
PTE fails. ∎

**Remark (small sides).** The proof of Case 2 used `C >= 5` in one spot (the two
"unsafe" sets can meet on a 4-column torus). For `C = 4` or `R = 4` the same conclusion
holds after a slightly different choice (confining the robots to three *columns*
instead); we do not need it, because in the setting of Statement S we have
`3 | C`, `3 | R` and hence `C, R >= 6`. ∎

**Interpretation.** A correct algorithm may never let the three robots become pairwise
non-adjacent. In particular, at every moment of every execution of a correct algorithm,
**some two robots are adjacent**.

### 4.2 The travelling pair

**Definition 4.1 (pair, leader, trailer, lone).** In a configuration with an adjacent
pair `{A,B}` and a third robot `C` that is adjacent to neither, the pair is *rigid* if
in a round `A` moves to `B`'s node and `B` moves one step further along the line `AB`
(or the mirror image). The member that *follows* is the **trailer** `T`, the member that
*leads* is the **leader** `L`, and the third robot is the **lone** robot `Z`.

**Theorem 2 (travelling pair).** Let `A` solve PTE, and let a configuration consist of
an adjacent pair `{T,L}` and a lone robot `Z` adjacent to neither. Then:

1. **(no same-colour pair)** `T` and `L` have *different* colours, and moreover a
   same-colour adjacent pair can never travel: such a pair (together with a third robot
   that is not adjacent to them) is fatal;
2. **(no perpendicular rule)** if the pair is rigid in the current round, then the rule
   for `T`'s view ("own colour `c`, exactly one neighbour of colour `c' != c`") is
   *towards* that neighbour and the rule for `L`'s view is *away* from it;
3. **(rigidity)** in every subsequent round in which `Z` stays adjacent to neither `T`
   nor `L`, the pair translates rigidly by one node per round, in a *fixed* direction;
4. **(the lone robot is frozen and on the line)** the rule prescribed for the view "own
   colour `c`, no neighbour" is `Idle` for the colour of `Z`, and `Z` lies on the line
   of the pair or at distance exactly 1 from that line.

*Proof.*

*Part 1.* Suppose `T` and `L` have the same colour `c`. Their views are of type
"one neighbour of colour `c`": by Lemma 1 (case 1) the stabiliser of `T`'s view is
`{1, s}` with `s` the reflection in the axis `TL`, and the stabiliser of `L`'s view is
`{1, s'}` with `s'` the reflection in the same axis (through the midpoint of the edge).
The prescribed move `m` therefore has the same "shape" for both robots: it is either
the direction *towards* the partner, or *away* from it, or one of the two perpendicular
directions.

* `m` = towards: `T` moves into `L`'s node and `L` moves into `T`'s node (the moves
  towards the partner are forced, case 1 of Lemma 1). This is either illegal (a swap) or,
  if swaps are allowed, the two robots exchange places; in the latter case the pair
  oscillates between two nodes and never travels.
* `m` = away: `T` and `L` move apart, to distance 2. Their views then contain no
  neighbour at all, and the three robots (the third one is not adjacent to them) are
  pairwise non-adjacent: fatal by Theorem 1.
* `m` = perpendicular: the adversary chooses the two perpendicular directions *away from
  each other* (the two robots' orbits are `{N,S}` and `{N,S}` in their own frames, and
  the adversary may pick the diverging global directions). The pair separates, and again
  Theorem 1 applies.
* `m` = `Idle` (possibly with a colour change): the pair does not move at all in this
  round; the views of the two robots do not change (the third robot stays away and they
  stay adjacent), so the same rule applies again and again: the pair never travels, and
  the set of nodes visited by the pair is contained in two nodes.

In every case the execution is not a PTE execution. In the first three cases the
configuration becomes one of three pairwise non-adjacent robots, which is fatal by
Theorem 1. In the last case the pair never leaves its two nodes, and the third robot
`Z` is confined as well: `Z` is isolated (it is adjacent to neither `T` nor `L`, by the
hypothesis of the theorem), so if the rule for the view "no occupied neighbour" prescribes
a move, the adversary moves `Z` East in every round, which keeps `Z` in its row and keeps
it away from the pair; if that rule prescribes `Idle`, `Z` is frozen where it is. Either
way the visited set is contained in the two nodes of the pair together with one row, a
proper subset of `T`, so PTE fails. Hence `T` and `L` have different colours, and a
same-colour pair is fatal.

(Correction: the original version of this paragraph concluded from "the pair never leaves
its two nodes" alone, without confining the third robot. The third robot is isolated here,
so the confinement is available, but it has to be said.) ∎

*Part 2.* Assume the pair is rigid in the current round, i.e. `T` moves into `L`'s node
and `L` moves one step beyond. The rule for `L`'s view ("own colour, one neighbour of
the *other* colour") must be "away": if it were "towards", `L` would move into `T`'s
node while `T` moves into `L`'s node — a swap, illegal. The rule for `T`'s view must be
"towards": if it were "away", `T` would move away from `L` while `L` moves further
away, so the pair would separate and, since `Z` is not adjacent to them, we would reach
the all-isolated configuration — fatal by Theorem 1. A perpendicular rule is excluded:
then `T` moves sideways (the adversary chooses the side) while `L` moves away from
`T`; the pair separates to distance 2 and we again reach the all-isolated
configuration. ∎

*Part 3 (rigidity).* Suppose the pair is rigid in the round `t` and the lone robot
stays non-adjacent to both in round `t+1`. By Part 2, `T` moves into `L`'s node and
`L` moves one step beyond, in the direction `d = L`'s position minus `T`'s position. The
*new* pair is again adjacent, with the same two colours, and the roles are determined
by the colours: the trailer is the member whose rule for "one neighbour of the other
colour" is "towards", the leader the one whose rule is "away" (Parts 1 and 2). Since the
roles are determined by the colours and not by the positions, the *same* robot is the
trailer and the *same* robot is the leader after the translation. Moreover the direction
of translation is `d`, again determined by the colours and the current geometry.
Inductively, as long as `Z` stays non-adjacent to the pair, the pair translates
rigidly by `d` every round and `d` never changes. ∎

*Part 4.* Suppose the rule for the view "own colour `c`, no neighbour" prescribes a
move (so `Z` is not pinned). We show that the adversary can then confine the visited set
to a proper subset of `T`.

The pair marches rigidly in a fixed direction `d` (Part 3) as long as `Z` stays
non-adjacent to it, and `d` does not change as long as the geometry of the pair does
not change. Say `d` is East (the other cases are the transpose). The adversary moves
`Z` East in every round as well. Then `Z` stays in its row, and the horizontal distance
between `Z` and each member of the pair is constant from round to round; since `Z` is
not adjacent to either member initially (it is isolated), it never becomes adjacent to
either, and the pair keeps marching rigidly (Part 3) and never meets `Z`. The visited
set is therefore contained in

> the line (row) of the pair, together with the row of `Z`,

a union of two rows, a proper subset of `T` (as `R >= 4`); all the other nodes are
occupied only finitely often, so PTE fails. (If `Z` happens to lie in the pair's own
row, the adversary instead moves `Z` into the pair: a collision, so the algorithm is
incorrect.) Contradiction. Hence the rule for the empty view must prescribe `Idle` for
the colour of `Z`: `Z` is frozen.

Finally, `Z` must be able to *meet* the pair, otherwise the pair marches around its
line forever while `Z` stands still, and the visited set is again the line plus one
node. The pair meets `Z` only if `Z` is on the line of the pair or at distance exactly 1
from it: if `Z` is at distance `>= 2` from the line, the pair never comes near it, and
the same confinement argument applies. ∎

**Interpretation.** A correct algorithm behaves as follows: two differently coloured
robots are glued into a pair that marches rigidly along a line at speed 1, forever, in a
direction fixed by the colours; the third robot is *frozen*; and the frozen robot is
parked on the line of the pair or immediately next to it.

### 4.3 The pair must turn

**Definition 4.2 (meeting, line).** A *line* of the pair is a row or a column of `T`. A
*meeting* is a round in which the lone robot `Z` is adjacent to one of the two members
of the pair. A meeting is a **side meeting** if `Z` is *not* on the line of the pair
(so `Z` is at perpendicular distance 1 from it) and a **head-on meeting** if `Z` *is*
on the line of the pair, in front of the leader.

**Theorem 3 (the pair must turn).** In a correct algorithm, at every meeting the
direction of the pair changes (it is perpendicular to the old direction). In
particular, the pair never marches along a line for ever.

*Proof.* Suppose the pair, having met `Z`, continues in the same direction `d`.

*The meeting was a side meeting* (`Z` at perpendicular distance 1 from the line).
Here the pair's behaviour *is* affected by the meeting, so the pair does not simply
march on: the analysis of the meeting is Theorem 4, and Theorem 4 shows that the only
surviving outcome of a side meeting is the leader's retreat, which is perpendicular to
the old direction. So the direction changes.

(Correction: the original version of this paragraph argued that the pair simply marches
on, because the pair's motion is rigid and unaffected by `Z` "as long as `Z` is not
adjacent to it". That is circular: the meeting is exactly a round in which `Z` *is*
adjacent to the pair, and the views of the pair change there, so the rigidity of
Theorem 2, Part 3 does not apply. The conclusion is right, but it is a corollary of
Theorem 4 and not of this argument. The head-on case below is proved directly.)

*The meeting was a head-on meeting* (`Z` on the line, in front of the leader). The
leader is adjacent to `Z`; the leader's view has two opposite occupied neighbours
(the trailer behind, `Z` in front), so by (C5) the leader must be prescribed a
perpendicular move, or it has no legal move at all (both along-line neighbours are
occupied). Hence the leader moves perpendicular, and the pair's direction changes.
Contradiction with the supposition.

So at a head-on meeting the direction *does* change, and at a side meeting it must. ∎

---

## 5. The side meeting: the roles rotate

We now analyse the side meeting in detail. This is where the factor 3 is born.

**Setting.** The pair marches East along the row `y = 0`. The trailer `T` (colour
`c_T`) is at `(x,0)`, the leader `L` (colour `c_L`, `c_T != c_L`) at `(x+1,0)`. The
lone robot `Z` is frozen at `(x_0, 1)`, i.e. at perpendicular distance 1 *north* of the
line (the case "south" is the mirror image). The sweep ends when the leader `L` arrives
at `(x_0, 0)`, the foot of the perpendicular from `Z`; at that moment `T` is at
`(x_0-1, 0)`.

The views at that moment are:

| robot | view (own colour; occupied neighbours) | case of Lemma 1 |
|---|---|---|
| `T` at `(x_0-1,0)` | `c_T`; one neighbour `L` (colour `c_L`) at `E` | case 1 |
| `L` at `(x_0,0)` | `c_L`; one neighbour `T` (colour `c_T`) at `W`, one neighbour `Z` at `N` | case 2, perpendicular |
| `Z` at `(x_0,1)` | colour of `Z`; one neighbour `L` at `S` | case 1 |

**Theorem 4 (the side meeting).** In a correct algorithm, at every side meeting:

1. the colour of `Z` is **different** from the colour of the trailer `T` (so it equals
   the colour of the leader `L`);
2. the leader `L` moves **South**, i.e. *away* from `Z`, and the trailer `T` moves into
   `L`'s node;
3. the lone robot `Z` changes colour during the meeting (from `c_L` to `c_T` and back);
4. consequently, in the round after the meeting the old leader `L` retreats one more
   step South, the trailer `T` either stays or also moves South, and `Z` changes colour
   back to `c_L`; the result is one of the two *standard travelling patterns* of
   Section 6, in which the roles have rotated: the old trailer stays the trailer, the
   old lone robot `Z` becomes the new leader, and the old leader `L` becomes the new
   frozen lone robot.

*Proof of Part 1.* If `Z` had the trailer's colour `c_T`, then `L`'s view would have two
perpendicular neighbours of the **same** colour, and by Lemma 1 (case 2, equal colours)
the stabiliser is `{1, s_2}` with `s_2` the reflection in the diagonal `W-N`; the orbits
of the moves are `{W,N}` and `{E,S}`. If the rule prescribes a move in the orbit
`{W,N}` ("towards one of the two neighbours"), the adversary chooses `W`, and `L` moves
into `T`'s node while `T` moves into `L`'s node (the trailer always moves towards the
leader, Theorem 2): an illegal swap, or, if swaps are allowed, the two robots of the
pair merely exchange places and the pair does not travel. If the rule prescribes a move
in `{E,S}` ("away from both"), the adversary chooses `E`: the pair continues straight
East, which is fatal by Theorem 3 (the pair must turn). Hence `Z`'s colour must differ
from `c_T`, i.e. `Z` has the leader's colour `c_L`. ∎

*Proof of Part 2.* Now `L`'s view has perpendicular neighbours of *different* colours
(`c_T` at `W`, `c_L` at `N`), so by Lemma 1 (case 2, different colours) `L`'s move is
**forced**. The four possibilities are:

* `W` (towards `T`): `T` moves East into `L`'s node (Theorem 2, Part 2), so `L` moving
  West is a swap: illegal, or the pair does not travel. Excluded.
* `E` (continuing East): the pair marches on, which is fatal by Theorem 3. Excluded.
* `N` (towards `Z`): then `Z` must move (otherwise a collision). `Z`'s view is "one
  neighbour of colour `c_L`", and `Z` has colour `c_L`, i.e. this is the view "one
  neighbour of *the same* colour". We treat the possible rules for that view:
  - "`Idle`" (possibly with a colour change): `Z` does not move and `L` moving North is
    a collision: illegal. Excluded.
  - "away from the neighbour" (i.e. North): then `Z` moves to `(x_0,2)` and `L` to
    `(x_0,1)`, and the configuration is the vertical line `T` at `(x_0,0)`, `L` at
    `(x_0,1)`, `Z` at `(x_0,2)`. In the next round, `Z`'s view is "one neighbour of the
    same colour" and the rule is "away", so `Z` moves North; `T`'s view is "one
    neighbour of the other colour" and the trailer's rule is "towards", so `T` moves
    North into `L`'s node; and `L`'s view is "perpendicular neighbours of different
    colours", so `L`'s move is forced and the only legal option is North (South would
    be a swap with `T`, and East or West would leave the three robots pairwise
    non-adjacent, which is fatal by Theorem 1). Hence the whole vertical line marches
    North at speed 1 for ever, and the visited set is contained in the single column
    `x_0`: a proper subset of `T`. PTE fails. Excluded.
  - "a perpendicular move": the adversary chooses it. Then the three robots form an
    *L-shape*: `L` at `(x_0,1)` (it took `Z`'s node), `Z` at `(x_0 ± 1, 1)`, `T` at
    `(x_0,0)`. `L` is the corner; its neighbours are `T` (colour `c_T`, South) and `Z`
    (colour `c_L`, East or West): different colours, so `L`'s move is again forced. `L`
    may move: South (into `T`'s node: a swap, illegal), East/West (into `Z`'s node:
    `Z` must then move), North or the direction opposite to `Z` (away from both).
    - "away from both": the three robots become pairwise non-adjacent (all pairwise
      distances become 2): fatal by Theorem 1.
    - into `Z`'s node: `Z`'s view is again "one neighbour of the same colour", so the
      rule is the same as above. If it is "`Idle`": a collision, excluded. If it is
      "away": `Z` moves away from `L`, and the result is an adjacent pair of the *same*
      colour `c_L` (`L` and `Z`) together with the third robot `T` at distance 2, which
      is fatal by Theorem 2, Part 1 (a same-colour pair cannot travel: with the rule
      "away" the pair separates and the three robots become pairwise non-adjacent).
      If it is "perpendicular", the adversary chooses: moving North gives again a
      same-colour pair `L,Z` with `T` isolated (fatal as just said); moving South gives
      an L-shaped triple with `Z` as the corner; repeating the analysis, the only
      outcomes are (i) an all-isolated configuration (Theorem 1), (ii) a same-colour
      pair with an isolated third robot (Theorem 2, Part 1), or (iii) a configuration in
      which the three robots occupy three cells of one 2x2 block, with two of them of
      colour `c_L` and one of colour `c_T`. In case (iii) the *coloured* configuration
      is the same as it was two rounds earlier (the two same-coloured robots have
      exchanged their cells), so the adversary may repeat the cycle for ever; the visited
      set is then contained in that 2x2 block together with the finitely many nodes
      visited before: a proper subset of `T`. In all cases the execution is not a PTE
      execution. Excluded.
* `S` (away from `Z`): the leader retreats. This is the only surviving case. ∎

*Proof of Part 3 and Part 4.* Assume `L` moved South to `(x_0,-1)` and `T` moved East
into `(x_0,0)`.

*(`Z` must recolour.)* Suppose `Z` did not change colour in this round, so `Z` still
has colour `c_L`. Then in the next round:

* `Z`'s view is "own `c_L`, one neighbour of colour `c_T` (`T`) at `S`". This is the
  *leader's* view type ("own colour, one neighbour of the other colour"), whose rule is
  "away from the neighbour" (Theorem 2, Part 2) and is forced (Lemma 1, case 1). Hence
  `Z` moves North, to `(x_0,2)`.
* `L`'s view is "own `c_L`, one neighbour of colour `c_T` (`T`) at `N`", so by the same
  rule `L` moves South, to `(x_0,-2)`.
* `T`'s view is "own `c_T`, one neighbour of colour `c_L` (`L`) at `S` and one neighbour
  of colour `c_L` (`Z`) at `N`": two *opposite* neighbours of the *same* colour, so by
  Lemma 1 (case 2, opposite, equal colours) the stabiliser is the Klein four-group and
  all four directions form a single orbit: the adversary may choose East or West, and
  `T` then leaves the line. The three robots are then at `(x_0,-2)`, `(x_0,2)` and
  `(x_0 ± 1, 0)`, which are pairwise at distance `>= 2`: the all-isolated configuration,
  fatal by Theorem 1.

Hence `Z` must change colour in the first round of the meeting.

*(`Z`'s rule for the same-colour view.)* We now know that `Z` changed colour, so `Z`'s
colour is `c_T` (the only other colour). In the next round `Z`'s view is "own `c_T`, one
neighbour of colour `c_T` (`T`) at `S`" — again the same-colour view. We check the
possible rules for it.

* "`Idle`" (with or without a colour change): `Z` stays at `(x_0,1)`. If it also
  changes colour, it becomes `c_L` again and we obtain the two standard patterns of
  Section 6. If it does not change colour, `Z` remains of colour `c_T`, and the next
  side meeting (Theorem 4, Part 1) is ambiguous and hence fatal; so in a correct
  algorithm the same-colour rule is "`Idle` **and** change the colour" in this branch.
* "away from the neighbour" (i.e. North): `Z` moves to `(x_0,2)`. The configuration
  then depends on `T`'s move, which is analysed below: if `T` stays, the three robots
  are pairwise non-adjacent and we are done (Theorem 1); if `T` moves South, one obtains
  a pair `(T,L)` marching South with the lone robot `Z` on their line at distance 3
  behind the trailer. That configuration is *not* analysed further here; it is listed as
  an open case in Section 7, (O3). (Its sweep-line spacing is 3, so it is very likely
  obstructed as well, but we do not claim it.)
* "towards the neighbour" (i.e. South, into `T`'s cell): `T`'s move is an along-line
  move (forced, see the last bullet below). If `T` moves North, `T` and `Z` exchange
  their cells: a swap, which is illegal. If `T` moves South, then `Z` lands on `T`'s old
  cell and the two robots of the pair, `Z` and `T`, have the *same* colour `c_T`:
  fatal by Theorem 2, Part 1 (a same-colour pair cannot travel), unless `Z` changed
  colour, which is an open case (Section 7, (O3)).
* "a perpendicular move": the adversary chooses it, `Z` leaves the line, and the three
  robots are pairwise non-adjacent: fatal by Theorem 1.

Thus, in the branch that leads to the standard patterns, the rule for the view "one
neighbour of the same colour" is "`Idle`, and change the colour" — in both directions,
as it applies to a robot of colour `c_L` meeting a robot of colour `c_L` and to a robot
of colour `c_T` meeting a robot of colour `c_T`.

*(`T`'s move in the second round.)* `T`'s view is now "own `c_T`, one neighbour of
colour `c_L` (`L`) at `S` and one neighbour of colour `c_T` (`Z`) at `N`": two opposite
neighbours of *different* colours, so by Lemma 1 (case 2, opposite, different colours)
the two along-line moves are forced and the two perpendicular ones are the adversary's.
The rule for this view can therefore be:

* "`Idle`": `T` stays. This is the *spacing-3* pattern (Section 6.1).
* "South": `T` moves into `L`'s old node, and `L` (moving South) is at `(x_0,-2)`, so
  no collision; the new pair is `(T,L)`, marching South, and the lone robot is `Z` at
  `(x_0,1)`, on their line. This is the *spacing-2* pattern (Section 6.1).
* "North": `T` moves into `Z`'s cell. In the branch where `Z` stays (the same-colour rule
  is "`Idle`") this is a collision, illegal; the combinations with a moving `Z` are among
  the open cases of Section 7, (O3).
* a perpendicular move: the adversary chooses it; `T` leaves the line and the three
  robots become pairwise non-adjacent (distances `2,3,3`): fatal by Theorem 1.

This exhausts the possibilities, and gives the two standard patterns. ∎

**Summary of Theorem 4.** At a side meeting the *roles rotate*:

```
before:   T (colour c_T) --- L (colour c_L)     Z (colour c_L)  one row North of the line
                    pair marching East

after:    T (colour c_T) --- Z (colour c_L)     L (colour c_L)  on the new line, behind
                    pair marching North         (frozen lone, 3 rows behind the new trailer)
```

and, in the alternative (spacing-2) case, the pair `(T,L)` marches South with the lone
robot `Z` on their line in front of them.

---

## 6. The standard travelling patterns, and the factor 3

### 6.1 Definition

We now describe the two patterns that survive the analysis of Theorem 4. All
coordinates are given relative to the foot `(x_0,0)` of the perpendicular from the lone
robot `Z` to the sweep line `y = 0`; the lone robot sits at `(x_0,1)`, north of the
line.

**Definition 6.1 (the spacing-3 pattern, STP3).** Consider an execution and a moment at
which

* the trailer `T` (colour `c_T`) is at `(x,0)`,
* the leader `L` (colour `c_L != c_T`) is at `(x+1,0)`,
* the lone robot `Z` (colour `c_L`) is frozen at `(x_0,1)`,

and suppose the following phases occur, and repeat for ever:

* **(P1) sweep.** The pair marches East along the row `y = 0` (the trailer follows the
  leader), `Z` stays at `(x_0,1)`, until the leader arrives at `(x_0,0)`.
* **(P2) side meeting.** Round 1: `L` moves to `(x_0,-1)`, `T` moves to `(x_0,0)`, `Z`
  stays at `(x_0,1)` and changes colour to `c_T`. Round 2: `L` moves to `(x_0,-2)`,
  `T` stays at `(x_0,0)`, `Z` stays at `(x_0,1)` and changes colour back to `c_L`.
* **(P3) transverse.** The pair `(T,Z)` — now at `(x_0,0)` and `(x_0,1)`, with colours
  `c_T` and `c_L` — marches North along the column `x = x_0` (the trailer `T` follows
  the leader `Z`), `L` stays at `(x_0,-2)`, until the leader `Z` arrives at `(x_0,-3)`.
* **(P4) head-on meeting.** `Z` moves to `(x_0+1,-3)` or `(x_0-1,-3)` (the adversary
  chooses), `T` moves to `(x_0,-3)`, `L` stays at `(x_0,-2)` and changes colour to
  `c_T`.
* **(P5) one more round.** `T` moves to `(x_0 ± 1,-3)` (towards the new leader `Z`),
  `Z` moves to `(x_0 ± 2,-3)`, `L` stays at `(x_0,-2)` and changes colour back to
  `c_L`; the pair `(T,Z)` now marches East (or West) along the row `y = -3`.
* **(P6) next sweep.** The pair `(T,Z)` marches along the row `y = -3`, with `L` frozen
  at `(x_0,-2)`, one row North of the new line, until the leader reaches `(x_0,-3)`:
  this is P1 again, with the line `y = -3` in place of `y = 0`.

**Definition 6.2 (the spacing-2 pattern, STP2).** Same, except that in P2 the trailer
`T` does not stay in round 2 but moves South to `(x_0,-1)` (the leader `L` is at
`(x_0,-2)`); the new pair is then `(T,L)`, marching South along the column `x = x_0`,
with the lone robot `Z` at `(x_0,1)` on their line, north of them. The pair laps the
column and meets `Z` head-on when the leader `L` arrives at `(x_0,2)`; the new sweep
line is then the row `y = 2`, with the lone robot `Z` one row South of it.

**Remark (the hypothesis on the same-colour rule).** Both patterns presuppose that the
rule for the view "own colour `c`, one neighbour of colour `c`" is "`Idle`, and change
the colour" — the rule that Theorem 4, Part 3 forces in the branch that leads to a
travelling pattern. The alternative ("away"), which produces a pair marching along the
column with the lone robot on their line at distance 3 behind the trailer, is *not*
analysed further here; it is listed in Section 7, (O3). Its sweep-line spacing is 3,
so it is expected to be obstructed as well, but that is not proved here.

**Theorem 5 (the standard travelling patterns are obstructed).** Suppose an algorithm
`A` has an execution that follows STP3 or STP2. Then `A` does not solve PTE on `T` if
`3 | R` (for the orientation described above) or `3 | C` (for the transpose of the
pattern). In fact STP2 is obstructed for every `C, R >= 6`, whether or not `3` divides
them; only STP3 needs the divisibility. In fact STP2 is obstructed for every `C, R >= 6`, whether or not `3` divides
them; only STP3 needs the divisibility.

*Proof (STP3).* By construction, in P6 the new sweep line is the row `y = -3`, i.e.
**3 rows below** the previous sweep line, and the new lone robot `L` is again in the
column `x = x_0`, so that the whole pattern is repeated in the column `x_0`.
Inductively, the sweep lines are the rows

> `..., -6, -3, 0, ...`   (i.e. `y ≡ 0 (mod 3)`),

and every transverse march takes place in the column `x = x_0`. Consequently the set of
nodes ever occupied is contained in

> `S = { (x,y) : y ≡ 0 (mod 3) } ∪ { (x_0,y) : y in Z_R }`,

a union of `R/3` complete rows and one complete column. If `3 | R` then
`|S| = (R/3) C + R - R/3 < C R` (because `C >= 2`), so `S` is a proper subset of `T`;
all the nodes of `T \ S` are occupied only finitely often, and PTE fails. By
transposing the pattern (rows and columns exchanged) the same conclusion holds if
`3 | C`. In particular, if `3 | C` and `3 | R` then `A` does not solve PTE. ∎

*Proof (STP2).* **The pattern does not repeat; it breaks in the second cycle.** Here
is the trace, with `R >= 6` so that the rows used are distinct.

*Cycle 1.* After the side meeting the configuration is `T` (colour `c_T`) at `(x_0,-1)`,
`L` (colour `c_L`) at `(x_0,-2)` and the lone robot `Z` (colour `c_L`) at `(x_0,1)`, on
the column of the pair, north of it. The pair marches South along the column; it laps
the column and meets `Z` head-on when the leader `L` is at `(x_0,2)` and the trailer `T`
at `(x_0,3)`. At that meeting `Z`, which is still of colour `c_L`, sees `L` (also
`c_L`) to the North: the same-colour view, so the rule "`Idle` and change the colour"
applies and `Z` becomes `c_T`. The leader `L` has the trailer to the North and `Z` to
the South, so its along-line moves are illegal (a swap and a collision) and it must move
perpendicularly; the trailer `T` moves South into `L`'s vacated node. The new pair
`(T,L)` therefore marches East or West along the row `y = 2`, and `Z` is frozen at
`(x_0,1)`, one row South of the new sweep line.

*Cycle 2.* The pair laps the row `y = 2` until the leader is at `(x_0,2)`, the foot of
`Z`'s perpendicular: a side meeting, this time with `Z` to the South. The only legal
outcome is the leader's retreat to the North, so `L` goes to `(x_0,3)`, `T` moves East
into `(x_0,2)`, and `Z` (still `c_L`) sees `L` (`c_L`) to the North, so it changes colour
to `c_T` once more. In the next round `L` retreats again, to `(x_0,4)`, and the trailer
`T` moves North into `L`'s vacated node `(x_0,3)`: the new pair `(T,L)` marches North
along the column, with `Z` at `(x_0,1)`, two rows behind the trailer. The pair laps the
column and meets `Z` head-on when the leader `L` is at `(x_0,0)` and the trailer `T` at
`(x_0,-1)`.

*And there the pattern dies.* At that head-on meeting `L` (colour `c_L`) has the
trailer `T` (`c_T`) to the South and `Z` -- which is now of colour `c_T` -- to the North.
The trailer's rule for the view "own colour, one neighbour of the other colour" is
"towards", so `Z` moves South into `L`'s vacated node `(x_0,0)`. But the trailer `T` is
also moving North into `(x_0,0)`. The two robots land on the same node: a collision, and
the algorithm is incorrect. (If the same-colour rule were "`Idle`" without a colour
change, `Z` would still be of colour `c_L` at the head-on meeting, it would see `L`
(`c_L`) to the South, the same-colour rule would make it change colour and stay, and the
pattern would survive one more cycle; but then Theorem 4, Part 3 shows that the
"`Idle` without a colour change" branch of the same-colour rule is already fatal in the
*first* cycle, at the next side meeting. So no reading of the same-colour rule gives a
surviving pattern here.)

Hence an execution that follows STP2 is not a PTE execution: either the algorithm
collides in the second cycle, or the same-colour rule was already fatal in the first.
In particular STP2 is obstructed for **every** `C, R >= 6`, and not only for even `R`.
∎

(Correction: the original version of this proof claimed that the sweep lines of STP2 are
`y ≡ 0 (mod 2)` and that the pattern repeats, so that the visited set is a union of
`R/2` rows and one column. The claimed repetition is false: the second cycle has a
collision, as the trace above shows. The original proof also asserted that `3 | R`
implies `R` is even, which is false (`R = 9` is a multiple of 3 and odd), so the
obstruction as stated did not cover, for instance, the `9 x 9` torus. The corrected
argument obstructs STP2 for all `C, R >= 6`, which is stronger and does cover every
torus of the theorem.)

### 6.2 Why the factor 3 is 3 (and not 1, and not 4)

The geometry of Theorem 4 gives the following *exact* accounting, and it is worth
recording because it is the heart of the matter.

* The lone robot `Z` sits one row North of the sweep line, and the sweep line is
  `y = 0`.
* At the side meeting the leader retreats **two** rows South: it moves once at the side
  meeting (away from `Z`) and once more in the next round, because the rule "one
  neighbour of the other colour ⇒ away" applies again (the trailer `T` is now its
  neighbour). It lands at `y = -2`.
* In STP3 the new pair `(T,Z)` marches North; it laps the column and meets the old
  leader when the leader `Z` of the new pair stands at `y = -3`, i.e. **one** row South
  of the lone robot.
* That meeting is a head-on meeting; the pair turns, and the new sweep line is the row
  of the leader at that moment, i.e. `y = -3`.

So the sweep line drops by `2 + 1 = 3`. The "2" is the leader's retreat, forced by the
rule "the leader always moves away from the trailer"; the "1" is the fact that the
head-on meeting happens one row before the lone robot. Both are forced (Theorems 3 and
4), so the spacing 3 is not an accident of Algorithm B.

The spacing is never 1: the leader's retreat is at least 1 and the head-on meeting
happens at least 1 row beyond the lone robot, so consecutive sweep lines differ by at
least 2. The two surviving patterns have spacings 3 and 2, and both give a proper
subset of the torus as soon as `R` is a multiple of 3 (respectively of 2).

### 6.3 The patterns are not artefacts: Algorithm B is an instance

Algorithm B of the round-2 report has exactly the rule table that the analysis above
forces. Writing a rule as "own colour; occupied neighbours; action", with the
neighbour list in the order `E,N,W,S`:

| own | neighbours | action |
|---|---|---|
| 1 | one `2` | step towards it |
| 1 | a `1` and a `2` at a right angle | step towards the `2` |
| 1 | a `1` and a `2` opposite | idle |
| 1 | one `1` | idle, become `2` |
| 2 | none | idle |
| 2 | one `1` | step away from it |
| 2 | one `2` | idle, become `1` |
| 2 | a `1` and a `2` at a right angle | step away from the `2` |
| 2 | a `1` and a `2` opposite | step sideways (ambiguous) |

This is the table stored in `search/torus/algB.preset` (9 rules, `own E N W S move
colour` per line). The correspondence with the analysis is exact:

* "own `1`, one `2`" = the trailer's rule "towards" (Theorem 2, Part 2);
* "own `2`, one `1`" = the leader's rule "away";
* "own `1`, one `1`" = "idle, become `2`" and "own `2`, one `2`" = "idle, become `1`":
  the *same-colour* rule of Theorem 4, Part 3, in both directions (the lone robot must
  change colour at the side meeting, and the lone robot must change colour back after
  the head-on meeting);
* "own `2`, none" = "idle": the frozen lone robot (Theorem 2, Part 4);
* "own `1`, a `1` and a `2` opposite" = "idle": the trailer's rule in the second round
  of the side meeting (Theorem 4, Part 3);
* "own `2`, a `1` and a `2` at a right angle" = "step away from the `2`": the leader's
  retreat at the side meeting (Theorem 4, Part 2);
* "own `2`, a `1` and a `2` opposite" = "step sideways": the leader's turn at the
  head-on meeting (Theorem 3, (C5)).

Note that the rule "own `1`, a `1` and a `2` opposite" (idle) is used in the second
round of the side meeting, where the trailer sees the old leader (colour 2) to the
South and the recoloured lone robot (colour 1) to the North: two *opposite* neighbours
of *different* colours, so by Lemma 1 the along-line moves are forced and the
perpendicular ones are the adversary's; the rule must be "idle" (a perpendicular rule
would let the adversary break the pattern, Theorem 4, Part 3).

**Sanity check (not a proof).** I simulated this table with the existing engine
(`search/torus/search.py`, whose semantics I re-derived above and checked against the
source) on the `6 x 9` torus, from the initial configuration `(0,0):1, (0,1):2,
(0,2):2`, following one fixed adversary choice per round. The observed behaviour
matches the hand analysis of Theorem 4 and Definition 6.1 exactly:

```
t=0    (0,0):1 (0,1):2 (0,2):2          the line 1,2,2 (the initial configuration)
t=1    (0,1):1 (1,1):2 (0,2):1          the pair forms: the trailer (1) moves to (0,1),
                                        the leader (2) steps sideways (rule 9) to (1,1),
                                        the lone (2) recolours to 1 (rule 7)
t=2    (1,1):1 (2,1):2 (0,2):2          the sweep begins: the pair marches East along
                                        row 1, the lone (2 again, rule 4) stays at (0,2)
...
t=6    (0,1):2 (0,2):2 (5,1):1          the leader has reached the foot (0,1) of the
                                        perpendicular from the lone robot at (0,2)
t=7    (0,0):2 (0,1):1 (0,2):1          side meeting, round 1: L retreats South, T moves
                                        East, Z recolours 2 -> 1
t=8    (0,1):1 (0,2):2 (0,8):2          side meeting, round 2: L retreats South again,
                                        T stays, Z recolours 1 -> 2
t=9    (0,2):1 (0,3):2 (0,8):2          transverse phase: the new pair (T,Z) marches
                                        North along the column 0, L stays at (0,8)
...
t=13   (0,6):1 (0,7):2 (0,8):2          the new leader Z is at (0,7), one row South of
                                        the lone robot L at (0,8): the head-on meeting
t=14   (0,7):1 (0,8):1 (5,7):2         head-on meeting: the pair turns (West), L
                                        recolours 2 -> 1
t=15   (0,8):2 (4,7):2 (5,7):1         L recolours 1 -> 2, the pair marches West along
                                        the new sweep line, row 7
```

The sweep lines are `1, 7, 4, 1, ...` (i.e. `1 - 3i mod 9`), the transverse marches are
in the column `0`, and the visited set is contained in
`{rows ≡ 1 (mod 3)} ∪ {column 0}` — a proper subset of the `6 x 9` torus, exactly as
Theorem 5 predicts. This is a check of the *hand analysis*, not evidence for a
theorem: the argument of Theorem 5 is the argument, not the simulation.

### 6.4 The visited set of the standard patterns

Summarising: in STP3 the visited set is

> `{ (x,y) : y ≡ a (mod 3) } ∪ { (x_0, y) : y in Z_R }`,

for one `a` and one column `x_0`; in STP2 it is the same with `a` modulo 2. If
`3 | R` the first has `R/3` rows and the second `R/2` rows, plus one column; if
`3 | C` the transposed patterns have `C/3` (resp. `C/2`) columns and one row. On a
torus with `3 | C` and `3 | R` both obstructions apply simultaneously, and the visited
set is a small fraction of the torus. This is the structural content of the conjecture
of the round-2 report ("two colours suffice on a `C x R` torus iff `3` does not divide
both `C` and `R`"): the pattern that two colours can realise advances by only two or
three nodes per cycle, so it can never sweep all the lines.

---

## 7. What is still missing: the reduction to the standard patterns

> **Update (20 October 2026).** A second round has worked on the items below. Item (O1) is
> closed by `proof/torus-two-colours-cluster.md`; items (O2), (O3a) and (O4) by
> `proof/torus-two-colours-meetings.md` and `proof/torus-two-colours-branches.md`; item
> (O3b) partly by `proof/torus-two-colours-colours.md`; item (O5) by the classification of
> the configurations. The map of what is now proved and what is still missing is
> `proof/torus-two-colours-status.md`. The text below is left as it was written, because it
> states the problems as they were posed; the status document says which of them survive.

Theorem 5 proves Statement S for every algorithm that admits a standard travelling
execution. To obtain Statement S for **all** algorithms one has to show that a correct
algorithm is *forced* into one of those patterns. Theorems 1–4 give most of that
reduction; the following steps are still open. I list them precisely, because they are
the natural next work.

**(O1) Entering the pattern.** An execution may start in a configuration that is *not* a
travelling configuration: an `L`-shaped cluster (three cells in a right angle) or an
`I`-shaped cluster (three cells in a line), possibly with the third robot at distance 2
from a pair (a "pair + a robot that is not adjacent but not on the line" — excluded by
Theorem 2, Part 4 unless the robot is on the line or next to it). One must show that
either such a configuration is fatal, or that the execution reaches a travelling
configuration in finitely many rounds. Concretely: analyse the `L`- and `I`-shaped
clusters, using Lemma 1 to determine which moves are forced and which the adversary
controls.

**(O2) The exhaustive list of meeting outcomes.** Theorem 4 analyses the side meeting
in the configuration in which the lone robot is *frozen at perpendicular distance 1*.
Two sub-cases were closed (the retreat, and the "clean turn" in which the leader moves
*towards* the lone robot and the three robots end up marching in a rigid line), and the
remaining outcomes were shown to produce either an all-isolated configuration, a
same-colour pair with an isolated third robot, or a bounded 2x2 block. What is still
missing is:

> *Claim O2.* In a correct algorithm, every meeting is a side meeting or a head-on
> meeting of the type analysed in Theorem 4, and every other outcome is fatal.

A complete proof requires checking, for each of the finitely many views that can occur
in a cluster configuration, the four (or two) global moves against the rules that the
other phases force. This is a *finite* case analysis, but it is a case analysis on the
rule table, not on configurations, and it is the main missing ingredient.

**(O3) The colours of the lone robot at every meeting.** Theorem 4, Part 1 shows that at
a side meeting the lone robot must have the leader's colour. Since robots may recolour
at any time, one must show that the *only* recolourings compatible with survival are
the forced ones of Theorem 4, Part 3 (the lone robot flips its colour twice during a
side meeting, and once during a head-on meeting). Otherwise a recolouring could make a
future meeting ambiguous (Lemma 1, case 2 perpendicular with equal colours) and hand
the adversary the choice between a fatal and a non-fatal option.

Concretely, two branches are still open.

* **(O3a) The same-colour rule is not "`Idle`".** If the rule for the view "own
  colour `c`, one neighbour of colour `c`" prescribes "away" (rather than "`Idle` and
  change the colour"), then at the second round of the side meeting the lone robot
  leaves the line upwards, and — if the trailer also moves South — one obtains a pair
  marching along the column with the lone robot *on their line*, three rows behind the
  trailer (the configuration analysed in Theorem 4, Part 3, last bullet). One must then
  show that this pattern also has sweep-line spacing `>= 2` (its spacing appears to be
  3) and that its colour bookkeeping is consistent. If the same-colour rule is "towards"
  or perpendicular, the configuration is fatal (Theorem 4, Part 3), so only the "away"
  branch matters.
* **(O3b) The colour changes attached to the *other* rules.** Every rule may prescribe
  a colour change, and Theorem 4 only pins down the one attached to the same-colour
  rule. A careful statement must show that no other colour change is compatible with
  survival, since each of them is a potential way of making a later meeting ambiguous.

**(O4) The direction of the turns.** Theorem 3 shows the pair must turn at every
meeting, and the *adversary* chooses the side of the turn (the head-on meeting's
perpendicular move is ambiguous, Lemma 1, case 2 opposite/different colours). In the
standard patterns this is harmless, because both choices lead to the same spacing. One
must check that the same is true in the other admissible patterns (the outcomes of
(O2)): the spacing must remain `>= 2` and must not become 1. If some admissible pattern
had spacing 1, the argument would break, and the failure of the argument would be
genuine.

**(O5) The initial configuration.** By the adjacent-pair lemma of the round-2 report,
it suffices to start from a configuration with an adjacent pair. Theorem 1 then forces
the third robot to be at distance exactly 1 from the pair's line (or on it), and
Theorem 2 forces the pair to have different colours. What is left is to check that the
*first* meeting is of the type analysed in Theorem 4, i.e. that no "pre-meeting"
configuration (e.g. a pair with the lone robot at distance 2 along the line) can occur.

**How far this is from Statement S.** The gap (O1)–(O5) is a finite case analysis on
rule tables, not an open-ended research problem; but it is *not* a proof, and I do not
claim it. My honest assessment is that the analysis above has isolated the mechanism
("the two colours force a rigid pair plus a frozen landmark, and the geometry of the
role rotation forces the pattern to advance by two or three nodes per cycle") and that
the remaining work is to show that no other mechanism is available. Note that the
adversary's freedom (Lemma 1) is what closes the alternatives: in each of the branches
above, the adversary has a choice that destroys the pattern, and the algorithm is forced
to take the branch that yields spacing 2 or 3.

---

## 8. Candidate invariants: what does *not* work

It is worth recording the invariants that look plausible and fail, so that the next
person does not spend time on them. Each is refuted by an explicit configuration of
Algorithm B (the rules of Section 6.3), which is a legal algorithm on every torus with
`3 ∤ R`; so any invariant that Algorithm B violates cannot be an obstruction for the
general case.

* **"The three robots always occupy three nodes with pairwise different values of
  `pi(x,y) = (x+y) mod 3`."** False. In Algorithm B's very first round the
  configuration is `(0,1):1, (1,1):2, (0,2):1`, whose `pi`-values are `1, 2, 2`.
  (`pi` is a proper 3-colouring of the torus when `3 | C` and `3 | R`; it is *not* a
  proper colouring otherwise, and the algorithms that work are exactly those for which
  the `pi`-structure is irrelevant.)
* **"The visited set is contained in the union of two classes of `pi`."** False for the
  same reason: along a swept row, `pi(x,y) = (x+y) mod 3` takes all three values as `x`
  varies.
* **"The sum of the three robots' positions is constant modulo 3."** False: in
  Algorithm B, the sum of the positions (as `Z_3 x Z_3` data, valid when `3 | C`,
  `3 | R`) changes from `(0,0)` at `t=0` to `(1,1)` at `t=1` and to `(0,1)` at `t=2`.
  The sum is of course invariant under a translation by a vector of `3 Z x 3 Z`, which
  is exactly the pattern's period — but that is a consequence, not a cause.
* **"The proper 3-colouring `pi` is the right invariant."** The relevant invariant is
  not a colouring of the nodes but a *spacing*: the sweep lines are 3 (or 2) apart, and
  the transverse marches use one single column. The right object is the pair
  (sweep-line index modulo 3, column index), not a node colouring.

The **9-fold cover** mentioned in the brief is worth a remark. When `3 | C` and
`3 | R`, the map `psi(x,y) = (x mod C/3, y mod R/3)` is a 9-fold covering of the
torus `Z_{C/3} x Z_{R/3}`. If the three robots' positions always project to *distinct*
nodes of the quotient, then the projection of the execution is a legal execution of the
same rule table on the quotient torus: the local views are isomorphic (the projection
is injective on the 5-cell neighbourhood as soon as `C/3, R/3 >= 3`), and the adversary's
frames are respected. This is a genuine structural observation, and it explains why the
quotient torus is the right object to look at. But it does **not** by itself yield
Statement S, for two reasons. (i) The projection may fail to be injective: two robots
can be at nodes differing by a multiple of `C/3` (resp. `R/3`), and then the projected
configuration is illegal on the quotient, so the "descent" has a gap — the brief
anticipated exactly this. (ii) Even a clean descent is not a contradiction: a pattern
that lives on the quotient can still cover the whole of `T` by winding (this is
precisely what Algorithm B does when `3 ∤ R`: it descends to the quotient and the
sweeps miss only the rows in a single class). What is needed is the extra input from
Theorem 4, namely that the sweep lines advance by only two or three nodes per cycle.

---

## 9. Confidence

* **Model, Lemma 1 (view classification), Lemma 2 (equivariance):** high confidence
  (> 95%). The classification is a direct computation in `D_4` and every entry of the
  table was checked by hand; it is also consistent with the behaviour of the existing
  engine (e.g. the ambiguity of the "opposite, different colours" view, used in
  Algorithm B's rule 9, and the forcedness of the "perpendicular, different colours"
  view).
* **Theorems 1–4 (the structural lemmas):** high confidence for the statements as
  proved (each is a self-contained argument using only Lemma 1 and the definition of
  the model). Confidence ~85% that they are *correct as stated*; the place where I had
  to make the most delicate choices is the branch analysis inside Theorem 4, Part 2
  (the "L-shape" outcome, whose sub-cases end in a bounded 2x2 block that the adversary
  can repeat), and I would re-check that one first. The delicate point in Theorem 4,
  Part 3 is the branch in which the rule for the same-colour view is "away" rather than
  "`Idle`": that branch is *not* closed here (it is listed as (O3a)), so Theorem 4,
  Parts 3 and 4 are to be read as "in the branch that leads to a travelling pattern".
  Theorem 1 is stated for
  `C, R >= 5`; the `C = 4` / `R = 4` cases are not treated in detail (they are
  irrelevant for Statement S, which forces `C, R >= 6`).
* **Theorem 5 (the standard patterns are obstructed):** high confidence (~90%). It is a
  direct geometric computation once the pattern is fixed, and the pattern is the one
  forced by Theorems 3 and 4. The main risk is that the pattern as defined in
  Definitions 6.1 and 6.2 is not exactly the one that the rules force (e.g. a detail of
  the recolouring schedule); the simulation of Section 6.3 matches the definition, which
  is reassuring but is not a proof.
* **Statement S in full:** **not proved.** The honest summary is: the mechanism is
  identified and the obstruction is proved for the class of algorithms whose executions
  follow one of the two standard travelling patterns — which includes the known
  Algorithm B, and which the structural theorems 1–4 force in all the cases analysed —
  but the exhaustive reduction of arbitrary algorithms to those patterns (items
  (O1)–(O5) of Section 7) is not done. I would not claim more than "the conjecture is
  very likely true, and the reason is now visible: two colours can only make the
  pattern advance by two or three nodes per cycle, so it can never sweep all the lines
  of a torus whose sides are multiples of 3".
* **Literature:** the table of Section 2 is inherited from the round-2 report (which
  performed a delegated search) plus my own reading of the Darwich et al. PDF; I could
  **not** repeat the search in this session (the web-search tool was unavailable), and
  the arXiv API queries I ran returned nothing relevant. The claim "open in the
  literature" therefore rests on the round-2 report, with ~85% confidence.
