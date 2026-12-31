# Referee report on `proof/torus-two-colours-meetings.md`

Subject: the exhaustive list of the cluster configurations and of the moves the
adversary can force in them; the branch in which the same-colour rule is
"away"; and the spacing of the surviving pattern (items (O2), (O3a), (O4) of
`proof/torus-two-colours-structural.md`).

Referee: independent agent, 20 October 2026. Report checked:
`proof/torus-two-colours-meetings.md` (about 1,000 lines).

**Dependencies read first (as instructed):** `proof/torus-two-colours-structural.md`
(the model, Lemma 1 and (C1)-(C5), Theorems 1-5, with its four "Correction"
notes), `proof/torus-two-colours-structural-review.md` (the standard of care
and the kinds of error found there), `proof/torus-two-colours-cluster.md`
(Lemmas 3.1-3.4, 5.1-5.6, Section 6), `proof/torus-two-colours-status.md`
(the map of the chain).

**No computer search was used.** One small script
(`/private/var/folders/.../opencode/referee_meetings.py`, about 200 lines, a few
seconds on one core) re-does the *arithmetic* of four hand-written items: the
16 cells of the "corner moves East" table of Theorem 5.2, the positions and
distances of the perpendicular cell of Lemma 5.3, the collision of Lemma A, and
two full cycles of the standard chain with the colours tracked. **No output of
it is a step of any proof**; every claim below is argued by hand and the
script only confirms the hand arithmetic. Section 5 lists what was run and
what came out.

---

## 1. Overall verdict

| item | verdict | reason |
|---|---|---|
| The model, and Lemma 2.2 (the seven view types) | **VERIFIED** | I recomputed the six stabilisers and the direction-orbits in `D_4`; all entries are right. |
| Observation 2.3 (the bits of `sigma` and `rho`) | **CORRECTION NEEDED** | the conclusion is right but the citation ignores the caveat of Lemma 3.4 of the cluster report. |
| Lemma 3.2 (the four shapes) | **CORRECTION NEEDED** | the *statement* is false as written (it needs "reachable in an execution of a correct algorithm"); the content is right. |
| Lemmas 4.1, 4.2 | **VERIFIED** | both short arguments check out. |
| Lemma 4.3 | **CORRECTION NEEDED** | the `Idle` case ignores the third robot, which may move; the conclusion survives. |
| Theorem 5.1 (the `L` shape, arms of the same colour) | **VERIFIED** | I recomputed all nine cells (positions, collisions, distances, outcomes); all correct. |
| Theorem 5.2, case (1) (the corner moves West) | **NOT VERIFIED** | the move of the second arm (`tau(gamma)`) is never analysed, and at least one of the missing branches is a legal continuation. |
| Theorem 5.2, case (2) (the corner moves North) | **VERIFIED** | all four cells correct; the "exception" stated in the theorem is spurious (see 2.6.2). |
| Theorem 5.2, case (3) (the corner moves East), the 16-cell table | **CORRECTION NEEDED** | four cells are mis-described, two distance computations are wrong, one cell assumes rigidity without checking `sigma(gamma)`, one cell mis-references Theorem 6.1. |
| Theorem 5.2, case (4) and Lemma 5.3 | **CORRECTION NEEDED** | the perpendicular cell is **false** (the two robots are adjacent, not isolated); the `Idle` cell ignores `tau(gamma)`. |
| Corollary 5.4 (the unique outcome of a side meeting) | **VERIFIED** | in the standard setting the analysis reduces to cells that I checked (swap / collision / "pair continues straight"). |
| Theorem 6.1 (the `I` shape with two robots of the same colour) | **VERIFIED** | every cell recomputed; two coordinates in one cell are wrong, the conclusion holds. |
| Theorem 6.2 (the head-on meeting) | **CORRECTION NEEDED** | the two arms' colours are swapped in points 4 and 5; the conclusion survives. |
| Theorem 7.1, round 1 and round 2 (the two tables) | **VERIFIED** | all cells recomputed, including the collisions, the swaps and the distances. |
| Theorem 7.1, the sub-case "the colour does not change", the cell "South" | **CORRECTION NEEDED** | the views are miscomputed; the cell is superfluous (the adversary takes East/West), so the conclusion survives. |
| Theorem 7.2 (item (O3a): the branch "the same-colour rule is *away*") | **CORRECTION NEEDED** | the conclusion is right (and the branch dies even faster than the report says), but the analysis of the head-on meeting uses views that cannot occur. |
| Theorem 8.1 (the only surviving pattern) | **VERIFIED** | I re-derived the geometry of the standard chain from the side meeting; it is right. |
| Theorem 8.2 (the spacing is 3, for both turn directions) | **VERIFIED** | I traced **two full cycles** with the colours; the sweep lines are 3 apart and every transverse march is in one column, for either side of the turn. |
| Remark 8.3 (the spacing is never 1 or 2) | **VERIFIED** | the two ingredients are each at least 1 and exactly 3 in the surviving pattern. |
| Section 10 (the open items) | **VERIFIED** as an honest list | but item 1 (the staircase) is a genuine hole, and item 3 (the `I` shape with the ends of *different* colours) is already closed by Lemma 5.5 of the cluster report. |
| Statement S | **not claimed by the report** | correct: the report does not claim it. |

**Overall.** The part of the report that the rest of the chain uses - the
standard chain (Corollary 5.4, the two tables of Theorem 7.1, Theorems 8.1 and
8.2) - is sound; I checked it line by line and traced the pattern for two
cycles with the colours, which is exactly the test that killed the spacing-2
pattern in the main report. The part of the report that claims to be
*exhaustive* (Theorem 5.2, the general `L` shape) is **not** established as
written: in the two cases in which the corner's move leaves the arms' roles
asymmetric, the report analyses the rule `sigma` of one arm and forgets the
rule `tau` of the other, and the missing branches include legal continuations.
Several individual cells also contain wrong intermediate claims (distances,
colours, labels). In all of those cases the *conclusion* the report draws is
either right or stronger, so the damage is to the presentation and to the
"exhaustive" claim, not (yet) to the chain.

Confidence that the standard chain and the spacing-3 result are correct as
used: **85%**. Confidence that Theorem 5.2 is correct as stated: **55%**.

---

## 2. Detailed findings

Throughout, `C, R >= 6`; the distances are Manhattan distances on the torus;
"the corner" is the robot of the `L` shape with two neighbours.

### 2.1 Lemma 2.2 (the view types) - VERIFIED

I recomputed the stabilisers of the six view shapes in `D_4` (with `s_0` the
reflection in the `E-W` axis, `s_2` the reflection in the diagonal `E-N`):

* one neighbour at `E`: `Stab = {1, s_0}`, orbits `{E}, {W}, {N,S}` - right;
* two opposite, different colours: `Stab = {1, s_0}` (the elements that
  interchange `E` and `W` do not preserve the colours), orbits `{E}, {W},
  {N,S}` - right;
* two opposite, equal colours: the Klein four-group, one orbit - right;
* two perpendicular, different colours: `Stab = {1}` (the diagonal reflection
  `s_2` interchanges the two neighbours, whose colours differ) - **the move is
  forced** - right;
* two perpendicular, equal colours: `Stab = {1, s_2}`, orbits `{E,N}, {W,S}` -
  right;
* no neighbour: `Stab = {1}`, one orbit - right.

Adding `Idle` is harmless (`Idle` is fixed by the group). The report's use of
"forced" is correct: it is used for "the orbit is a singleton" (case 2
perpendicular with different colours) and, in the `V2o-diff` case, for "the
orbit is `{d}, {-d}` or the perpendicular pair", which the report states
correctly each time it is used.

### 2.2 Observation 2.3 - CORRECTION NEEDED

The conclusion (the rules `sigma` and `rho` carry no colour change) is right
and is re-proved, better, by Lemma G of the colours report. But the proof
cites "Theorem 2, Part 1, of the structural report" for the fatality of the
resulting same-coloured pair, and that theorem has the caveat that the cluster
report records in its Lemma 3.4: the conclusion needs the rule for the
same-colour view **not** to be "`Idle` and change the colour". With the caveat
removed (Lemma B of the colours report) the conclusion stands, but the caveat
must be mentioned. The same applies to Lemma 4.3 of this report (see 2.4).

### 2.3 Lemma 3.2 (the four shapes) - CORRECTION NEEDED (statement)

The *statement* is false as written:

> Let `C, R >= 6` and let `sigma` be a configuration of three robots in which
> some two robots are adjacent. Then `sigma` is of exactly one of the
> following four types.

A configuration consisting of an adjacent pair and a third robot at
perpendicular distance `2` from the pair's line is a perfectly legal
configuration of three robots, and it is none of the four types. The *proof*
is correct, but it uses Theorem 2, Part 4 of the structural report, which is a
statement about **correct** algorithms ("`Z` lies on the line of the pair or at
distance exactly 1 from it"), so the lemma must be restricted. Suggested
statement:

> Let `A` be a correct algorithm and let `sigma` be a configuration reached in
> an execution of `A` in which some two robots are adjacent. Then `sigma` is of
> exactly one of the four types.

(The same restriction is inherited by Observation 2.3, which refers to "a `P`
configuration, Lemma 3.2 below", and by Theorem 5.2's use of the classification.)

Two further small points on Lemma 3.2:

* the table of views is right (`P-line`/`P-off`: the pair sees one neighbour,
  the lone robot none; `I`: the middle sees two opposite neighbours; `L`: the
  corner sees two perpendicular ones);
* the proof of the impossibility of a triangle is right for `C, R >= 4`, and
  hence for `C, R >= 6`.

**Terminology.** The report calls all four shapes "cluster configurations",
whereas the cluster report uses "cluster" for a *path* of three robots (its
types S1/S3/B1/B3) and calls the `P` shapes "travelling configurations".
Please align the two files, since the chain of Section 3 of the status document
uses both words.

### 2.4 Lemmas 4.1, 4.2, 4.3

* **Lemma 4.1 (the confined lone robot) - VERIFIED.** The pair marches along
  its own line at speed 1 in a fixed direction (Theorem 2, Part 3), and the
  adversary can move `Z` in the *same* direction parallel to the line in every
  round, so `Z` keeps its row and its distance along the line; the visited set
  is contained in the line of the pair together with one row. Correct, and the
  direction can be fixed once and for all because the pair's direction is
  fixed by the colours.
* **Lemma 4.2 (line confinement) - VERIFIED.** Immediate.
* **Lemma 4.3 (a same-coloured pair is fatal) - CORRECTION NEEDED.** The
  `Idle` case says "nothing ever moves and the visited set is three nodes".
  That is false: the third robot `Z` is *isolated* (not adjacent to either
  member of the pair), so its view is `V0` and the rule `pi(c_Z)` may prescribe
  a move. The fix is the one of the cluster report's Lemma 3.3(a): if
  `pi(c_Z)` prescribes a move, the adversary moves `Z` East in every round, so
  `Z` keeps its row and stays at distance `>= 2` from the (immobile) pair; if
  it prescribes `Idle`, `Z` is frozen. The visited set is then contained in
  the two nodes of the pair together with one row, a proper subset of `T`. The
  conclusion (fatal) is unchanged. The same fix is needed wherever the report
  uses "nothing ever moves" for a configuration with an isolated third robot
  (Theorem 6.1, case `mu = alpha`, `tau(alpha) = Idle`, is fine, because
  there all three are adjacent).

### 2.5 Theorem 5.1 (the `L` shape, the arms of the same colour) - VERIFIED

Setting: the corner `C` at `(0,0)` (colour `gamma`), the arms `A` at `(-1,0)`
and `B` at `(0,1)` (both of colour `alpha != gamma`). Then `A` and `B` both
apply `sigma(alpha)` and the corner applies `rho'(gamma)` (two perpendicular
neighbours of the *same* colour). I recomputed every cell:

* `sigma(alpha) = towards`: both arms move into `(0,0)` - **collision**.
  Correct.
* `sigma(alpha) = Idle`:
  * `rho'(gamma) = Idle`: nothing moves - correct;
  * `rho'(gamma) = towards one of the arms`: the corner lands on the (immobile)
    arm - **collision** - correct;
  * `rho'(gamma) = away from both`: the corner goes to `(1,0)` or `(0,-1)`;
    the three pairwise distances are `2, 2, 2` in both cases - **all-isolated**
    - correct.
* `sigma(alpha) = away`: the arms go to `(-2,0)` and `(0,2)`.
  * `rho'(gamma) = Idle`: distances `2, 2, 4` - all-isolated - correct;
  * `rho'(gamma) = away from both`: distances `3, 3, 4` - all-isolated -
    correct;
  * `rho'(gamma) = towards one of the arms`: the adversary moves the corner
    West, to `(-1,0)`; the configuration is `A(-2,0)`, `C(-1,0)` (adjacent,
    different colours), `B(0,2)` (isolated, distances `3` and `4`,
    perpendicular distance `2` from the row). The four sub-cases are then
    correct: `sigma(gamma) = towards` makes the pair `{A,C}` march West
    rigidly and Lemma 4.1 applies; `sigma(gamma) = away` separates them
    (distances `3, 2, 5`); `sigma(gamma) = perpendicular` gives distances
    `3, 2, 5` or `3, 3, 4`; `sigma(gamma) = Idle` gives `2, 2, 5`. All
    all-isolated. Correct.
* `sigma(alpha) = perpendicular`: the adversary takes `A -> (-1,-1)` and
  `B -> (1,1)`; the distances are `2, 2, 4` - all-isolated. Correct, and the
  two choices are indeed independent (each arm's perpendicular orbit is its own
  two directions).

Theorem 5.1 is correct as it stands.

### 2.6 Theorem 5.2 (the `L` shape, the arms of different colours)

Notation as in the report: `gamma = beta` (the corner shares its colour with
the North arm `B`), `alpha != gamma` (the West arm `A`). Then the corner
applies `rho(gamma)` (its view is `V2p-diff`: **forced**), `A` applies
`sigma(alpha)` and `B` applies `tau(gamma)`. That part is right.

#### 2.6.1 Case (1): the corner moves West - NOT VERIFIED (a gap)

The report analyses `sigma(alpha)` (three cells) and, in the `sigma(alpha) =
away` cell, `sigma(gamma)` (four cells), but **it never analyses
`tau(gamma)`**, i.e. the move of the arm `B` in the round in which the corner
moves West. The report silently assumes `tau(gamma) = Idle` (that `B` stays at
`(0,1)`); the other three readings are not considered.

This matters, because one of the missing branches is a legal continuation:

* `tau(gamma) = towards`: `B` moves South into `(0,0)`, the corner's vacated
  node. The configuration after the round is the straight cluster
  `A(-2,0)` [alpha], `C(-1,0)` [gamma], `B(0,0)` [gamma]. Its two **ends**
  have *different* colours, so Theorem 6.1 of this report (which assumes the
  ends have the same colour) does **not** apply. The state is the "S2" straight
  cluster of the cluster report (Lemma 5.5), whose outcome is "fatal or a
  travelling configuration", not "fatal".
* `tau(gamma) = perpendicular`: `B` moves West to `(-1,1)` (or East to
  `(1,1)`). In the first case the configuration is again an `L` shape of the
  present type (the corner `C`, the arms `A` of colour alpha and `B` of colour
  gamma): a legal continuation of the type the report leaves open in item 3 of
  Section 10. In the second case the pair `{A,C}` is in the row `y = 0` with
  `B` isolated at perpendicular distance `1` - a `P-off` configuration whose
  pair is *not* rigid (`sigma(alpha) = perpendicular`), i.e. the staircase,
  also open.
* `tau(gamma) = away`: `B` moves North to `(0,2)`; then the pair `{A,C}` is
  rigid iff `sigma(gamma) = towards`, and in the other readings the
  configuration is all-isolated. So this reading is fatal, but again only
  after checking `sigma(gamma)`.

**Correction.** Add the missing rows, or state explicitly that the four
`sigma(gamma)` rows are meant "assuming `tau(gamma) = Idle`" and treat the
other three readings separately, the first of them by a reference to Lemma 5.5
of the cluster report.

Two further corrections inside case (1):

* the `sigma(gamma) = away` row: "the two separate: **all-isolated**" is
  wrong. `C` moves East into `(0,0)`, `A` moves West into `(-3,0)`, and the
  frozen `B` is at `(0,1)`; so `C` and `B` are **adjacent and of the same
  colour `gamma`**, with `A` isolated (distances `3` and `4`): the fatal
  same-coloured pair of Lemma 4.3, not the all-isolated configuration of
  Theorem 1;
* the `sigma(gamma) = perpendicular` row: the report should say that the
  *adversary* chooses the side. If `C` goes North to `(-1,1)` it becomes
  adjacent to `B` (the same-coloured pair `{C,B}`, fatal); if it goes South to
  `(-1,-1)` the configuration is all-isolated. Both are fatal, but only the
  second is "all-isolated", and the report's text gives the impression that
  both are;
* the `sigma(gamma) = Idle` row: the distances are misprinted. `A`'s rule is
  `sigma(alpha) = away`, so `A` moves to `(-3,0)`; the distances are then
  `2` (`A`-`C`), `2` (`C`-`B`) and `4` (`A`-`B`), not "3 from `C` and 4 from
  `A`". The conclusion (all-isolated) is right;
* the `sigma(alpha) = perpendicular` row: the parenthetical "(A and B both have
  colour alpha)" is **wrong** - `B` has colour `beta = gamma != alpha`. The
  configuration after the round is `A(-1,1)` [alpha], `C(-1,0)` [gamma],
  `B(0,1)` [gamma]; the adjacency path is `C - A - B`, so the **corner is `A`**
  and the two **arms are `C` and `B`, both of colour `gamma`**. Theorem 5.1
  does apply (the arms have the same colour), so the conclusion survives, but
  the sentence has to be rewritten. (And once again `tau(gamma)` is missing:
  with `tau(gamma) = towards`, `B` moves to `(0,0)` and the resulting `L`
  shape has arms of *different* colours, so Theorem 5.1 does not apply.)

#### 2.6.2 Case (2): the corner moves North - VERIFIED (with a note on the statement)

The four cells are correct: `tau(gamma) = towards` is a **swap** (the corner
into `(0,1)`, `B` into `(0,0)`); `tau(gamma) = Idle` is a **collision**;
`tau(gamma) = away` gives the same-coloured adjacent pair `{C,B}` with `A`
isolated (distances `2` and `3`) - fatal by Lemma 4.3; `tau(gamma) =
perpendicular` with the adversary choosing `B -> (1,1)` gives the same-coloured
pair `{C,B}` with `A` isolated (distances `2` and `3`) - fatal.

The theorem's statement, however, lists an exception:

> 2. if the corner moves **North**, the configuration is fatal, except for the
>    single reading `tau(gamma) = perpendicular` chosen by the adversary
>    towards the West, which produces again an `L` shape of the present type.

This exception is spurious: in an impossibility proof the adversary chooses,
and the other side (`B -> (1,1)`) is fatal. The perpendicular reading is
fatal too, and the statement should simply say "fatal", with a remark that the
adversary's other choice happens to continue the analysis.

#### 2.6.3 Case (3): the corner moves East - CORRECTION NEEDED (the 16-cell table)

I recomputed all sixteen cells (the script of Section 5 confirms the
arithmetic). The table is right in its *structure*; the following corrections
are needed:

* `(towards, away)`: "fatal by Lemma 4.1 (the pair is rigid)" is not
  justified as it stands. The configuration is `A(0,0)`, `C(1,0)`, `B(0,2)`:
  the pair `{A,C}` is adjacent and differently coloured and `B` is isolated at
  perpendicular distance `2` - a `P-off` configuration - but the pair is rigid
  only if `sigma(gamma) = towards` (and for `sigma(gamma) = perpendicular` the
  pair is *not* rigid: the staircase, which is open). The correct entry is
  "reduces to a `P-off` configuration", which is what item 3 of the theorem
  allows;
* `(away, towards)` and `(perp, towards)`: the pair `{B,C}` is a **same-colour**
  pair (both of colour `gamma`) with the lone robot `A` isolated (distances
  `2` and `3`, or `2` and `3`). The report describes them as `P`
  configurations "to be analysed further"; they are in fact fatal by
  Lemma 4.3 (or by Lemma B of the colours report), which is stronger than what
  the report claims;
* `(away, perpendicular)`: the distances are `2, 3, 3`, not "3, 3, 4";
* `(away, Idle)`: the distances are `3, 3, 2`, not "2, 2, 4";
* `(Idle, towards)`: the resulting `I` shape is `A(-1,0)` [alpha],
  `B(0,0)` [gamma], `C(1,0)` [gamma]; its two **ends** have *different*
  colours, so the reference "continue (Section 6)" is wrong: Theorem 6.1 of
  this report assumes `alpha = beta` (the ends of the same colour). The
  correct reference is Lemma 5.5 of the cluster report (the straight cluster
  whose corner and one end share their colour);
* `(Idle, perpendicular)`: correct. The pair `{A,B}` is adjacent (different
  colours) with `C` isolated at perpendicular distance `2` from the column, and
  the four readings of `sigma(gamma)` give, respectively: a collision (`A`
  pinned, `B` moves into it), all-isolated, all-isolated, and a frozen
  configuration - all fatal. Verified.

#### 2.6.4 Case (4) and Lemma 5.3 - CORRECTION NEEDED (one false cell)

Lemma 5.3 is the analysis of the *round after* the corner has retreated
South. The report's setting line - "The corner is at `(0,-1)`, `A` at
`(-1,0)`, `B` at `(0,1)`" - is only true in the case `sigma(alpha) = Idle`;
the cases should be phrased as "the moves of the round in which the corner
retreats".

* `sigma(alpha) = towards`: `A -> (0,0)`; then the pair `{A,C}` marches South
  rigidly and `B` is frozen on the column two rows North of the trailer - the
  standard travelling configuration. Correct (the geometry checks out: `C` at
  `(0,-1)` sees `A` at `(0,0)` of the other colour, so `sigma(c_L) = away`
  sends it to `(0,-2)`, and `A` follows into `(0,-1)`).
* `sigma(alpha) = away`: `A -> (-2,0)`; the distances are `3` (`C`-`A`), `2`
  (`C`-`B`) and `3` (`A`-`B`), so the configuration is all-isolated - fatal.
  The report says "4 from `A`"; it is `3`. The conclusion is right.
* `sigma(alpha) = Idle`: `A` stays at `(-1,0)`; the distances are `2, 2, 2` -
  all-isolated - correct **as long as `tau(gamma) = Idle`**. With
  `tau(gamma) = towards`, `B` moves into `(0,0)` and the configuration is an
  `L` shape of the present type (the corner `B` at `(0,0)`, the arms `A` of
  colour alpha at West and `C` of colour gamma at South) - a legal
  continuation, not the all-isolated configuration. The missing reading has to
  be added (it is in fact fatal after one more round: the new corner `B`
  applies `rho(gamma)`, and `C` applies `tau(gamma) = towards` into `B`'s
  node, a swap, or `tau(gamma) = Idle`, a collision).
* `sigma(alpha) = perpendicular`: **the claim is false.** The report says: "the
  adversary chooses `A -> (-1,-1)`; then `A` is at distance 2 from `C` and 3
  from `B`, and `C` is at distance 2 from `B`: **all-isolated**". In fact `A`
  at `(-1,-1)` and the corner `C` at `(0,-1)` are **adjacent** (distance `1`),
  so the configuration is a `P` configuration (the pair `{A,C}` in the row
  `y = -1`, with `B` isolated at perpendicular distance `2`), and the pair is
  *not* rigid (`sigma(alpha) = perpendicular`), i.e. the staircase, which the
  report leaves open (Section 10, item 1). The other side, `A -> (-1,1)`,
  makes `A` adjacent to `B` instead. So the sentence "the configuration is
  fatal unless `sigma(alpha) = towards`" is **not established** for the
  perpendicular reading.

  This does **not** damage Corollary 5.4, because in the standard setting
  `sigma(c_T) = towards` is forced (Theorem 2, Part 2), so the perpendicular
  reading cannot occur there. It does damage item 4 of Theorem 5.2 as a
  statement about arbitrary algorithms.

### 2.7 Corollary 5.4 - VERIFIED

In the standard setting (the corner is the leader, the West arm is the
trailer with `sigma(c_T) = towards`, the North arm is the frozen lone robot
with `tau(c_L) = Idle` + flip), the four possible corner moves reduce to:

* West: the trailer moves into the corner's vacated node and the corner into
  the trailer's node - a **swap** (case (1), `sigma(alpha) = towards`);
* North: the lone robot does not move and the corner lands on it - a
  **collision** (case (2), `tau(gamma) = Idle`);
* East: the pair continues straight, which is fatal by Theorem 3 of the
  structural report (the pair must turn);
* South: the retreat.

So the corollary holds in the standard setting, and the gaps of Theorem 5.2 do
not propagate into it. (The corollary's first bullet - the lone robot must
have the leader's colour - follows from Theorem 5.1, which I verified.)

### 2.8 Theorem 6.1 (the `I` shape with two robots of the same colour) - VERIFIED

I recomputed every cell. All the outcomes (collisions, swaps, all-isolated
configurations) are right. Two presentational points:

* in the case `sigma(alpha) = perpendicular` the report writes "the adversary
  makes the ends diverge (to `(-2,1)` and `(2,-1)`)". A perpendicular move
  from `(-1,0)` goes to `(-1,±1)`, and from `(1,0)` to `(1,±1)`. With the
  correct coordinates the distances are `2, 2, 2` (the middle staying) or
  `3, 3, 2` (the middle moving) - still all-isolated, so the conclusion is
  right, but the coordinates must be corrected (the same slip occurs in the
  case `mu = alpha`);
* in the case `sigma(alpha) = Idle` the report only considers the middle
  moving "sideways"; the middle may also move along the line, which is a
  **collision** (the end does not move) - again fatal, so the conclusion is
  right and the case is just incomplete.

### 2.9 Theorem 6.2 (the head-on meeting) - CORRECTION NEEDED (the arms' colours)

Points 1-3 are correct: the middle's view is `V2o-diff` (the trailer of colour
`c_T` on one side, the lone robot of colour `c_L` on the other), the two
along-line moves are illegal (a swap and a collision), so the move is
perpendicular, with the side chosen by the adversary; the trailer moves into
the vacated node; the lone robot applies `tau(c_L)`.

Points 4 and 5, however, **swap the colours of the two arms**. In the report's
own setting (the middle `M` is the leader, the West arm `A` is the trailer,
the East arm `B` is the lone robot) the configuration after the meeting round
is

```
   T  (colour c_T)  at (0,0)      [the trailer, in the middle's vacated node]
   M  (colour c_L)  at (0,+-1)    [the leader, which applied rho''(c_L), whose
                                    bit is "keep" - Lemma F.2 of the colours
                                    report]
   B  (colour c_T)  at (1,0)      [the lone robot, which applied tau(c_L) =
                                    "Idle" + flip, so it changed colour]
```

so the corner is the trailer `T` (colour `c_T`), and the two arms are the old
leader (colour `c_L`) and the old lone robot (colour `c_T`). The report says
the opposite ("the old leader L (now of colour c_T ...) and the old lone robot
Z (of colour c_L)"). The *conclusion* of point 4 is unaffected - the corner
and one arm (the lone robot) do share the colour `c_T`, so this is "case (ii)
of Theorem 5.2 with `gamma = c_T`" - but the proof of point 5 must be fixed,
because it currently says that the trailer's `V2p-diff` view has the old
leader "of colour `c_T`, the trailer's own colour", which contradicts Lemma
F.4 of the colours report ("`rho(c_T)` prescribes *towards the other-coloured
neighbour*"). With the corrected colours, the trailer's view is: the old
leader `c_L` at a right angle and the recoloured lone robot `c_T` at the
other, and the only legal move is towards the old leader - exactly as the
chain of the colours report has it.

### 2.10 Theorem 7.1 (the same-colour rule) - the tables VERIFIED

Round 1: the leader retreats to `(x0,-1)`, the trailer moves East into
`(x0,0)`, and the lone robot's view is `V1` with the *same* colour (`tau(c_L)`).
Then:

* `tau(c_L) = towards`: `Z` moves into `(x0,0)`, the trailer's node -
  **collision**. Correct.
* `tau(c_L) = away`: `Z` moves North to `(x0,2)`. The pair then marches South
  along the column and meets `Z` head-on when the leader reaches `(x0,3)`
  (the trailer at `(x0,4)`) - I checked the lap: the pair visits the rows
  `3, ..., R-1` and stops at row `3`, so it never steps on `(x0,2)` first.
  The leader's view is then `V2o-diff` (the trailer `c_T` at North, `Z` of
  colour `c_L` at South) and the four readings give: `Idle` - collision (the
  trailer moves into the leader's node); towards the trailer - swap; towards
  `Z` - the leader takes `(x0,2)` while `Z` moves North into `(x0,3)` *and*
  the trailer also moves into `(x0,3)`: a **collision** between `Z` and the
  trailer (the report calls it a swap, which is not quite right, but the
  conclusion is the same); perpendicular - the adversary takes East and the
  three are pairwise at distance `>= 2`. Correct, except for the
  swap/collision wording in the third bullet.
* `tau(c_L) = perpendicular`: `Z` moves sideways; the result is a `P-off`
  configuration with `Z` one column over - honestly left open. Correct.
* `tau(c_L) = Idle`: `Z` stays; the two sub-cases follow.

Round 2 (the "`Idle`" branch, with the colour change): the leader's view is
`V1` (the trailer of the other colour at North) so it moves South to
`(x0,-2)`; the lone robot's view is `V1` (the trailer of *its* colour at
South) so its rule is `tau(c_T)`; the trailer's view is `V2o-diff` (the leader
`c_L` at South, `Z` of colour `c_T` at North) so its rule is `rho''(c_T)`.
Both tables of the report are correct; I recomputed every cell:

`rho''(c_T)`: `Idle` -> the standard travelling configuration (the pair
`{T,Z}` at `(x0,0)`, `(x0,1)`, the lone robot `L` at `(x0,-2)`, two rows South
of the trailer); towards the leader -> the spacing-2 pattern (`T` at
`(x0,-1)`, `L` at `(x0,-2)`, `Z` at `(x0,1)` on the column) - correctly
identified with Definition 6.2 of the structural report and with its corrected
obstruction; towards `Z` -> a collision with `Z` (which does not move);
perpendicular -> distances `3, 2, 3` - all-isolated. All correct.

`tau(c_T)`: "`Idle` + flip" -> the standard configuration; "`Idle`" without
the change -> the same-coloured adjacent pair `{T,Z}` with `L` isolated
(distances `2` and `3`) - fatal by Lemma 4.3; towards -> a collision with the
trailer; away -> distances `2, 2, 4` - all-isolated; perpendicular ->
distances `2, 2, 4` - all-isolated. All correct.

**One correction.** The sub-case "the colour does **not** change", the cell
"South", is wrong. At the head-on meeting the leader `L` (at `(x0,3)`) sees
**two** neighbours - the trailer at `(x0,4)` (North, `c_T`) *and* the lone
robot at `(x0,2)` (South, `c_L`) - so its view is `V2o-diff`, not `V1`; and
the trailer at `(x0,4)` sees only the leader (`c_L`), so its view is `V1` with
the *other* colour, not `V1` with the same colour. The cell's argument
("`tau(c_L) = Idle` makes the leader stay, and the trailer, whose view is
V1 (own c_T, one neighbour of colour c_T (Z) at South), applies `tau(c_T)`")
therefore rests on views that cannot occur.

The conclusion of the sub-case is nevertheless right, because the adversary
chooses the trailer's move in round 2 and can take **East or West**, which
gives the all-isolated configuration (this is the argument of Theorem 4,
Part 3, first bullet, of the structural report). The cell "South" is a branch
the adversary has no reason to take, so the cleanest repair is to delete it
(or to correct it and note that the leader's move is `rho''(c_L)`, whose
illegal readings are a swap and a collision).

### 2.11 Theorem 7.2 (item (O3a): the branch "the same-colour rule is *away*") - CORRECTION NEEDED

**The conclusion is right** (the branch is fatal), but the analysis of the
head-on meeting uses views that cannot occur.

The report's setup of the meeting is: the leader `L` at `(x0,3)`, the trailer
`T` at `(x0,4)`, the lone robot `Z` at `(x0,2)` (colour `c_T`). It then says:

* "the trailer's view is 'own `c_T`, one neighbour of colour `c_T` (`Z`) at
  South'" - impossible: `Z` is two rows South of the trailer, and the trailer's
  only neighbour is the leader `L` (colour `c_L`), so the trailer's view is
  `V1`-other and it applies `sigma(c_T) = towards`;
* "the lone robot's view is 'own `c_T`, two opposite neighbours of different
  colours: the leader `c_L` at South and the trailer `c_T` at North'" -
  impossible: `Z` at `(x0,2)` sees only the leader (at `(x0,3)`, **North** of
  it), and the trailer is two rows away.

With the correct views the branch dies even faster than the report argues:

> the trailer `T` and the lone robot `Z` both have colour `c_T`, both see
> exactly one neighbour (the leader `L`, of colour `c_L`), so both apply
> `sigma(c_T) = towards` and both move into the leader's vacated node
> `(x0,3)`: a **collision** in the meeting round itself.

(Script check, Section 5: with `tau(1) := away` and `rho''(1) := "towards the
leader"`, the trace reaches the head-on meeting and reports a collision at
that round.) Note that the leader's move (`rho'''(c_L)`, any of the four
directions) is irrelevant: whichever way the leader goes, the trailer and the
lone robot collide.

**Correction.** Replace the whole "Now follow the pair" paragraph by the
two-line argument above. The report's Remark 7.3 (the branch "never gets to
have a sweep line") should then be re-checked: the branch now dies at the
*first* head-on meeting, which is even stronger, but the remark's sentence "at
the next head-on meeting the adversary either collides the leader with the
lone robot, or turns the pair off the column" describes the old argument and
should be adjusted.

Two smaller points:

* the proof starts "We are in the '`Idle`' branch of round 1 **with the colour
  change**" without saying why the case *without* the colour change may be
  disregarded. It may: in that case the lone robot's rule in round 2 is
  `sigma(c_L) = away` and the same positions are reached, but Theorem 7.1's
  second sub-case already kills it (the adversary takes East or West in round
  2). The proof should say this in one line;
* the "Variant" (the colour-change bit of `tau(c_T) = away` on) has the same
  defect in its last cell: with `rho''(c_L) = perpendicular` the leader moves
  East, the trailer moves into `(x0,3)` and the lone robot stays at `(x0,2)`,
  so the trailer and the lone robot are **adjacent** - the configuration is a
  side meeting with the lone robot *South* of the pair's line (the mirror
  image of the side meeting, which is the open item 2 of Section 10), not the
  all-isolated configuration. The first three readings of the variant are
  correct.

**Item (O3a) is nevertheless closed**: the branch "the same-colour rule is
*away*" is fatal, as claimed.

### 2.12 Theorem 8.1 (the only surviving pattern) - VERIFIED

I re-derived the geometry from the side meeting: after round 1 the trailer is
at `(x0,0)` and the old leader at `(x0,-1)`; after round 2 the trailer stays
at `(x0,0)`, the old leader has retreated to `(x0,-2)`, and the lone robot
`Z` (which has flipped twice) is at `(x0,1)` of colour `c_L`. The new pair
`{T,Z}` is then adjacent at `(x0,0)`, `(x0,1)`, the trailer `T` has colour
`c_T` and the leader `Z` has colour `c_L`, and the pair marches North along
the column `x = x0`. It meets the old leader head-on when the leader reaches
`(x0,-3)`: at that moment the three are at `(x0,-4)`, `(x0,-3)`, `(x0,-2)`,
three consecutive nodes, with the lone robot in front of the leader. All
correct. (The reference to Theorem 6.2 then applies, modulo the colours of the
two arms - see 2.9.)

The alternatives for `rho''(c_T)` are correctly excluded: towards the leader
gives the spacing-2 pattern (obstructed by the corrected Theorem 5 of the
structural report), towards `Z` is a collision (the lone robot does not move),
perpendicular is all-isolated.

### 2.13 Theorem 8.2 (the spacing is 3) - VERIFIED (the central check)

This is the check the whole proof rests on, so I did it three ways: by hand,
by tracing two full cycles with the colours, and with the script.

**The geometry, re-derived.**

* The lone robot sits one row North of the sweep line `y = 0`.
* At the side meeting the leader retreats **two** rows South: once in the
  meeting round (`rho(c_L)`, the forced move) and once in the next round
  (its view is then `V1` with the trailer of the other colour, so
  `sigma(c_L) = away`, which is forced). It lands at `y = -2`.
* The new pair `{T,Z}` marches North along the column `x = x0` and stops when
  its leader stands one row South of the lone robot, i.e. at `y = -3`
  (`R-4` rounds). It cannot go further, because the leader may not occupy
  the lone robot's node.
* The head-on meeting turns the pair, and the new sweep line is the row of the
  new leader, `y = -3`.

So the sweep line drops by `2 + 1 = 3`. Correct.

**Two full cycles, with the colours.** Cycle 1: side meeting at row `0`
(`T` at `(x0,0)` of colour `c_T`, `Z` at `(x0,1)` of colour `c_L`, the old
leader `L` at `(x0,-2)` of colour `c_L`); transverse march North (`R-4`
rounds) with the lone robot `L` alone; head-on meeting at row `-3`, where the
old leader flips `c_L -> c_T` (it sees the new leader `Z` of colour `c_L` and
applies `tau(c_L)`), and the new leader `Z` turns (perpendicular, the
adversary's choice); one more round, in which the trailer moves towards the
old leader, the old leader moves away and flips back `c_T -> c_L`, so the
pair `{T,Z}` marches East (or West) along the row `-3` with the lone robot
`L` frozen at `(x0,-2)`. Cycle 2: the sweep ends when the leader `Z` reaches
the foot `(x0,-3)` of `L`'s perpendicular; the side meeting there has the
corner = the leader `Z` (colour `c_L`) and the arms = the trailer `T`
(colour `c_T`) and the lone robot `L` (colour `c_L`), i.e. the standard
configuration again; the leader retreats twice to `(x0,-5)`, the trailer
follows to `(x0,-3)`, the lone robot `L` flips twice; the new pair `{T,L}`
marches North **in the same column `x = x0`** and meets the lone robot `Z`
head-on at row `-6`. So the second sweep line is `-6`, i.e. **3** below `-3`,
and all the transverse marches are in the column `x = x0`. The colours at
every meeting are the leader's colour, as (B1) and (B2) require. No
collision, no swap, in either cycle.

**The side of the turn does not change the spacing.** With the turn to the
West, the pair is at `(x0-1,-3)`, `(x0-2,-3)` after the meeting and marches
West; the sweep still ends at the foot `(x0,-3)` of the lone robot's
perpendicular (the lone robot never moves horizontally), the next side
meeting is in the same place, and the next transverse is again in the column
`x = x0`. Only the direction of the sweep changes. Hence the spacing is `3`
in both cases.

**The script** (Section 5) confirms the same on `6x9`, `9x9` and `12x12`: the
distinct sweep rows are `{0,3,6}` (mod 9), `{0,3,6}` (mod 9) and
`{3,6,9}` (mod 12), and every transverse march is in the column `0`.

**The conclusion** - the visited set is contained in
`{ (x,y) : y = a (mod 3) }` together with the column `x = x0`, which is a
proper subset of `T` when `3 | R` (and the transpose when `3 | C`) - is
correct. Theorem 8.2 and Remark 8.3 stand.

### 2.14 Section 11 (the computer checks) - consistent

The three checks reported are consistent with my own recomputation: the
`L`-shape with `sigma(alpha) = away` and `rho'(gamma) = towards` gives the two
configurations I derived; the standard chain on `6x9` has the sweep lines
`0, 6, 3, 0, ...` (i.e. `0, -3, -6` mod 9) and the visited set
`{rows = 1 (mod 3)}` together with the column `0`; and the `tau(1) := away`
trace reaches the all-isolated configuration in round 2 (the `Idle` cell of
the `rho''(c_T)` table) and then freezes. Nothing in the proof depends on
these outputs.

### 2.15 Section 10 (the open items)

The list is honest and, in my opinion, correctly identifies the real holes.
Two remarks:

* item 1 (the staircase) is a genuine hole and the report says so; note that
  it also occurs in the cells of Theorem 5.2 that I flagged in 2.6 (the pair
  `{A,C}` with `sigma(alpha) = perpendicular`), so closing it is even more
  necessary than the report suggests;
* item 3 mentions "the `I` shape with the lone robot of colour `c_T`" and the
  "`P` configurations with the roles reversed". Part of this is already
  closed elsewhere: the `I` shape whose *ends* have different colours is
  Lemma 5.5 of the **cluster** report (not of this one), and the head-on
  meeting with the lone robot of the trailer's colour is closed by Lemma A of
  the **colours** report. Citing them would remove two of the five items.

---

## 3. What the report establishes, and what it does not

**Established (after the corrections above).**

1. The `L` shape with the two arms of the same colour is fatal whatever the
   rules (Theorem 5.1) - verified cell by cell.
2. The `I` shape with the two ends of the same colour is fatal whatever the
   rules (Theorem 6.1) - verified cell by cell.
3. At a side meeting in the standard setting the only possible outcome is the
   leader's retreat (Corollary 5.4) - verified.
4. The same-colour rule must be "`Idle` + flip" for the standard chain, and
   every reading of `tau(c_T)` other than that is fatal (Theorem 7.1's
   tables, verified) - with the correction of 2.10.
5. Item (O3a) is closed: the branch "the same-colour rule is *away*" is fatal
   (Theorem 7.2) - the conclusion is right, the proof must be rewritten.
6. Item (O4) is closed for the surviving pattern: the spacing is exactly 3,
   for both sides of the turn, and never 1 or 2 (Theorem 8.2) - verified with
   two full cycles and the colours tracked.

**Not established.**

1. The *exhaustive* claim of item (O2) (Theorem 5.2): the analysis of the
   `L` shape is incomplete (the rule `tau(gamma)` of the second arm is
   analysed in case (2) but not in cases (1) and (4)), and two of the
   missing branches are legal continuations rather than fatal ones. Theorem
   5.2 therefore does not yet give "the exhaustive list of the moves the
   adversary can force" that item (O2) asks for.
2. The staircase (item 1 of Section 10) - a real hole, also present in two
   of the cells of Theorem 5.2.
3. Statement S - not claimed by this report, correctly.

---

## 4. The corrections, in one list (for the author)

1. Lemma 3.2: add the hypothesis "reachable in an execution of a correct
   algorithm" (the statement is false without it).
2. Observation 2.3 and Lemma 4.3: mention the caveat of Lemma 3.4 of the
   cluster report (or cite Lemma B of the colours report), and confine the
   third robot in the `Idle` case.
3. Theorem 5.2, case (1): analyse `tau(gamma)` (three missing rows), correct
   the `sigma(gamma) = away` row (a same-coloured pair, not all-isolated),
   say that the adversary chooses the side in the `sigma(gamma) = perpendicular`
   row, correct the distances in the `sigma(gamma) = Idle` row, and correct
   the labelling in the `sigma(alpha) = perpendicular` row (the corner is `A`,
   the arms are `C` and `B`).
4. Theorem 5.2, case (2): drop the spurious exception (the perpendicular
   reading is fatal as well).
5. Theorem 5.2, case (3): correct the two distance computations, correct the
   two cells that are actually same-coloured pairs, replace "fatal by
   Lemma 4.1 (the pair is rigid)" by "reduces to a `P-off` configuration",
   and re-reference the `I` shape (Lemma 5.5 of the cluster report, not
   Theorem 6.1 of this report).
6. Lemma 5.3: fix the setting line, delete or correct the perpendicular cell
   (the two robots are adjacent: it is a `P` configuration, not the
   all-isolated one), add the `tau(gamma) = towards` reading of the `Idle`
   cell, and correct one distance (`A`-`B` is `3`, not `4`).
7. Theorem 6.1: correct the coordinates in the "perpendicular" cells and
   mention the collision when the middle moves along the line.
8. Theorem 6.2, points 4 and 5: swap the colours of the two arms back
   (the old leader keeps `c_L`, the lone robot becomes `c_T`).
9. Theorem 7.1: delete or correct the "South" cell of the "the colour does not
   change" sub-case (the leader sees two neighbours, the trailer sees one of
   the other colour), and change "a swap" into "a collision" in the round-1
   `tau(c_L) = away` bullet.
10. Theorem 7.2: replace the analysis of the head-on meeting by the two-line
    collision argument (the trailer and the lone robot both apply
    `sigma(c_T) = towards`), fix the last cell of the Variant, and dispose of
    the "no colour change" case in one line.
11. Remark 7.3: adjust it to the new argument for Theorem 7.2.
12. Terminology: align "cluster" with the cluster report.

---

## 5. The checks I ran

All by hand, except where noted; the script only re-does the arithmetic of
hand-written items and **no output of it is a step of any proof**.

| check | outcome |
|---|---|
| The six stabilisers and direction-orbits of Lemma 2.2 | recomputed in `D_4`; all correct. |
| The nine cells of Theorem 5.1 | all correct (positions, collisions, distances, outcomes). |
| The sixteen cells of Theorem 5.2, case (3) | the table of Section 5 of this review; the classification (collision / all-isolated / `P` / `L` / `I`) agrees with the report in every cell; three of the distance triples printed in the report are wrong, and two cells are under-described (same-coloured pairs). |
| The four cells of Theorem 5.2, case (2) | all correct. |
| The cells of Lemma 5.3 | the perpendicular cell is wrong (distances `1, 3, 2`, so `A` and `C` are adjacent); the `away` cell has `A`-`B` = `3`, not `4`. |
| The cells of Theorem 6.1 | all outcomes correct; two coordinates wrong. |
| The two tables of Theorem 7.1 | all cells correct. |
| The head-on meeting of Theorem 7.2 | the report's two view descriptions are impossible; the correct views give a collision between the trailer and the lone robot. |
| Lemma A of the colours report (for comparison) | the collision is real: the trailer and the lone robot both move into the leader's node `(5,5)` in the same round (script). |
| The standard chain, two full cycles, with the colours | no collision, no swap; the sweep lines are 3 apart; the transverse marches are all in one column; the lone robot has the leader's colour at every meeting. |
| The same, on `6x9`, `9x9`, `12x12` (script) | the distinct sweep rows are `{0,3,6}`, `{0,3,6}`, `{3,6,9}`; the transverse column is `0` in all three. |
| The runs of "the lone robot is alone" (script) | exactly `C-2` per sweep and `R-4` per transverse, on `6x9`, `9x9`, `12x12`, `6x6`, `9x12`. |
| The `tau(1) := away` trace with `rho''(1) := towards the leader` (script) | a collision at the head-on meeting round, as in 2.11. |

---

## 6. Overall verdict and confidence

The report is a serious piece of work, and the part that matters most for the
chain - the standard chain and the spacing 3 - is correct, as far as I can
check. In particular the theorem the whole proof rests on, Theorem 8.2, is
sound: I re-derived the geometry, traced two full cycles with the colours,
and confirmed that the adversary's choice of the side of the turn does not
change the spacing. The lesson of the main report ("a pattern that looks like
a pattern is not a pattern") has been applied: the surviving pattern really
does repeat.

The weaknesses are in the claim to *exhaustiveness*. Theorem 5.2 is presented
as the complete analysis of the `L` shape for arbitrary rules, but in the two
cases where the corner's move leaves the arms asymmetric, the rule of one arm
(`tau(gamma)`) is not analysed, and the missing branches include legal
continuations (an `S2` straight cluster; an `L` shape of the same type). On
top of that, a number of cells contain wrong intermediate statements -
distances, the colours of the arms of the head-on meeting, and in Lemma 5.3
an outright false claim (a configuration declared "all-isolated" that is in
fact a `P` configuration). All of them have the right *conclusion*, so the
chain is not damaged, but the claim of item (O2) is not yet earned.

Confidence:

* that the standard chain (Corollary 5.4, Theorem 7.1's tables, Theorems 8.1
  and 8.2) is correct as used: **85%**;
* that Theorem 8.2 (the spacing is 3, both turn directions) is correct:
  **90%**;
* that Theorem 5.2 is correct as stated: **55%** - the missing rows have to be
  added and several cells rewritten;
* that item (O3a) is closed (Theorem 7.2): **90%** (the conclusion is right
  and the repair is short);
* that the report's own summary ("the spacing of the only surviving pattern is
  3 for both turn directions") is right: **90%**.

Recommendation: apply the twelve corrections of Section 4, then re-read
Theorem 5.2 with the `tau(gamma)` column added to the table of case (3) (the
shape of the analysis already suggests it) - after that, item (O2) can be
claimed for the `L` shape.
