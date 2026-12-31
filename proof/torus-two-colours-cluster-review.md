# Referee report on `proof/torus-two-colours-cluster.md`

Subject: the companion report of the structural round that closes item **(O1)** of
`proof/torus-two-colours-structural.md`: the classification of the configurations of three
robots on a torus, the case analysis of the "cluster" shapes, and the claim that from a
cluster the adversary reaches, within at most four rounds, either a fatal configuration or
the travelling configuration of Theorem 2 of the main report.

Referee: independent agent, 20 October 2026. Report checked:
`proof/torus-two-colours-cluster.md` (about 1,450 lines). Dependencies read: the main
report `proof/torus-two-colours-structural.md` (with its four "Correction" notes applied),
the referee report on it `proof/torus-two-colours-structural-review.md`, and the map
`proof/torus-two-colours-status.md`. I also looked at `proof/torus-two-colours-colours.md`
(Lemma B) because it bears on the residual case that the report leaves open.

**No computer search was used as an argument, and no computer search was run.** The only
computation is a re-implementation of the *arithmetic* of the report's hand tables (the
positions, the adjacency, the distances, the collisions and the swaps of every cell of the
two `4x4x4` and `5x4x4` tables, and the traces of the hand-off states). Its output is not a
step of the proof; it was used only to locate cells whose arithmetic or whose stated
*reason* disagrees with the report. Every correction listed below is justified by hand.

---

## 1. Overall verdict

| Item | Verdict | One-line reason |
|---|---|---|
| Section 1 (the model) | **VERIFIED** | Consistent with the main report (FSYNC, visibility 1, self-inconsistent frames, exclusivity); the view table of Section 1.2 is Lemma 1 of the main report. |
| Theorem 1 (the classification) | **VERIFIED** | The enumeration of the graphs on three vertices is complete, and the torus grid is triangle-free for `C, R >= 4` (the triangle argument is right, and it is *not* a bipartiteness argument). |
| Section 2.2-2.4 (shapes, colour patterns, tags) | **VERIFIED** | Straight/bent is the right distinction, the three colour patterns are the right ones, and the tags are used consistently. |
| Lemma 3.1 (rigid march) | **VERIFIED** | Correct. |
| Lemma 3.2 (frozen cluster) | **VERIFIED** | Correct. |
| Lemma 3.3(a) (same-coloured pair, distant lone robot) | **CORRECTION NEEDED** | The conclusion is right, but the `perp` case is argued wrongly: the "diverging" choice does **not** make the three robots pairwise non-adjacent, and no choice does. |
| Lemma 3.3(b) (differently coloured pair) | **CORRECTION NEEDED** | 11 of the 16 combinations are right as stated (four of them modulo the colour-action induction), three need the adversary's choice to be specified (the lone robot's adjacency), and `(perp,perp)` is argued wrongly. |
| Lemma 3.4 (same-coloured pair, with caveat) | **CORRECTION NEEDED** | The `perp` case is again argued wrongly ("`perp` separates the pair"); the caveat itself is sound but is now partly superseded by Lemma B of the colours report. |
| Lemma 5.1 (S1) | **VERIFIED** | Every case checks out; the distances are right. |
| Lemma 5.2 (S3) | **VERIFIED** | Correct; the remark that the analysis is the same as for S1 is right (the middle's rule is a *different* table entry, but the case analysis covers all its possibilities). |
| Lemma 5.3 (B1) | **CORRECTION NEEDED** | The conclusion is right; two slips: one distance triple is wrong and one "collision" is not a collision. |
| Lemma 5.4 (B3) | **VERIFIED** | Correct (one choice of the adversary has to be made explicit). |
| Lemma 5.5, the table of Lemma 5.5 (S2, 64 cells) | **VERIFIED (tags)** / CORRECTION NEEDED (text) | All 64 outcome tags are achievable and correct; the "verification" paragraphs are right except for three minor omissions (two alternative plays that are not listed, and an unmentioned second illegality in the first row). |
| Lemma 5.6, the table of Lemma 5.6 (B2, 80 cells) | **VERIFIED (tags)** / CORRECTION NEEDED (text) | All 80 outcome tags are achievable and correct; but four cells of the verification text are wrong, one of them (the cell `to_W / perp / Idle`) wrongly identifies the corner of the successor cluster and hence hands off to a state that the report never analyses. |
| Section 5.7, hand-off (i) | **VERIFIED** | The four outcomes of `S2(., away, towards)` and `S2(., towards, away)` are right; one coordinate in the parenthesis is wrong. |
| Section 5.7, hand-off (ii) | **VERIFIED** | Right. |
| Section 5.7, hand-off (iii) | **VERIFIED** | The family of five states is disposed of correctly; the 2-round cycle is right. |
| Section 5.7, hand-off (iv) | **VERIFIED** | The 2-round cycle is exactly as stated. |
| Section 5.7, hand-off (v) | **VERIFIED** | The 4-round cycle is exactly as stated. |
| Section 5.7, hand-off (vi) | **NOT VERIFIED** | The claimed "collision in three rounds" **cannot happen**: the move prescribed for the lone robot is illegal in the report's own trace. The state is nevertheless fatal, but by a 4-round cycle, not by a collision. |
| Section 5.7, hand-off (vii) | **VERIFIED** | Every member of the two families has the outcome the report claims. |
| Section 6(a) (the `B+` lines) | **CORRECTION NEEDED** | The conclusion (the `B+` lines are fatal) is right, but the argument has a hole (the rule of the *next* view entry is not analysed) and one wrong claim (the lone robot is not at distance `>= 2` in general). |
| Section 6(b) (the `F` lines) | **VERIFIED (the marches and the cycles)** / CORRECTION NEEDED (the frozen states) | The colour-action analysis of the two marches and of the three cycles is correct; the two frozen states need the case in which a colour change makes a robot move, which is not treated. |
| Theorem 2 (the main theorem) | **CORRECTION NEEDED** | The conclusion follows from the lemmas *if* the corrections above are made, but the "at most four rounds" bound is **not** established once colour actions are allowed, and the theorem's single caveat does not cover the gap. |
| Section 9 (the computer check) | **VERIFIED** | The description of the scripts is accurate (the "87 explicitly listed rows" is what the script prints); the two slips the report found are correct and correctly repaired. |

**Overall:** the report is a substantial and mostly correct piece of work. The
classification, the 144 outcome tags of the two tables and the hand-off structure are
correct, and I verified all of them independently. It nevertheless needs a revision pass:
one of the six hand-off states is disposed of by an argument that cannot happen, one cell
of the B2 table hands off to a state that is not analysed, the two "general lemmas" of
Section 3 contain four false or unargued "pairwise non-adjacent" claims (the conclusions
survive, but not for the stated reasons), and the round bound of Theorem 2 does not follow
in the presence of colour changes.

**Confidence** that the *method* and the *tables* are right: 85%. Confidence that
Theorem 2, as it stands, follows from the report: 70% (it needs the corrections of
Section 3 below; after them, I would put it at 90%). Confidence that the corrected
Theorem 2 is true: 90%.

---

## 2. The checks I ran, and their outcome

Everything below is arithmetic that was in the report anyway; none of it is a step of the
proof.

1. **An independent re-implementation** of the model of Section 1 (positions on
   `Z_C x Z_R`, the four moves, the six view types, the adversary's freedom in each, the
   classification of the successor configuration into `A` / `B` / `B*` / `B+` /
   `straight` / `bent`, the collision and swap tests, and the perpendicular distance of
   the lone robot from the line of the pair). I kept the *rules attached to the table
   entries* (own colour + the colours of the occupied neighbours), which is what the
   report's "the corner's rule is the same table entry as before" claims need.

2. **The two big tables, cell by cell.** For each of the 64 cells of the table of
   Lemma 5.5 and each of the 80 cells of the table of Lemma 5.6 I enumerated *all* the
   adversary's choices and computed the type of the resulting configuration. Result:
   **144 of 144 outcome tags of the report are achievable and correct** (the `F` tags
   were additionally checked to be genuine rigid translations or genuine frozen
   configurations, not merely "some cluster of the same shape"). The same was repeated on
   the `6x6`, `9x9` and `12x12` tori, with the same classification. I then went through
   the report's "verification" paragraph of each cell by hand, checking the *stated
   positions*, the *stated distances* and the *stated reason*: this is where the errors of
   Section 3 below come from.

3. **The hand-off states.** I simulated the traces of (iii), (iv), (v) and (vi) with the
   rules attached to the table entries. The traces of (iii), (iv) and (v) reproduce the
   report's positions exactly. The trace of (vi) does not: the report's third round
   prescribes an illegal move (see Error 3 below). For (vi) I also ran an exhaustive
   breadth-first search over the reachable configurations of that state: 648 configurations
   are reachable, **no** play ever produces a collision or a swap, and the play does not
   stay in a bounded region - so the report's reason is not merely mis-stated, it is
   false; the correct reason is a 4-round cycle, which I verified by hand (Error 3).

4. **The colour actions of Section 6.** I checked each of the claims about the successor
   configuration's colour pattern against the entries of the tables (which are known) and
   against the new entries (which are not), for the two marches, the three cycles and the
   two frozen states.

5. **The distance claims.** Every distance triple written in the report was recomputed.

6. **The scripts of Section 9.** I ran the author's `check_report_tables.py` (read-only):
   it prints "parsed 87 table rows from the report" and "mismatches: 0", as the report
   says. I did not use its output as a check of anything (my own recomputation above is
   independent of it).

---

## 3. The errors, with the corrected statements

### Error 1 (substantive): the cell `to_W / perp / Idle` of the table of Lemma 5.6

The report says (Section 5.6, `m = to_W`):

> * `s = Idle`: `N` stays at `(1,1)`; the configuration is `K = (0,0)`, `W = (0,1)`,
>   `N = (1,1)`: a bent cluster with corner `N` (colour `c'`) whose *ends* `K` and `W`
>   share their colour `c`: **fatal** by Lemma 5.4.

This is wrong twice over. In the configuration `K = (0,0)`, `W = (0,1)`, `N = (1,1)` the
robot adjacent to the other two is `W = (0,1)` (it is adjacent to `K` at the South and to
`N` at the East); `N = (1,1)` is adjacent to `W` only. So the **corner is `W`** (colour
`c`) and the **ends are `K` (colour `c`) and `N` (colour `c'`)** - they do *not* share
their colour. The successor is therefore a **B2 state** (the corner and one end share
their colour), *not* the `B3` pattern of Lemma 5.4. Concretely, the successor state is

> corner `W = (0,1)` (colour `c`), the same-coloured end `K = (0,0)` (rule `perp`), the
> other end `N = (1,1)` (rule `Idle`), and the corner's rule still `to_W`

(the corner's entry "own colour `c`, two perpendicular neighbours of different colours" is
the entry the corner `K` used a moment ago, so the rule `to_W` still applies; the same
holds for the two ends: `K` uses the entry "own `c`, one neighbour of colour `c`" and `N`
the entry "own `c'`, one neighbour of colour `c`", both of which were in use before). This
state `B2(to_W, perp, Idle)` is **not** in the list of states analysed in Section 5.7, so
the cell is not closed as written.

**Correction.** The cell is nevertheless fatal, after one further round. From the state
`W = (0,1)` (corner, rule `to_W`), `K = (0,0)` (same-coloured end, rule `perp`),
`N = (1,1)` (other end, rule `Idle`):

* the corner `W` moves into the node of its same-coloured neighbour `K`: `W -> (0,0)`;
* `K` moves perpendicular to the line `KW` (which is vertical): `K -> (1,0)` or
  `K -> (-1,0)`;
* `N` stays at `(1,1)`.

If `K -> (-1,0)` the result is `W = (0,0)`, `K = (-1,0)`, `N = (1,1)`: the pair `{W,K}`
is adjacent and same-coloured and `N` is adjacent to neither, i.e. a Type B configuration
with a same-coloured pair - `B+`, fatal by Lemma 3.4. (If `K -> (1,0)`, the result is
again a B2 state of the same type, and the adversary prefers the first choice.) So the
cell is closed in **two** rounds, with the tag `B+`, not by Lemma 5.4.

*Minor variant of the same mistake.* The same corner/ends confusion appears twice more,
both times harmlessly, because the tag of the cell is correct:

* the cell `Idle / IDLE / perp` of the same table: the report writes "(The other choice,
  `N -> (0,1)`, gives the bent cluster of Lemma 5.4: also fatal.)". With `N -> (0,1)`
  the configuration is `K = (1,0)`, `W = (0,0)`, `N = (0,1)`, whose corner is `W = (0,0)`
  and whose ends are `K` (colour `c`) and `N` (colour `c'`): that is a **B2** state, not
  the `B3` pattern of Lemma 5.4. The tag `B+` of the cell (obtained with `N -> (2,1)`)
  is right, and `B+` is fatal by Lemma 3.4, so the cell is closed; only the parenthesis
  is wrong.
* the cell `to_N / perp / perp`: see Error 2.

### Error 2 (minor, but it makes the table and its verification disagree): the cell `to_N / perp / perp`

The table of Lemma 5.6 gives for this cell

> `B*` (or `x`)

while the verification paragraph says

> * `s = perp`: `N -> (2,1)`; the pair `{K,N}` is in the column `x = 1`; the lone robot
>   `W` is at `(0,1)`, at perpendicular distance `1`: `B`.

Both cannot be right, and the verification paragraph is geometrically wrong: with
`W -> (0,1)` and `N -> (2,1)` the three robots are `W = (0,1)`, `K = (1,1)`,
`N = (2,1)` - a **straight** cluster in the row `y = 1` (an S2 state), not a Type B
configuration at all; and the pair `{K,N}` is in the row `y = 1`, not in a column.

**Correction.** The correct analysis of the cell: the possible outcomes are (i) with
`W -> (0,-1)`, `N -> (2,1)`: `W = (0,-1)`, `K = (1,1)`, `N = (2,1)` - the pair `{K,N}` is
in the row `y = 1` and the lone robot `W` is at perpendicular distance `2` from it, i.e.
`B*` (fatal by Lemma 3.3(b)); (ii) with `W -> (0,-1)`, `N -> (0,1)`: the pair `{K,N}` is
in the row `y = 1` and `W` is at distance `2`, again `B*`; (iii) with `W -> (0,1)`,
`N -> (0,1)`: a collision (`x`); (iv) with `W -> (0,1)`, `N -> (2,1)`: the straight
cluster `S2(., perp, perp)`, which is closed by the table of Lemma 5.5 (the row
`m = perp, r = perp, s = perp` gives `A`). So the tag of the table (`B*` (or `x`)) is
right, and the verification paragraph should be replaced by the above.

### Error 3 (substantive): the hand-off (vi), the claimed "collision in three rounds"

The report analyses the state `B2(to_N, towards, perp)` (corner `K = (1,0)` of colour
`c` with rule `to_N`, same-coloured end `W = (0,0)` with rule `towards`, other end
`N = (1,1)` with rule `perp`) and writes:

> **Round 3:** `K -> (0,0)` (towards `N`); `N` must vacate: the adversary lets
> `N -> (0,1)` - but `W` moves to `(0,1)` as well (`W`'s rule is `towards`, and `K` is
> West of `W`, so `W -> (0,1) = K`'s old node): a **collision**.

**The move `N -> (0,1)` is not available to `N`.** At the beginning of round 3 the
configuration is `K = (0,1)`, `W = (1,1)`, `N = (0,0)`: the robot `N` sees `K` to the
**North**, and `N`'s rule is `perp`, i.e. `N` must move East or West - it may not move
North (that would be the "towards" rule). So the collision of round 3 does not happen.
I checked this exhaustively: over the 648 configurations reachable from this state, **no**
adversary's play ever produces a collision or a swap, and the play is not confined to a
bounded region.

**Correction (the state is nevertheless fatal).** The adversary has a 4-round cycle:

* Round 1: `K -> (1,1)` (into `N`'s node), `W -> (1,0)` (into `K`'s old node), `N` is
  forced to vacate sideways and the adversary lets `N -> (0,1)`. Now
  `K = (1,1)`, `W = (1,0)`, `N = (0,1)`.
* Round 2: `K -> (0,1)` (its other-coloured neighbour `N` is to the West), `W -> (1,1)`
  (into `K`'s old node), `N -> (0,0)` (perpendicular, South). Now `K = (0,1)`,
  `W = (1,1)`, `N = (0,0)`.
* Round 3: `K -> (0,0)` (its other-coloured neighbour `N` is to the South), `W -> (0,1)`
  (into `K`'s old node), `N -> (1,0)` (perpendicular, East - **not** `(0,1)`, which is
  forbidden). Now `K = (0,0)`, `W = (0,1)`, `N = (1,0)`.
* Round 4: `K -> (1,0)` (its other-coloured neighbour `N` is to the East), `W -> (0,0)`
  (into `K`'s old node), `N -> (1,1)` (perpendicular, North). Now `K = (1,0)`,
  `W = (0,0)`, `N = (1,1)` - the initial configuration.

The cluster is therefore confined to one `2 x 2` block for ever: the outcome of the cell
is `F` (a 4-round cycle), not `x`. The conclusion of the report ("fatal") survives, but
the justification has to be replaced by the cycle above, and the tag of the cell in the
table of Lemma 5.6 should read `B2(to_N, towards, perp)` (`F`: a 4-round cycle) rather
than "fatal: a collision in three rounds". The same correction applies to the sentence in
Section 5.7 (vii) that refers to "the collision of (vi)".

### Error 4 (general lemma): Lemma 3.3(a), the `perp` case

The report writes:

> If it is `perp`, the adversary lets them move in *diverging* perpendicular directions,
> and again the three robots become pairwise non-adjacent: fatal.

This is false, and in the configuration that matters **no** choice of the adversary makes
the three robots pairwise non-adjacent. Take `K = (0,0)`, `L = (1,0)` and
`Z = (0,2)` (`Z` is at perpendicular distance `2` from the line `y = 0`):

* diverging, `K -> (0,1)`, `L -> (1,-1)`: then `K` and `Z` are adjacent (`(0,1)` and
  `(0,2)`), so the configuration is *not* Type A;
* the same side, `K -> (0,1)`, `L -> (1,1)`: `K` and `L` are adjacent, so it is not
  Type A either;
* the other same side, `K -> (0,-1)`, `L -> (1,-1)`: `K` and `L` are adjacent, again not
  Type A.

**Correction.** The conclusion of Lemma 3.3(a) is right, but the `perp` case has to be
argued differently: the adversary moves the pair **to the side away from `Z`** (if `Z` is
in a row `y >= 2`, both robots move South; if `Z` is in a row `y <= -2`, both move North),
so the pair stays adjacent and translates away from `Z` for ever, while `Z` is confined
to its row (moved East by the adversary, or frozen). The visited set is then contained in
two columns together with one row - a proper subset of `T` for `C, R >= 4` - so PTE
fails. (Equivalently: the pair is a same-coloured pair with the lone robot at distance
`>= 2`, i.e. Lemma 3.3(a) applied at the next round, which is what the report does in
the analogous case of Lemma 5.3.) The same repair applies to the sentence in Lemma 3.4
that "`away` and `perp` separate the pair".

The colour-action caveat of Error 6 applies here too: if the rule carries a colour
change, the pair's entry changes from one round to the next, so the argument has to be
made round by round - and at each round the rule is one of `towards` (a swap),
`away` (the pair separates, and `Z` is not adjacent to either), `perp` (the translation
above) or `Idle` (the pair freezes and `Z` is confined), all of which are fatal.

### Error 5 (general lemma): Lemma 3.3(b), the `(perp, perp)` combination, and the three combinations whose lone robot may become adjacent

The report writes:

> * `(perp, perp)`: the adversary lets them move to *opposite* sides: they separate to
>   distance `3`: pairwise non-adjacent, fatal.

With `K = (0,0)`, `L = (1,0)` and `Z` in a row `y` with `|y| >= 2`, the diverging choice
gives `K -> (0,1)`, `L -> (1,-1)`, and then `K` is adjacent to `Z` whenever `Z` is in the
row `2` and its column is within `1` of `0` - so "pairwise non-adjacent" is again not
guaranteed.

**Correction.** The adversary should instead move the pair to the **same** side, away
from `Z` (`K -> (0,-1)`, `L -> (1,-1)` if `Z` is in a row `y >= 2`). The pair then stays
adjacent, its two view types do not change (the two robots have different colours, so
they use two different entries, and both keep their rules), and the same situation
reappears in the next round, with the pair one row further from `Z`. The pair therefore
translates away from `Z` for ever, `Z` is confined to its row, and the visited set is
contained in two columns and one row: fatal. (Equivalently: the pair remains a
differently coloured pair with the lone robot at distance `>= 2`, so Lemma 3.3(b) applies
at the next round - the argument is the same one as in Error 4.)

The same "the lone robot may become adjacent" point applies to three further
combinations of Lemma 3.3(b), where the report writes "the three robots become pairwise
non-adjacent" without saying which choice of the adversary is meant:

* `(away, perp)`: `K -> (-1,0)`, `L -> (1,1)`; if `Z` is in the row `2` and its column is
  within `1` of `1`, then `L` is adjacent to `Z`. The report must specify the choice
  `L -> (1,-1)` (the side away from `Z`), which gives `K` and `L` at distance `3` and `Z`
  adjacent to neither;
* `(perp, away)`: `K -> (0,\pm1)`, `L -> (2,0)`; the same fix (`K -> (0,-1)` if `Z` is in
  a row `y >= 2`);
* `(perp, Idle)`: `K -> (0,\pm1)`, `L` stays; the same fix.

With those choices the three combinations do give pairwise non-adjacent robots, as
claimed.

**The two "turning" combinations are right.** The report itself flags `(towards, perp)`
and `(perp, towards)` as "the part I would re-check first"; I did, and they check out.
For `(towards, perp)` (with `K = (0,0)`, `L = (1,0)`) the pair chases the fleer around
the `2 x 2` block `{(0,0),(1,0),(1,1),(0,1)}`: after one round `K = (1,0)`, `L = (1,1)`;
after two rounds `K = (1,1)`, `L = (0,1)`; after three rounds `K = (0,1)`, `L = (0,0)`;
after four rounds `K = (0,0)`, `L = (1,0)` - the initial configuration, exactly as the
report writes. For `(perp, towards)` the same holds with the roles exchanged: after the
first round the pair is in the block `{(0,0),(0,-1),(-1,-1),(-1,0)}` and cycles there with
period four (`K -> (0,-1)`, `L -> (0,0)`, then `K -> (-1,-1)`, `L -> (0,-1)`, then
`K -> (-1,0)`, `L -> (-1,-1)`, then `K -> (0,0)`, `L -> (-1,0)`, and back). In both cases
the two robots never exchange their nodes (the chaser always moves into the node the
fleer vacates, and the fleer moves sideways), so there is no swap, and the block can be
chosen on the side of the line away from `Z`, so that `Z` is never adjacent to the pair.
This part of the report is correct and needs no repair (apart from the colour-action
remark of Error 6).

### Error 6 (general lemma): the multi-round combinations of Lemma 3.3(b) do not track the colour actions

The report writes (Section 1.2 and Section 6): "Everything above is a statement about the
*moves*; the moves do not depend on the colour action attached to a rule." That is true
of a single round, but the three combinations `(towards, away)`, `(away, towards)`,
`(towards, perp)` and `(perp, towards)` are argued over *several* rounds, and a colour
change attached to a rule changes the **table entry** of the robot that used it.

**Correction.** The three multi-round cases have to be closed by an induction, which is
easy but must be written down:

* In each of these combinations the two robots of the pair stay adjacent, and the pair
  stays in the same row (resp. in the same `2 x 2` block) as long as the rules do not
  change; the lone robot `Z` stays in its row and at distance `>= 2`.
* If neither robot changes colour, the two entries of the pair are exactly the entries
  used in the first round, so the same argument applies in the next round: the
  configuration is again an adjacent pair of two different colours plus a lone robot at
  distance `>= 2`, and the 16 combinations apply again.
* If exactly one of them changes colour, the pair becomes *same-coloured* and the
  situation is that of Lemma 3.3(a) (fatal).
* If both change colour, the two entries are exchanged, so the pair marches in the
  opposite direction (still rigidly, still in the row).

With this, the conclusion of Lemma 3.3(b) (fatal in every case) holds. As it stands the
report's argument silently assumes that the rules do not change, which is not justified.

### Error 7 (general lemma): Lemma 3.4 is over-conservative, and the report does not say so

Lemma 3.4 states the same-coloured pair is fatal "unless the rule for the view 'own
colour `c`, one neighbour of colour `c`' is '`Idle` with a colour change'", and Section 7
(item 1) says that closing this is "a single table entry per colour pair, so it is a
small, separate case analysis". But Section 6(a) of the same report already closes the
`B+` lines outright, and the two statements are in tension (Theorem 2's statement keeps
the caveat, Section 6(a) says "the residual case of item (O3b) does not arise here").

Moreover, the residual case is in fact closable, and the colours report has already done
part of it: **Lemma B of `proof/torus-two-colours-colours.md`** proves that if the
same-colour rule is "`Idle` and change the colour" *for both colours*, then the pair
oscillates in colour in place and the third robot is confined to two nodes, so the
configuration is fatal. The remaining sub-case (the rule for the other colour is
`towards`, `away` or `perp`) is a four-case analysis:

* the rule for "own `c'`, one neighbour of colour `c'" is `Idle` (with or without a
  flip): the pair never moves, and `Z` is confined (this is Lemma B's argument);
* it is `towards`: the pair swaps - illegal;
* it is `away`: the pair separates, and unless `Z` happens to be adjacent to one of the
  two (in which case one applies Lemma 3.3(a) or 3.3(b) to the *new* pair, according as
  the new pair is same-coloured or not), the three robots become pairwise non-adjacent -
  fatal;
* it is `perp`: the adversary moves the pair to the same side, so they stay adjacent and
  translate - the visited set is two columns and one row - fatal.

**Correction.** Either state the caveat consistently (in Theorem 2 *and* in Section 7),
or cite Lemma B of the colours report and add the four-case analysis above, in which
case Theorem 2 becomes unconditional. The report should also note that Section 6(a)'s
argument for the `B+` lines needs the four-case analysis to be complete (see Error 8).

### Error 8 (Section 6(a)): two flaws in the argument for the `B+` lines

The report writes:

> In that exceptional case the pair stays in place and *both* of its robots change
> colour, ... The configuration is therefore again a Type B configuration with a
> same-coloured pair, and the same argument applies to the next round: the pair never
> moves. Since `Z` is isolated, the adversary confines it as in Lemma 3.3(a): if the rule
> for the view "no neighbour" prescribes a move, the adversary moves `Z` East in every
> round, so `Z` stays in its row and stays at distance `>= 2` from the pair; ...

(i) "the pair never moves" is not justified: after the flip the pair's view is the
*other* same-colour entry ("own `c'`, one neighbour of colour `c'"), whose rule is a
different table entry and may prescribe a move (`towards` - a swap; `away`; `perp`). The
four-case analysis of Error 7 is what is needed.
(ii) "`Z` ... stays at distance `>= 2` from the pair" is false in general: in a Type B
configuration the lone robot may be **on** the line of the pair or at distance `1` from
it (that is exactly the "travelling configuration" of Theorem 2 of the main report). What
is needed is that `Z` stays *non-adjacent* to the pair; if `Z` is on the line, the
adversary must move `Z` **away** from the pair along the line (not East), and it must
choose the direction `d` so that neither `z` nor `z+d` is adjacent to a member of the
pair - the argument of Lemma B of the colours report does this correctly.

### Error 9 (Section 6(b)): the two frozen states

The report writes:

> **The two frozen states** ... Here nothing moves in the current round. If no colour
> changes, the three robots never move again ... If some colour changes, the successor
> configuration is one of the S1, S3, S2 or B2 states analysed above ... If the cluster
> keeps not moving but its colours keep changing, then the colour configuration (three
> bits) takes only finitely many values, so it repeats; ...

The middle sentence is right (a colour change turns one of the three patterns into
another, and the successor is one of the states of Sections 5.1-5.6, whose analysis
covers all rules). But the last sentence presupposes that the robots keep not moving,
which is exactly what a colour change may destroy: if the *new* entry of a robot has a
moving rule, that robot moves and the cluster is no longer frozen. The two branches are
not exclusive, and the second branch ("the colours keep changing but the positions do
not") is only legitimate if the new entries also prescribe `Idle`.

**Correction.** Split into: (a) if the colours change and some robot's new entry
prescribes a move, the successor is a state of Sections 5.1-5.6 and the analysis
continues there (the round count then grows - see the remark on Theorem 2 below); (b) if
no robot moves, the colour configuration evolves deterministically on a finite set (the
eight colour configurations, since the view of a robot is determined by the positions and
the colours), so it is eventually periodic and the adversary repeats the cycle; the
positions never change and the visited set is three nodes.

### Error 10 (Theorem 2): the "at most four rounds" bound

The bound is correct for the analysis *as long as the rules keep their colours*, with one
presentational caveat: for the hand-off (v) the confinement is only *verified* after five
rounds (one round to reach the state `B2(to_W, perp, towards)` and then the four rounds of
the cycle), so the phrase "within at most four rounds one of the following holds" should
be replaced by something like "within at most four rounds the execution either becomes
illegal, reaches Type A, or enters a configuration from which the adversary confines the
cluster to a finite set of nodes (the confinement being certified by a cycle of length at
most four)".

More seriously, **as soon as colour actions are allowed, the four-round bound is not
established**:

* a frozen state whose colours change may leave the "frozen" regime and land in an
  S1/S3/S2/B2 state, which takes up to five further rounds to close (Error 9);
* a march whose colours change may land in an S2 state whose own successor is a march
  again, and so on; the report's own words are "the analysis of the same state applies
  again", which is an unbounded iteration unless one shows that the iteration terminates.

**Correction.** Either (i) add the hypothesis "every rule keeps its colour" to Theorem 2
- a hypothesis that is harmless for most of the intended use, but that the colours report
does *not* establish in general (its Lemmas E-H force several of the colour bits, while
the bits `pi(c_T)`, `rho'(c)` and `rho'''(c)` are still open according to the status
document) - or (ii) weaken the conclusion to
"in finitely many rounds the adversary reaches a fatal configuration or the travelling
configuration", and prove termination of the iteration (which is plausible: every step of
the iteration either reaches a terminal outcome of the tables, or enters one of the
hand-off states, or changes the colour pattern, and there are only finitely many colour
patterns - but this has to be written down).

Note also that the caveat of Theorem 2 ("unless the rule for the view 'own colour `c`,
one neighbour of colour `c`' is '`Idle` **and** change the colour'") is *not* the only
place where the colour actions enter: they enter the march and the frozen cases as well
(Errors 9 and 10). So the sentence "This is the single point at which the analysis of the
present file is conditional" is not correct as it stands.

### Error 11 (small slips in the verification paragraphs)

All of these are in the "verification" paragraphs, not in the tables; none of them changes
a conclusion, but each of them should be repaired.

| place | the report says | the correct statement |
|---|---|---|
| Lemma 5.3, `r = away`, `m = to_any` | "the three robots are then at distances `3, 3, 4`" | the distances are `3, 3, 6` (the positions are `K = (1,0)`, `W = (-2,0)`, `N = (1,3)`; the third distance is `3 + 3`). The conclusion (pairwise non-adjacent) is unaffected. |
| Lemma 5.3, `r = perp`, `m = to_any` | "the adversary sends `K` to `(0,0)` and lets `W` and `N` move to `(0,-1)` and `(0,1)`: a **collision**" | with those three moves there is **no** collision: the result is the straight cluster `W = (0,-1)`, `K = (0,0)`, `N = (0,1)`, which is the `S1` pattern of Lemma 5.1 (fatal). A collision *is* reachable (let `W -> (0,1)` and `N -> (0,1)`), so the tag `x` of the table is right; only the exhibited moves are wrong. |
| Lemma 5.6, `m = from_N`, `r = Idle`, `s = perp` | "the distances are `2, 3, 4`" | the distances are `2, 3, 3` (the positions are `K = (1,-1)`, `W = (0,0)`, `N = (2,1)`). The conclusion (Type A) is unaffected. |
| Section 5.7 (i) | "the rule `perp` gives `B*` (the pair `{M,E}` is in the column `x = 2` and the lone robot `W` is at perpendicular distance `3` from it)" | the pair `{M,E}` is in the column `x = 1` and the lone robot `W` is at perpendicular distance `2` from it - as the report's own text in Section 5.5 says. The tag `B*` is right. |
| Section 5.7 (iii) | "`B2(to_W, towards, Idle)` ... [is] illegal (a collision: the same-coloured end moves into the corner's node while the corner does not vacate it)" | it is a **swap**: the corner moves into the same-coloured end's node while the end moves into the corner's node. (Illegal either way, so the conclusion is right.) |
| Section 5.6, `m = from_W`, `r = perp`, `s = Idle` and `m = from_N`, `r = perp`, `s = Idle` | "the pair `{A,B}` is adjacent" | the report's robot names in these paragraphs are `W`, `K`, `N`; the pair is `{W,N}`. (A leftover from the author's script.) |
| Lemma 5.4, `r = perp`, `m = to_any` | "the adversary sends `K` to `(0,0)`, `W` to `(0,-1)` and `N` to `(2,1)`" | this choice has to be stated: with `W -> (0,1)` instead, the lone robot ends up on the line of the pair and the outcome is `B` (not `B*`). The tag `B*` of the cell is right for the stated choice. |

Two further points of presentation in the same paragraphs, where the report lists only the
"good" plays and not all of them:

* Lemma 5.5, `m = perp`, `r = Idle`, `s = perp` and `s = Idle`: besides the `A` play
  there is a play that gives a `B3` cluster (the ends the same colour) and a play that
  gives a `B2` cluster. The adversary picks the `A` play, so the tag is right, but the
  sentence "pairwise distances `2, 3, 3` or `2, 2, 2`: Type A" is not the whole story.
* Lemma 5.5, `m = towards_W`, `r = towards`: the outcome is a swap **and** (for
  `s = towards`) a collision between `W` and `E`; the report only mentions the swap.

### Error 12 (the `F` rows of the two tables): the report's "the cluster marches rigidly" is right, but one phrase should be tightened

The two `F` rows of the table of Lemma 5.5 (`m = towards_W, r = away, s = towards` and
its mirror) are genuine rigid marches: the successor configuration is the same state,
translated by one node, and the same three table entries apply. I checked this: the
successor's `W` uses the entry "own `c`, one neighbour of colour `c`" (the rule `away`),
the successor's `E` uses "own `c'`, one neighbour of colour `c`" (the rule `towards`),
and the successor's `M` uses "own `c`, two opposite neighbours of different colours" (the
rule "towards the same-coloured neighbour", which now points West). So the march
continues rigidly and the cluster stays in its row ✓. Nothing to correct here; I record
it because the report's Section 10 flags this kind of step as the risky one.

---

## 4. Where the proof is incomplete, and what would close it

1. **The cell `to_W / perp / Idle` of the table of Lemma 5.6** is handed off to a state
   that is not in Section 5.7. Closed by Error 1 (one extra round, ending in `B+`).
2. **The hand-off (vi)** is disposed of by an impossible move. Closed by Error 3 (a
   4-round cycle).
3. **Lemma 3.3(a), Lemma 3.3(b) and Lemma 3.4** need the repairs of Errors 4, 5 and 6
   (the "away from `Z`" choice; the same-side choice in the `(perp, perp)` case; and the
   induction over the rounds with the colour actions).
4. **Section 6(a)** needs the four-case analysis of Error 7 and the corrected confinement
   argument of Error 8; with them, the `B+` lines are fatal outright and Theorem 2's
   caveat can be dropped (or replaced by a citation of Lemma B of the colours report).
5. **Theorem 2's "at most four rounds"** needs either the hypothesis "all rules keep
   their colour" or a termination argument for the iteration of Error 10.
6. **Not in the scope of this report, but relevant:** the outcome of the Type B
   configurations that the analysis reaches (items (O2)-(O5) of the main report) is not
   touched here, and the report says so ✓ — this is the right division of labour.

## 5. A remark on the style of the report (in its favour)

The report is careful about exactly the things that went wrong in the reports before it:
it distinguishes the *moves* from the *colour actions* and isolates the latter in
Section 6; it records the two slips its own checker found; it states the residual case
(O3b) explicitly instead of hiding it; and it does not claim Statement S. The referee's
main complaint is not about the strategy but about a handful of local arguments in which
a "pairwise non-adjacent" or a "collision" is asserted where the geometry gives something
else. Every one of them is repairable in one or two sentences, and none of them affects
the tables' tags.

## 6. Recommendation

Take the report as correct in its classification, in its 144 outcome tags and in its
hand-off structure; apply the corrections of Section 3 above (in particular Errors 1 and
3, which change an argument and a cell, and Errors 4-6 and 10, which change the
statement of the general lemmas and of the theorem). After that, Theorem 2 of the report
is a correct and useful contribution to the chain, and the report can be cited by the
status document as closing item (O1) - with the caveat that Theorem 2's bound has to be
stated with the colour-action hypothesis (or with a weaker bound).

**Overall verdict: CORRECTION NEEDED (substantial but local). Confidence 75% that the
report as it stands is right, 90% that it is right after the corrections listed above.**
