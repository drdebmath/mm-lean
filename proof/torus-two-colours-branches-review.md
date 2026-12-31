# Referee report on `proof/torus-two-colours-branches.md`

Subject: the three open branches of the two-colour torus analysis (the *staircase*, the
side meeting with `tau(c_L) = perpendicular`, and the `I`-shape / roles-reversed branches),
together with the auxiliary lemmas (the same-coloured pair, the readings of the pair's
rules, the canonical `L` shape, the `I2` configuration, the two marches).

Referee: independent agent, 21 October 2026. Report checked: `proof/torus-two-colours-branches.md`
(about 1,360 lines). Context read first: `proof/torus-two-colours-status.md` (the map),
`proof/torus-two-colours-structural.md` (the model, Lemma 1, Theorems 1-5, with its four
referee corrections), `proof/torus-two-colours-structural-review.md` (the standard of care and
the kinds of error that were found there), `proof/torus-two-colours-cluster.md`,
`proof/torus-two-colours-meetings.md`, `proof/torus-two-colours-colours.md`.

**No search was used, and no output of any script is a step of any proof.** The computations I
ran are listed in Section 6; they only re-do the arithmetic of hand-written tables and
traces (positions, distances, colours, collisions, swaps). Where a table cell is wrong, the
correction is given by hand in the text.

---

## 1. Overall verdict

The **headline conclusions** of this report (the staircase is fatal; the side meeting with
`tau(c_L) = perpendicular` is fatal; the head-on meeting with the lone robot of the
trailer's colour is fatal; a `P` configuration whose lone robot has the trailer's colour is
fatal) are, in my judgement, **correct**. The **proofs as written**, however, contain a
handful of false claims, and two of them are in the load-bearing lemmas of the whole chain:

* **Lemma 2.2** (the same-coloured pair) has two false steps: the "away" bullet and the
  "`Idle`" bullet. Both are false as statements, with explicit counterexamples below.
* **Lemma 2.5** (the readings of the pair's rules) asserts, for seven of the sixteen
  readings, that "the configuration becomes the all-isolated one". That is false for **all
  seven** (Section 3.3). The conclusion of Lemma 2.5 is used in the chain of Section 8.
* The tables of Lemmas 5.1-5.3 contain **eight mislabelled cells** (mostly the label `P*`,
  which the report defines as "the lone robot is at perpendicular distance `>= 2` from the
  line of the pair", but which is used for configurations at perpendicular distance `1` or
  `0`). Every one of these cells is nevertheless fatal, but for a different reason than the
  one given.
* The **"Correction" note inside Theorem 6.1 is itself wrong**: it says that at the retreat
  "the trailer arrives first"; the leader arrives first, and the resulting `L` shape has the
  *leader* as its corner.
* **Theorem 7.4 does not analyse one of its own cases**: the `I` shape with the trailer in
  the middle and `c_Z = c_L` (in which the middle's rule is `rho'''`, not `rho''`).
* **Corollary 4.3** has a garbled case division (the corner of the `L` shape at a side
  meeting is always the arriving **leader**, so only one of its two sub-cases can occur).

None of these is fatal to the strategy; all of them have to be repaired before the report can
be quoted as a proof. I would not call this report "verified"; I would call it
"correct in its conclusions, with gaps in its proofs".

| item | verdict | reason |
|---|---|---|
| the model, Lemma 2.1 (the view types), (R1), (R2) | **VERIFIED** | restatements of Lemma 1 of the main report; the stabilisers and the orbits are right |
| Lemma 2.2 (a same-coloured pair is fatal) | **CORRECTION NEEDED** | the "away" bullet and the "`Idle`" bullet are both false (counterexamples in Section 3.1) |
| Remark 2.3 (this closes the caveat of the cluster report) | **CORRECTION NEEDED** | the observation about the two robots flipping together is right, but the closure of the cluster report's residual rests on Lemma 2.2, which is not proved |
| Lemma 2.5 (the readings of the pair) | **CORRECTION NEEDED** | the "all-isolated" claim is false in seven of the sixteen readings (Section 3.3) |
| Lemma 3.1 (the head-on meeting with the trailer's colour) | **VERIFIED** | all eight readings recomputed; the outcomes are as stated |
| Lemmas 4.1, 4.2 (the `P-line` and `P-off` configurations) | **VERIFIED** | the geometry and the confinement arguments are right |
| Corollary 4.3 (a `P` configuration with the trailer's colour is fatal) | **CORRECTION NEEDED** | the conclusion is right, but the case division is wrong (the corner is always the leader) |
| Lemma 5.1 (the canonical `L` shape, `sigma(alpha) = towards`) | **CORRECTION NEEDED** | three cells mislabelled; the conclusions survive |
| Lemma 5.2 (the canonical `L` shape, `sigma(alpha) = perpendicular`) | **CORRECTION NEEDED** | one cell mislabelled *and* mis-analysed (`B+` is really a `P-off` configuration) |
| Lemma 5.3 (the canonical `L` shape, `sigma(alpha) = away`) | **CORRECTION NEEDED** | three cells mislabelled; the conclusions survive |
| Lemma 5.4 (the `I2` configuration) | **VERIFIED** with two label corrections | the traces are right; two `P*` cells are `P-off`, and the successor is not exactly the state `diag` |
| Lemma 5.5 (the two marches) and its correction | **VERIFIED** | the correction is right: the `2x2` and the `2x3` block cycles exist with the rules as stated, and the visited set is then finite; the old traces are superseded but still printed |
| Remark 5.6 (the `gcd` hypothesis) | **VERIFIED** (now unnecessary) | the final report's Lemma 2 removes it |
| Theorem 6.1 (the side meeting with `tau(c_L) = perpendicular`) | **CORRECTION NEEDED** | the conclusion is right, but the "Correction" note has the geometry backwards |
| Remark 6.2 (the two readings of the colour bit) | **CORRECTION NEEDED** | follows the same wrong geometry as Theorem 6.1 |
| Lemma 7.2 (the geometry of the staircase) | **VERIFIED** with one correction | the 4-round cycle is right; the "if and only if" about the region `R` is false |
| Lemma 7.3 (the staircase without interference) | **VERIFIED** | the confinement argument is right |
| Theorem 7.4 (the staircase is always fatal) | **CORRECTION NEEDED** | one of the four cases is not analysed; two sub-cases are misidentified (all fatal anyway) |
| Section 8 (the reduction) | **CORRECTION NEEDED** | the chain is the right one, but step 3 depends on Lemma 2.5 and step 2 on the cluster report's conditional Theorem 2; step 4 omits Theorem 6.1 |
| Section 9 (the residuals) | **VERIFIED** | item 1 (the bits) is indeed the only residual, and the final report closes it *if* its own import holds |

**Confidence.** That the three branches are fatal, and that the four headline conclusions of
the report are correct: **about 85%**. That the proofs as written establish them: **about
50%** (the geometric parts are solid; the two lemmas that carry the chain, Lemma 2.2 and
Lemma 2.5, have false steps). That the strategy (reduce every correct algorithm to a rigid
travelling pattern and close the remaining branches by hand) is the right one: about 85%.

---

## 2. The model and the notation (Sections 1 and 2)

**VERIFIED.** The model is the one of the main report (FSYNC, visibility 1, `D_4`-equivariant
rule table attached to the view, colour action attached to the same entry, exclusivity: no
collision, no swap). Lemma 2.1 is Lemma 1 of the main report with `Idle` added; the
stabiliser sizes and the orbits are right, and I re-checked the two that matter here
("one neighbour" -> `{d}`, `{-d}`, `{the two perpendicular}`; "two perpendicular neighbours of
different colours" -> the move is forced).

(R2) ("a robot's rule is determined by its own colour and the colours of its neighbours, not
by its role") is the hinge of the whole file and it is **correct**: the rule table is
attached to the view, and the view contains the robot's own colour and the colours of the
occupied neighbours. Everything in Sections 3-7 uses (R2) correctly.

One remark: the report says (Section 2.3) that it uses "**Lemma 3.3(b) of the cluster
report**: a `P` configuration ... in which the lone robot is at perpendicular distance `>= 2`
from the line of the pair is fatal". This is accurate as a statement of the imported lemma,
but it is worth flagging that a `P` configuration in the sense of Definition 2.4 has the
lone robot at perpendicular distance `0` or `1` (by Theorem 2, Part 4 of the main report),
so Lemma 3.3(b) can never be applied to a `P` configuration *as such*; it applies only to
*successor* configurations in which the lone robot has moved away. The report uses it that
way, but the label `P*` in the tables of Section 5 is then read as "a `P` configuration whose
lone robot has been pushed to perpendicular distance `>= 2`". Several cells are labelled
`P*` although the perpendicular distance is `1` or `0` (Section 3.4).

---

## 3. The errors

### 3.1 Lemma 2.2 (the same-coloured pair) — two false steps

**Lemma 2.2** states: let `{A,B}` be an adjacent pair of the **same** colour `c` and let `Z`
be adjacent to neither; then PTE fails, whatever `tau(c)` is and whatever the colour actions
are. The key observation (the two robots have the same view type, hence the same rule *and*
the same colour action, so they always change colour together) is **correct and important**,
and it is the right way to close the caveat of the cluster report's Lemma 3.4. Two of the
four bullets, however, are false.

**(a) The "away" bullet.** The report writes:

> * *away*: they move apart to distance 2; `Z` is adjacent to neither of them, so the
>   configuration becomes the all-isolated one: fatal by Theorem 1.

The claim "`Z` is adjacent to neither of them [after the move]" is false. Counterexample on
the `6 x 6` torus: `A = (0,0)`, `B = (1,0)` (both of colour `c`), `Z = (-2,0)` (the other
colour). `Z` is adjacent to neither `A` (distance 2) nor `B` (distance 3), so the
hypothesis holds. With `tau(c) = away`, `A -> (-1,0)` and `B -> (2,0)`, and `Z = (-2,0)` is
now **adjacent to `A`**: the successor is a `P` configuration (the pair `{A',Z}`, of
different colours, with the lone robot `B'` isolated on the line), not the all-isolated
configuration. (Arithmetic re-checked with the script of Section 6; the same happens for
`Z = (3,0)`, `Z = (2,1)`, `Z = (-1,1)`.)

*Corrected statement.* With `tau(c) = away` the pair separates to distance 3 and the successor
is either (i) the all-isolated configuration (fatal by Theorem 1), or (ii) a `P`
configuration whose adjacent pair is `{A',Z}` or `{B',Z}`. In case (ii) the new pair is
either same-coloured (then the lemma applies again, and the recursion has to be closed) or
differently coloured (then the configuration is fatal by Lemma 2.5 together with the chain of
Section 8). The report's proof does not supply either of these two continuations, so the
bullet is a gap, not a proof.

**(b) The "`Idle` without a colour change" bullet.** The report writes:

> * `Idle` **without** a colour change: the pair never moves; `Z` is isolated, so
>   `pi(c_Z)` applies: ... if it prescribes a move, the adversary moves `Z` East in every
>   round, so `Z` stays in its row, at distance `>= 2` from the (stationary) pair ...

This is false twice over. (i) "East" is not a direction that keeps `Z` away from the pair in
general: the pair may be West or East of `Z`. (ii) Even when it is, `Z` laps the torus: on
the `6 x 6` torus with the pair at `(0,0),(1,0)` and `Z` at `(5,1)` (which is adjacent to
neither: distances 2 and 3), one East step puts `Z` at `(0,1)`, **adjacent to `A`**. From
that moment the two robots of the pair no longer have the same view (`A` now sees two
occupied neighbours, so its rule is no longer `tau(c)` but a `V2p` entry), so "the pair
never moves" is no longer true and the whole bullet collapses. (Arithmetic re-checked with
the script of Section 6.)

*Corrected statement.* The pair does not move as long as `Z` stays non-adjacent to it. The
adversary must therefore keep `Z` away from the pair's **line**, not merely in its row:
move `Z` in the direction **perpendicular to the line of the pair and away from it**. Then
`Z`'s distance from the line grows, `Z` never becomes adjacent to the pair, the pair's rule
stays `tau(c) = Idle`, and the visited set is contained in the pair's two nodes together
with `Z`'s row (or column) - a proper subset of `T` because `C, R >= 4`. (If `pi(c_Z) =
Idle`, `Z` is frozen and the visited set is three nodes.) With this repair the bullet is
correct.

**(c) The "perpendicular" bullet** ("the adversary makes them diverge; again the all-isolated
configuration") is *not* automatic for an arbitrary position of `Z`, but it is repairable:
the adversary has two choices of sides, and they cannot both be bad. With `A = (0,0)`,
`B = (1,0)`, the two diverging choices are `A -> (0,1), B -> (1,-1)` and
`A -> (0,-1), B -> (1,1)`; a single `Z` that is adjacent to a node of the first choice is
never adjacent to a node of the second (the two sets of "bad" positions are disjoint for
`C, R >= 6`), so the adversary can always pick the good side. The report should say this.

**(d) The "`Idle` with a colour change" bullet** (both robots flip to `c'` and the rule
`tau(c')` now applies) is the right idea and is the right way to close the cluster report's
caveat; but it delegates to the previous bullets, which are the two that are wrong. So the
closure of the cluster report's residual - the thing this lemma exists for - is not
established.

**What is still missing after (a)-(d).** The recursion of bullet (a) and of the
"`Idle` + flip" case can produce *another* same-coloured adjacent pair with an isolated third
robot, in a configuration where all three robots may even have the same colour (if the pair
flipped onto the colour of `Z`). A proof has to show that this recursion terminates (or
otherwise that the visited set is confined). The report has no such argument. Note that the
colours report's Lemma B does close the case in which **both** `tau(1)` and `tau(2)` are
"`Idle` + change the colour" (the regime of the standard chain), but that is not the general
statement Lemma 2.2 claims, and the general statement is exactly what the final report needs
(Section 3.6 below).

### 3.2 Lemma 2.2's Remark 2.3

The remark is right that the cluster report's Lemma 3.4 misdescribes the exceptional case
("the pair then stays in place with two different colours"): the two robots have the same
view, hence the same colour action, hence they flip together and the pair stays
same-coloured. **But** the remark's last sentence ("Lemma 2.2 closes the case, and with it
the last conditional of Theorem 2 of the cluster report") does not follow, because Lemma 2.2
is not proved (Section 3.1). The colours report's Remark 5.2 says the same thing in a
careful form: the conditionality of the cluster report is removed *in the regime of the
standard chain* (both `tau` rules "`Idle` + flip"), and **not** in general. That is the
statement that is actually available in the repository today.

### 3.3 Lemma 2.5 (the readings of the pair) — the "all-isolated" claim is false

Lemma 2.5 claims that in a `P` configuration the pair's rules are a rigid march or the
staircase, "and every other reading is fatal", and it proves the last part by asserting, for
seven of the sixteen readings,

> the two robots end up at distance `>= 2` from each other, and `Z` is adjacent to neither
> of them (it is isolated in a `P` configuration), so the configuration becomes the
> all-isolated one: fatal by Theorem 1.

The parenthetical "(it is isolated in a `P` configuration)" is about the configuration
*before* the round; after the round `Z` may well be adjacent to one of the two robots. My
script (Section 6) enumerates the eight readings in which the pair separates, for eight
positions of `Z`, and finds a legal non-isolated successor in **every one** of the seven
readings the report lists:

| reading | a counterexample (`Z` at) | the successor |
|---|---|---|
| (away, away) | `(-2,0)` | `P` with a **same-coloured** pair, the lone robot on the line |
| (away, perpendicular) | `(-2,0)` | `P` with a same-coloured pair, the lone robot at perpendicular distance 1 |
| (away, Idle) | `(-2,0)` | `P` with a same-coloured pair, the lone robot on the line |
| (perpendicular, Idle) | `(-2,0)` | `P` with a same-coloured pair, at perpendicular distance 1 |
| (Idle, away) | `(3,0)` | `P` with a differently coloured pair, the lone robot on the line |
| (Idle, perpendicular) | `(2,1)` | `P` with a differently coloured pair, at perpendicular distance 1 |
| (perpendicular, perpendicular) | `(-2,0)` | `P` with a differently coloured pair, at perpendicular distance 1 |

(The readings `(towards,towards)` (a swap), `(towards,Idle)` and `(Idle,towards)` (a
collision) are correct as stated, and `(both Idle)` needs the repair of Section 3.1(b).)

*Corrected statement.* The conclusion of Lemma 2.5 (a `P` configuration whose pair's rules
are neither a rigid march nor the staircase is fatal) is plausible and is what the chain
needs, but the proof has to replace the "all-isolated" sentence by an argument about the
successor: the successor is either the all-isolated configuration (fatal by Theorem 1), or a
`P` configuration - with a same-coloured pair (then Lemma 2.2 applies, with the gaps of
Section 3.1) or with a differently coloured pair (then one has to re-enter the analysis of
Lemma 2.5 with a *different* pair of table entries). That recursion needs a termination
argument, which the report does not give. A cheap way to make progress: note that in the
successor the lone robot is at distance `>= 2` from *both* members of the new pair (this is
automatic), and that the perpendicular distance from the new pair's line is `0`, `1` or `>= 2`;
in the last case the cluster report's Lemma 3.3(b) applies and the case is closed at once.
That still leaves the `0` and `1` cases.

### 3.4 The tables of Lemmas 5.1, 5.2, 5.3 — eight mislabelled cells

I re-derived all 60 cells of the three tables with a fresh script (Section 6). The *outcomes*
the report lists are right in every cell except two (see below), but the *labels* are wrong
in eight cells, and in three of them the label is the only justification given.

The label `P*` is defined by the report as "a `P` configuration in which the lone robot is at
perpendicular distance `>= 2` from the line of the pair", and it is justified by the cluster
report's Lemma 3.3(b). In the following cells the lone robot is at perpendicular distance
`1` (or `0`), so Lemma 3.3(b) does **not** apply and the justification collapses:

| lemma | cell | the report says | what the successor actually is |
|---|---|---|---|
| 5.1 | `from_B`, `tau = away` | `P*` | `P`-**line**: the pair is in the column `x = 0` and the lone robot is on that column, at distance 2 along it |
| 5.1 | `from_A`, `tau = perpendicular` | `P*` | `P`-**off** (perpendicular distance 1) - and the *other* outcome of the same cell is the canonical `L` shape again (a self-loop) |
| 5.1 | `from_B`, `tau = perpendicular` | `P*` | one outcome `P`-**off**, the other `P`-distant |
| 5.2 | `from_A`, `tau = Idle` | `B+` | `P`-**off** with a *differently coloured* pair (the arithmetic in the verification is wrong: the corner at `(1,0)` and the `gamma`-arm at `(0,1)` are at distance 2, not adjacent) |
| 5.3 | `to_A`, `tau = perpendicular` | `P*` | `P`-**off** (the other outcome is the canonical `L` shape again) |
| 5.3 | `from_A`, `tau = Idle` | `B+` | the **all-isolated** configuration (again the verification's arithmetic is wrong: the corner at `(1,0)` and the `gamma`-arm at `(0,1)` are at distance 2) |
| 5.3 | `to_A`, `tau = Idle` | `P*` | `P`-**off** |
| 5.1 | `from_B`, `tau = Idle` | `I2` | `I` with the **two ends** of the same colour (`I+`) - the final report's Remark 6.1 finds this one too |

**All eight cells are nevertheless fatal**, and I checked the reasons:

* the `P`-**line** cells are closed by the report's own Lemma 4.1 (the pair marches away from
  the lone robot, so the visited set is contained in the line);
* the `P`-**off** cells are closed by Lemma 2.5 + Lemma 4.2 + the chain of Section 8 (the
  pair is either a rigid march - and then it meets the lone robot - or the staircase, which
  is fatal by Theorem 7.4, or the reading is fatal outright). In the cells of Lemma 5.1 and
  Lemma 5.3 the `alpha`-arm's rule is *towards* resp. *away*, so by Lemma 2.5 the only
  surviving reading of the second `sigma` is the one that makes the pair march, and the chain
  applies; in the cell of Lemma 5.2 the `alpha`-arm's rule is *perpendicular*, so the only
  surviving reading is the staircase (Theorem 7.4);
* the two `L`-shape self-loops (the cell `from_A` / `tau = perpendicular` of Lemma 5.1 and
  the cell `to_A` / `tau = perpendicular` of Lemma 5.3) are a new observation: the successor
  is the *same* state translated by one node, so the adversary can let the cluster march
  along a row for ever - the visited set is then contained in two rows, a proper subset of
  `T`. That is a cleaner refutation than the one the report gives;
* the `I+` cell is fatal by Theorem 6.1 of the meetings report (the final report's Remark
  6.1 says this);
* the two cells whose correct label is `iso` are fatal by Theorem 1 of the main report.

*Recommendation.* Replace the labels `P*` in those cells by the correct description and give
the corresponding justification (one line each). Also fix the two wrong arithmetic statements
in the verifications of the cells `from_A` / `tau = Idle` of Lemmas 5.2 and 5.3 (the corner
and the `gamma`-arm are at distance 2, so they are *not* adjacent).

### 3.5 Theorem 6.1 and Remark 6.2 — the "Correction" note has the geometry backwards

The report's "Correction" note inside Theorem 6.1 reads:

> (Correction: the first version of this proof said that the *leader* arrives at the foot of
> the perpendicular first. The leader is in front of the trailer when the pair marches South,
> so the trailer arrives first, and the arms of the resulting `L` shape are the leader and
> the lone robot.)

The sentence is self-contradictory ("the leader is in front ... so the trailer arrives
first") and the conclusion is wrong. In the retreat case the configuration after the meeting
round is `T` at `(x0,0)`, `L` at `(x0,-1)`, `Z` at `(x0+-1,1)`: the pair is in the column
`x = x0` and marches **South**, with `L` one step *ahead* (South) of `T`. A leader that is
ahead arrives at a given row **first**. So the first moment at which `Z` is adjacent to the
pair is when `L` stands at `(x0,1)` (and `T` at `(x0,2)`), and the configuration is an `L`
shape whose **corner is the leader `L`**, with the arms the trailer `T` (South) and the lone
robot `Z` (East/West).

*Corrected statement.* In the retreat case:
* if `Z` has colour `c_T` (the colour bit of `tau(c_L)` on), the two arms have the **same**
  colour -> fatal by Theorem 5.1 of the meetings report;
* if `Z` has colour `c_L`, the shape is the canonical `L` shape of Definition 5.1 with
  `gamma = c_L`, the `alpha`-arm the **trailer** `T` (rule `sigma(c_T) = towards`) and the
  `gamma`-arm `Z` (rule `tau(c_L) = perpendicular`), i.e. the cell `(towards, perpendicular)`
  of the table of Lemma 5.1 - **not** the cell `(away, perpendicular)` of Lemma 5.3 that the
  report cites. The five readings of the corner's rule are all fatal: `to_A` is a swap,
  `to_B` is the state `diag` (fatal by the final report's Lemma 2), `from_A` and `from_B`
  are the `P`-off / `P`-distant cells of Lemma 5.1, and `Idle` is a collision.

Remark 6.2 has to be corrected with it: with the bit on, the retreat case ends in an `L`
shape **whose arms have the same colour** (Theorem 5.1 of the meetings report), not in "the
canonical `L` shape with `sigma(alpha) = away`".

The second case of Theorem 6.1 (the leader moves North into the lone robot's node) is
**correct as written**, and it is the case that produces the state `diag` (the corner moved
*towards* the `gamma`-arm, so `rho(c_L)` = towards the colour-`c_L` neighbour) - which the
final report's Lemma 2 closes without the `gcd` hypothesis. Good.

### 3.6 Corollary 4.3 — the case division is garbled

Corollary 4.3 (a `P` configuration whose lone robot has the trailer's colour is fatal) is
correct, but its proof divides the side meeting into "the arriving member is the trailer"
and "the arriving member is the leader". The arriving member is **always the leader**: the
pair marches rigidly and the leader is one step ahead, so it reaches the row/column of the
lone robot first, and the corner of the resulting `L` shape is the arriving member. Hence
only the second sub-case can occur, and it is the right one: the corner is the leader `L`
(colour `c_L`) and the arms are the trailer `T` and the lone robot `Z`, **both of colour
`c_T`** - the two arms have the same colour, so the meeting is fatal by Theorem 5.1 of the
meetings report.

The report's first sub-case ("the arriving member is the trailer ... the corner is the leader
`L`, the `alpha`-arm is the trailer `T` ... fatal by Lemma 5.1") is vacuous *and*
internally inconsistent (it calls the trailer the `alpha`-arm and the leader the corner in
one sentence). The citation "fatal by Lemma 5.1" is also the wrong lemma for that (vacuous)
case; the state it describes, if it existed, would be the cell `(away, ...)` of Lemma 5.3.

### 3.7 Lemma 7.2 — the "if and only if" about the region `R`

Lemma 7.2 says: "the third robot `Z` is adjacent to the pair at some time `t` **if and only
if** `Z` lies in the `4 x 4` region `R = {-1,0,1,2} x {-1,0,1,2}`", and justifies it with
"the neighbours of the four nodes of `B` are the sixteen nodes of `R`". The union of the
*closed* neighbourhoods of the four nodes of `B` is **twelve** nodes, not sixteen; e.g.
`Z = (2,2)` lies in `R` but is adjacent to no node of `B` and never interferes. The "only if"
direction is therefore false.

*Corrected statement.* `Z` is adjacent to the pair at some time iff `Z` lies in the union of
the closed neighbourhoods of the four nodes of `B` (twelve nodes), which is contained in `R`.
Only the containment in `R` is used (in Lemma 7.3, where the adversary keeps `Z` outside
`R`), and that is correct: the complement of `R` is connected and one node thick for
`C, R >= 6`, so the adversary can keep `Z` there and oscillate it between two nodes.

The 4-round cycle of the pair inside `B` is **VERIFIED** by hand and by the script:

```
t=0  T=(0,0)  L=(1,0)
t=1  T=(1,0)  L=(1,1)      (the leader steps North)
t=2  T=(1,1)  L=(0,1)      (the leader steps West)
t=3  T=(0,1)  L=(0,0)      (the leader steps South)
t=4  T=(0,0)  L=(1,0)      (the leader steps East)
```

and at each round exactly one of the leader's two perpendicular options keeps the pair inside
`B`, so "the sideways choices are then forced if the pair is to stay inside `B`" is right.

### 3.8 Theorem 7.4 — one case is not analysed, two outcomes are misidentified

Theorem 7.4 (the staircase is always fatal) is the right strategy, but the enumeration of the
interference configurations has three defects.

**(a) The `I` shape with the trailer in the middle and `c_Z = c_L` is not analysed.** The
report writes: "The middle's rule is `rho''(c_T)` (its two opposite neighbours have different
colours)". That is true only when `c_Z = c_T`. When `c_Z = c_L` (so `Z` and the leader `L`
have the same colour), the middle `T` sees two opposite neighbours **of the same colour**, so
its rule is `rho'''(c_T)` - a different table entry, whose move is "any of the four
directions" (the adversary's choice), and the four readings of `rho''` that the report
enumerates do not apply. The report's bullet does mention the two possibilities for the
*West end* ("`tau(c_T)` if `c_Z = c_T` and `sigma(c_L) = perpendicular` if `c_Z = c_L`"), so
the omission is of the middle's rule.

*Repair.* In the sub-case `c_Z = c_L` the adversary sends both ends North (both apply
`sigma(c_L) = perpendicular`), and then the middle's move decides: `Idle` gives the
all-isolated configuration, North gives the `I` shape with the two ends of the same colour
(fatal by Theorem 6.1 of the meetings report), and East/West give a `P` configuration with a
differently coloured pair (fatal by Lemma 2.5 + the chain). So the sub-case is fatal, but the
report does not say so. (The repository's own checker confirms that the all-isolated
configuration is among the outcomes of that cell.)

**(b) Two outcomes are misidentified** in the bullet "`I` shape, the leader in the middle",
sub-case `c_Z = c_L`:

* the report says that if the middle moves "towards the lone robot" and the lone robot's rule
  is *perpendicular*, "the result is the canonical `L` shape with `sigma(alpha) = towards`
  (Lemma 5.1)". The actual successor is: the middle `L` at `(x+1,0)`, the lone robot `Z` at
  `(x+1,1)`, the trailer `T` at `(x-1,0)`. The adjacent pair is `{L,Z}`, both of colour
  `c_L`, and the trailer is isolated at distance 2 from it: a **same-coloured pair with an
  isolated third robot** (`B+`), not an `L` shape. Fatal by Lemma 2.2 (or, more directly,
  by the cluster report's Lemma 3.3(a), since the lone robot is at perpendicular distance 2
  from the pair's line).
* the report says that if the middle moves *perpendicular* and the lone robot stays put,
  "the result is the canonical `L` shape with `sigma(alpha) = towards` (Lemma 5.1, cell
  `diag`)". The actual successor is: the trailer `T` at `(x,0)`, the middle `L` at `(x,1)`,
  the lone robot `Z` at `(x+1,0)` - an `L` shape whose corner is the **trailer** and whose
  two arms (`L` and `Z`) have the **same colour** `c_L`: fatal by Theorem 5.1 of the meetings
  report, not by Lemma 5.1's cell `diag`.

Both misidentifications are harmless for the conclusion (every outcome listed is fatal), but
they are exactly the kind of "a pattern that looks like a pattern" slip the status document
warns about, and they should be corrected.

**(c) The `L`-shape bullets are correct**: the corner is the arriving member, and the report
applies the right table (Lemma 5.1 when the `alpha`-arm's rule is *towards*, Lemma 5.2 when
it is *perpendicular*), with the arms-equal case discharged by Theorem 5.1 of the meetings
report. The `I`-shape bullets are the ones with the defects above.

### 3.9 Minor items

* **Lemma 3.1**: the distances "3, 3 and 4" (and "2, 2 and 4") are the distances on the
  infinite grid; on the torus they are "3, 3 and 2" resp. "2, 2 and 2". The conclusion (all
  pairwise distances `>= 2`, i.e. the all-isolated configuration) is unaffected. The eight
  readings were recomputed and are exactly as the report says.
* **Lemma 5.4**: the traces are right. Two corrections: the two `P*` cells ("`tau(gamma) =
  away`" and "`tau(gamma) = perpendicular`, the lone robot at `(-1,1)`") are `P`-**off**, not
  `P*`; and the successor in the last bullet is not "the state `diag`" but the *column* of
  Lemma 5.1's table with `tau(gamma) = perpendicular` and `sigma(alpha) = towards`, with the
  corner's rule still unknown (the five readings are all fatal, one of them being `diag`).
* **Lemma 5.5 and its correction**: the correction is **right**. The `2 x 2` cycle of the
  `diag` state (period 4, four nodes visited) and the `2 x 3` cycle of the `march` state
  (period 8, six nodes visited) really exist with the rules as stated, every round is legal
  (no collision, no swap), and the visited set is then finite on **every** torus - so the
  `gcd(C, R) >= 3` hypothesis of Remark 5.6 is indeed unnecessary. The final report proves
  both cycles in full (Lemmas 2 and 3); the branches report's own proof section still prints
  the two old traces (the diagonal march, and the "rigid Westward march" whose trace is
  wrong from round 3 on: after round 3 the corner is at `(0,1)`, not at `(4,1)`). The old
  statements should be marked as superseded in the text itself, not only in the correction
  note, because a reader of Lemma 5.5 alone would read a false statement.
* **Section 8, step 4**: "If it has the leader's colour, the meeting is the standard side
  meeting, and the only surviving pattern is the spacing-3 pattern (Theorems 7.1 and 8.1 of
  the meetings report)". This omits the branch in which the same-colour rule is
  *perpendicular* - the branch that this very report closes in Theorem 6.1. The final
  report's chain (its Section 8, step 4) mentions it; the branches report's chain should as
  well.
* **Section 8, step 3**: "In a `P` configuration the pair's rules are either a rigid march or
  the staircase (Lemma 2.5)". This link inherits the gap of Section 3.3.
* **Section 8, step 2**: "A cluster configuration is fatal or reaches the travelling
  configuration within four rounds (Theorem 2 of the cluster report)". This link inherits the
  conditionality discussed in Section 3.2: the cluster report's Theorem 2 is unconditional
  only in the regime in which both `tau` rules are "`Idle` + change the colour" (the colours
  report's Remark 5.2). The branches report intends to remove that conditionality with
  Lemma 2.2; as it stands, it has not.

---

## 4. Where the proof is incomplete (exact gaps)

| # | gap | what would close it |
|---|---|---|
| G1 | Lemma 2.2, the "away" bullet: the successor need not be the all-isolated configuration | a case analysis of the successor `P` configuration, with a termination argument for the recursion into "another same-coloured pair" (including the case in which all three robots end up with the same colour) |
| G2 | Lemma 2.2, the "`Idle`" bullet: the prescription "move `Z` East" does not keep `Z` away from the pair | move `Z` perpendicularly away from the pair's line (then the visited set is two nodes plus one row/column) - a one-line repair, but it must be made, because the pair's rule changes as soon as `Z` becomes adjacent |
| G3 | Lemma 2.5: the "all-isolated" claim in seven of the sixteen readings | as G1, plus the treatment of the `P`-off successor (Lemma 2.5 + Lemma 4.2 + the chain) |
| G4 | Theorem 7.4: the `I` shape with the trailer in the middle and `c_Z = c_L` | the repair of Section 3.8(a) (two or three lines) |
| G5 | the tables of Lemmas 5.1-5.3: the labels `P*` in eight cells | relabel and re-cite (Section 3.4); the `P`-off cells need the chain, the `P`-line cells need Lemma 4.1 |
| G6 | the closure of the cluster report's residual (Remark 2.3) | either a proof of the general version of the colours report's Lemmas B-D (the same-coloured pair/cluster with arbitrary bits, which the colours report explicitly declines to prove), or a restriction of the chain to the regime in which both `tau` rules are "`Idle` + flip" - which is what the colours report's Remark 5.2 actually establishes |

**The gap G1/G6 is corroborated and a repair is proposed elsewhere.** The referee of the
cluster report (`proof/torus-two-colours-cluster-review.md`, written in parallel with this
one) finds the same gap in the cluster report's Section 6(a) - the "the pair never moves"
sentence does not follow from the flip, and the prescription "move `Z` East in every round
... stays at distance `>= 2` from the pair" is false in general, because in a Type B
configuration the lone robot may be *on* the line of the pair or at distance `1` from it -
and proposes the repair: a four-case analysis of the *other* same-colour rule (`Idle` /
`towards` / `away` / `perp`), which makes the cluster report's Theorem 2 unconditional.
That four-case analysis is precisely what Lemma 2.2 needs here (its bullets "away",
"perpendicular" and "`Idle` with a colour change"), so the two reports can be closed
together. I have not checked that repair myself.

---

## 5. The recursive structure (the brief's item 5)

I checked every cross-reference between the states of this report and the states of the other
reports.

* The state `diag` of Lemma 5.5(a) is the cell "corner `to_B`, `tau(gamma) = perpendicular"
  of Lemma 5.1's table, with `sigma(alpha) = towards`: **correct** - and the final report's
  Definition 2.2 uses exactly the same three rules (`sigma(alpha)` = towards, `tau(gamma)` =
  perpendicular, `rho(gamma)` = towards the `gamma`-arm), so the two reports agree on what
  the state is.
* The state `march` of Lemma 5.5(b) is the cell "corner `to_A`, `tau(gamma) = towards" of
  Lemma 5.2's table, with `sigma(alpha) = perpendicular`: **correct**, and again the same as
  the final report's Definition 2.2.
* Lemma 5.4's `I2` configuration has a successor in the state `diag`: **correct up to the
  precision noted in Section 3.9** (the successor is the column of Lemma 5.1's table with
  `tau(gamma) = perpendicular`; its `to_B` cell is `diag`).
* Theorem 6.1's second case produces the state `diag`: **correct** (the corner's rule is
  "towards the `gamma`-arm", because the leader moved into the lone robot's node).
* Theorem 7.4's cases are discharged by Lemmas 5.1 and 5.2 of this report and by Theorem 5.1
  and Theorem 6.1 of the meetings report: **correct**, subject to Sections 3.4 and 3.8.
* **No state is left unanalysed** in the sense of a *missing case* of the case analysis,
  except the one in G4 (Theorem 7.4, `I` shape with `c_Z = c_L` and the trailer in the
  middle), which is a *sub-case* that the report's own bullet implicitly assumes away.

---

## 6. The checks I ran

All of them are arithmetic only; none of them is a step of any proof.

1. **The repository's own checker** `search/torus-two-colours-branches/check_branches.py`
   (read, then run as published; output in `out_6x6.txt`): the staircase's 4-round cycle,
   the eight readings of the head-on meeting of Lemma 3.1, the one-round outcomes of the
   canonical `L` shape for all 40 states, the side meeting of Theorem 6.1 (both branches of
   the leader's move), and the six interference configurations of the staircase. It agrees
   with the report on the outcomes and is the source of two of my findings (the staircase
   sub-case (b) of Section 3.8 and the `P`-off labels).
2. **My own checker** (written for this review, in a temporary directory, not in the
   repository): it implements the model of Section 1 directly - the six view types, the
   colour-relative rules, the adversary's choices, the collision and swap tests - and it
   classifies a successor more finely than the report does (`P`-line / `P`-off /
   `P`-distant, `I` with the ends-same or the middle-and-end-same pattern, `L` with the
   arms-same or the canonical pattern, and whether the `P` pair is rigid). With it I
   re-derived:
   * the 60 cells of the tables of Lemmas 5.1, 5.2 and 5.3 (Section 3.4);
   * the 16 readings of Lemma 2.5, for eight positions of the lone robot (Section 3.3);
   * the counterexamples to Lemma 2.2 (Section 3.1);
   * the bit bookkeeping of the eight readings of each of the two states of the final report
     (cross-check with that report's own script).
3. **Hand traces**: the staircase's 4-round cycle (Lemma 7.2), the retreat case of
   Theorem 6.1, the side-meeting geometry of Corollary 4.3, the `2 x 2` and `2 x 3` cycles
   of the final report's Lemmas 2 and 3, and the two 2-cycles of the reading `(1,1,0)`.
4. **Reading against the imported reports**: the cluster report's Theorem 2 and its Section
   6, the meetings report's Theorems 5.1, 6.1, 7.1, 7.2, 8.1, 8.2, the colours report's
   Lemmas A, B, E, F, G, H and its Remarks 5.1, 5.2, 7.3.

---

## 7. Overall verdict and confidence

The report does what it says it does *strategically*: it identifies the three branches that
were left open, it recognises that the "same-colour rule" is a table entry and not a role
(the observation (R2) and Lemma 2.2's key point), and it reduces the staircase to a `2 x 2`
block, which is the right geometric picture. The two corrections that the final report
credits to it (the `2 x 2` and the `2 x 3` block cycles) are genuine improvements.

As a **proof**, however, it is not finished: two of its lemmas (2.2 and 2.5) contain false
statements that are load-bearing for the chain, eight table cells carry the wrong
justification, one case of Theorem 7.4 is missing, and the "Correction" note of Theorem 6.1
introduces an error where it meant to remove one. All of these are repairable, and I have
indicated the repair for each; the two that need real new mathematics are G1/G3 (the
recursion into a further `P` configuration) and G6 (the closure of the cluster report's
residual in the regime of arbitrary bits).

**Confidence that the three branches and the four headline conclusions are correct: 85%.**
**Confidence that the proofs as written establish them: 50%.**
**Confidence that, after the repairs listed here, the file will be a sound link of the
chain: 80%.**

I recommend that the main session apply the corrections in Section 3 and Section 4, and that
the two load-bearing gaps (G1/G3 and G6) be treated as a single new item: *the general
statement that a same-coloured adjacent pair with an isolated third robot is fatal, for
arbitrary readings of `tau` and arbitrary colour actions*. The colours report's Section 9,
item 4 names that item; this review says that it is the same item and that it is still open.
