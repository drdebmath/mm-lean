# Referee report on `proof/torus-two-colours-colours.md`

Subject: item (O3b) of `proof/torus-two-colours-structural.md` - the
colour-change bits attached to the rules, and the parity obstruction on the
bit of the "alone" rule.

Referee: independent agent, 20 October 2026. Report checked:
`proof/torus-two-colours-colours.md` (about 950 lines).

**Dependencies read first (as instructed):** `proof/torus-two-colours-structural.md`
(the model, Lemma 1, Theorems 1-5, with the four "Correction" notes),
`proof/torus-two-colours-structural-review.md` (the standard of care),
`proof/torus-two-colours-cluster.md` (Lemmas 3.1-3.4, 5.1-5.6, Section 6),
`proof/torus-two-colours-meetings.md` (items (O2), (O3a), (O4)), and
`proof/torus-two-colours-status.md` (the map of the chain).

**No computer search was used.** One small script
(`/private/var/folders/.../opencode/referee_meetings.py`, about 200 lines, a few
seconds on one core) re-does the *arithmetic* of four hand-written items: the
collision of Lemma A, the standard chain over two full cycles with the colours
tracked, the number of rounds in which the lone robot is alone, and the
positions of Lemma 5.3 of the meetings report (used as a cross-check of the
geometry of the head-on meeting). **No output of it is a step of any proof**;
every claim below is argued by hand and the script only confirms the hand
arithmetic (Section 5 lists what was run).

---

## 1. Overall verdict

| item | verdict | reason |
|---|---|---|
| The model, the view table, Remark 2.1, Remark 2.2 | **VERIFIED**, with one slip | the list of the views that occur is right, but one parenthetical swaps "perpendicular" and "opposite". |
| Section 1.2: the standard chain and the colour bookkeeping | **VERIFIED** | I re-derived every phase and every colour; all correct. |
| Lemma 0 (the phase lengths `C-2` and `R-4`, and the alone-rounds) | **VERIFIED** | the hand computation is right, and the script confirms the counts on five tori. |
| Lemma A (the head-on meeting with the lone robot of the trailer's colour) | **VERIFIED** | the collision is real and simultaneous: both robots move into the leader's vacated node in the same round. |
| Corollary A.1 | **VERIFIED** | the meetings report's conjecture ("a rigid line of three") is indeed not what happens. |
| Corollary A.2 (the lone robot has the leader's colour at a head-on meeting) | **VERIFIED** | with the caveat that it uses Lemma G (the roles are determined by the colours), which the report states. |
| Remark A.3 | **CORRECTION NEEDED** | it cites "the cluster report's Theorem 6.1"; there is no such theorem - it is Theorem 6.1 of the *meetings* report. |
| Lemma B (a same-coloured pair that cannot move) | **VERIFIED** | the confinement of the third robot is correct, for the "Idle + flip" regime. |
| Lemma C (the straight same-coloured cluster) | **VERIFIED** | every cell recomputed. |
| Lemma D (the bent same-coloured cluster) | **VERIFIED** | every cell recomputed. |
| Remark 5.1 (the scope of Lemmas B-D) | **VERIFIED** | the restriction to the "`Idle` + flip" regime is stated honestly. |
| Remark 5.2 (the corrected version of the cluster report's Section 6(a)) | **VERIFIED** | it agrees with the correction the cluster report itself now carries. |
| Lemma E.1 (the bits of `tau`) | **VERIFIED**, with one imprecision | the argument is right; the rule of the leader in round 1 of the side meeting is `rho(c_L)`, not `sigma(c_L)` (the conclusion is unaffected, by F.3 and G). |
| Lemma E.2 | **VERIFIED** | |
| Lemma F.1, F.2, F.3, F.4 (the bits of `rho''` and `rho`) | **VERIFIED** | all four recomputed; the three configurations they use are the ones I checked. |
| Lemma G (the bits of `sigma`) | **VERIFIED**, with one imprecision | the conclusion holds for both colours; the parenthetical "all three robots have the same colour" is right only for `sigma(c_T)`. |
| Remark 6.1, Remark 6.2 (the table of the standard chain) | **VERIFIED** | |
| Lemma H.1 (`pi(c_L)` prescribes `Idle`) | **VERIFIED** | |
| Lemma H.2 (the parity obstruction) | **VERIFIED** | the counts are exact, no other rule interferes with the count, and the parity really forces `C` and `R` even. |
| The "Consequently" clause of Lemma H | **VERIFIED** | the bit is off exactly on the tori with an odd side; the report does not over-claim on the tori with `6 | C` and `6 | R`. |
| Remark 7.1, Remark 7.2 (the algorithm cannot choose the parity) | **VERIFIED** | the first sweep is the only free length; the transverse and the second sweep are forced. |
| Remark 7.3 (`pi(c_T)` is never used) | **VERIFIED** | I checked every phase: the lone robot is of colour `c_T` only in round 2 of the side meeting, when it is adjacent to the trailer. |
| Section 8 (the summary table) | **VERIFIED** | |
| Section 9 (the open cases) | **VERIFIED** as an honest list | item 2 (`pi(c_T)`) and item 3 (the tori with `6 | C`, `6 | R`) are correctly described as open. |
| Statement S | **not claimed** | correct. |

**Overall.** This is the best of the reports of the chain: the bit analysis is
complete for the standard chain, every lemma reduces to a concrete
configuration that can be checked, and the parity obstruction of Lemma H -
the main result - is correct, including the exact counts of the alone-rounds
(`C-2` and `R-4`) and the statement that no other rule can interfere with
them. I found **no error in any lemma**. The defects are all presentational:
three mis-citations, two imprecise parentheticals, one swapped word in
Remark 2.2, and one scope point about the status document.

Confidence that the bit conclusions of Section 6 are correct: **90%**.
Confidence in Lemma H (statement and proof): **92%**.

---

## 2. Detailed findings

### 2.1 The model and the view table - VERIFIED

I recomputed the six stabilisers and the direction-orbits (they are those of
Lemma 1 of the structural report, with `Idle` added, which is legitimate
since `Idle` is fixed by `D_4`). All entries of the table are right,
including the two that matter here:

* `V2p-diff` (two perpendicular neighbours of **different** colours):
  `|Stab| = 1`, so **the move is forced** - the only way a move is completely
  forced;
* `V2o-diff` (two opposite neighbours of different colours): `|Stab| = 2`, so
  the along-line moves are forced (one each) and the perpendicular choice
  belongs to the adversary - the report uses this correctly in F.2 and in the
  meetings report's Theorem 6.2.

### 2.2 Remark 2.2 (the rules that occur in the standard chain) - VERIFIED, with one slip

The list of the views that occur in the standard chain is right:
`V0`, `V1`-same, `V1`-other, `V2o-diff`, `V2p-diff`; and `rho'` and `rho'''`
indeed never occur (the configurations that would produce them - a bent
cluster whose arms share a colour, and a straight cluster whose ends share a
colour - are fatal whatever the rules, by Theorem 5.1 of the meetings report
and Theorem 6.1 there / Lemma 5.2 of the cluster report).

The parenthetical, however, swaps one word:

> after round 1 of the side meeting the trailer sees two **perpendicular**
> neighbours of **different** colours

After round 1 of the side meeting the trailer is at `(x0,0)`, the old leader
at `(x0,-1)` (South) and the lone robot at `(x0,1)` (North), so the trailer's
two neighbours are **opposite**, not perpendicular: the view is `V2o-diff`.
(The perpendicular view `V2p-diff` occurs in the round `P5`, where the
trailer sees the old leader to the East and the lone robot to the North - as
the fourth parenthetical of the remark correctly says.) The remark's
conclusion (the set of views that occur) is unaffected.

### 2.3 Section 1.2: the standard chain - VERIFIED

I re-derived every phase from the side meeting and checked the colours:

* **P2, round 1**: the leader retreats to `(x0,-1)` (`rho(c_L)`, forced), the
  trailer moves East into `(x0,0)` (`sigma(c_T) = towards`), the lone robot
  `Z` stays and flips `c_L -> c_T` (`tau(c_L) = Idle` + flip, its view being
  `V1`-same with the leader) - correct;
* **P2, round 2**: the leader moves South to `(x0,-2)` (`sigma(c_L) = away`,
  `V1`-other with the trailer at North), the trailer stays (`rho''(c_T) =
  Idle`, `V2o-diff`), the lone robot flips back `c_T -> c_L` (`tau(c_T)`,
  `V1`-same with the trailer at South) - correct;
* **P3**: the pair `{T,Z}` marches North along `x = x0` (the trailer `T` of
  colour `c_T` follows the leader `Z` of colour `c_L`), the lone robot `L`
  stays at `(x0,-2)`; the phase ends when the leader reaches `(x0,-3)`, after
  `R-4` rounds - correct;
* **P4**: the leader turns (perpendicular, the adversary's choice), the
  trailer follows into `(x0,-3)`, and the lone robot `L` - which sees the
  leader of its own colour - applies `tau(c_L) = Idle` + flip, so it stays and
  becomes `c_T` - correct;
* **P5**: the trailer moves towards the old leader, the old leader moves away
  (`sigma(c_L) = away`), and the lone robot applies `tau(c_T) = Idle` + flip
  and becomes `c_L` again - correct.

The bookkeeping table of Section 2 is consistent with this, and so is the
structural report's Definition 6.1 - except that the meetings report's
Theorem 6.2 swaps the colours of the two arms of the resulting `L` shape (see
my review of that report, section 2.9); the chain as used *here* is the
correct one.

### 2.4 Lemma 0 (the phase lengths and the alone-rounds) - VERIFIED

* **The sweep**: at the beginning of `P6` the pair is at `(x0+1,-3)`,
  `(x0+2,-3)` and marches East; the sweep ends when the leader reaches the
  foot `(x0,-3)` of the lone robot's perpendicular, i.e. after `C-2` rounds.
  If the adversary turns the other way at `P4`, the pair starts at
  `(x0-1,-3)`, `(x0-2,-3)` and marches West: again `C-2` rounds. Correct.
* **The lone robot is alone during the sweep**: at the start of the sweep the
  lone robot is at `(x0,-2)` and the pair at `(x0+1,-3)`, `(x0+2,-3)`, at
  distances `2` and `3`; during the sweep the pair moves along the row
  `y = -3`, so the distance to the nearer member stays `>= 2` (the nearest
  member is the trailer, at distance `1 + min(1+k, C-1-k)`), and it becomes
  `1` exactly when the leader reaches the foot. Hence the lone robot is alone
  in exactly the `C-2` rounds. Correct.
* **The transverse**: the pair starts at `(x0,0)`, `(x0,1)` and marches North;
  the phase ends when the leader reaches `(x0,-3) = (x0,R-3)`, after `R-4`
  rounds; during it the lone robot at `(x0,R-2)` is at distance `>= 2` from
  the nearer member and is adjacent to the leader only in the round of the
  head-on meeting. Correct.
* The script confirms the counts on five tori: the maximal runs of consecutive
  "the lone robot is alone" rounds are exactly `C-2` and `R-4`, alternating
  (`6x9`: 5, 4, 5, 4, ...; `9x9`: 5, 7, 5, 7, ...; `12x12`: 8, 10, 8, 10,
  ...; `6x6`: 2, 4, 2, 4, ...; `9x12`: 8, 7, 8, 7, ...).

### 2.5 Lemma A (the head-on meeting with the lone robot of the trailer's colour) - VERIFIED

This is the item the brief asks about, so I checked the simultaneity
carefully.

At the head-on meeting the three robots stand at `p-d` (the trailer `T`,
colour `c_T`), `p` (the leader `L`, colour `c_L`) and `p+d` (the lone robot
`Z`, colour `c_T`), three consecutive nodes of the line.

* `T` sees only `L` (`Z` is at distance `2`), and `L`'s colour differs from
  `T`'s: its view is `V1`-other, so it applies `sigma(c_T) = towards`; that
  move is **forced** (Lemma 1, case 1), so `T` moves into `p`.
* `Z` sees only `L` (`T` is at distance `2`), and `L`'s colour differs from
  `Z`'s (which is `c_T`): its view is `V1`-other as well, so `Z` applies the
  *same* rule `sigma(c_T) = towards`; that move is forced, so `Z` moves into
  `p` as well.

Both moves are computed from the views at the beginning of the round (FSYNC),
so `T` and `Z` land on the same node `p` in the same round: a **collision**.
The leader's own move (perpendicular, by `rho''(c_L)`) is irrelevant: `p` is
vacated by the leader, and the two followers collide in it. The script
confirms the collision on a concrete instance (both robots move to `(5,5)`).

So Lemma A is correct, and Corollary A.1's remark (the meetings report's
"rigid line of three robots" conjecture is not what happens) is right.
Corollary A.2 follows: at a head-on meeting the lone robot must have the
leader's colour, the roles being determined by the colours (which uses
Lemma G, and the report says so in Section 1.2).

### 2.6 Remark A.3 - CORRECTION NEEDED (a mis-citation)

> the **cluster report's** Theorem 6.1 proves that such a configuration is
> fatal whatever the rules

There is no Theorem 6.1 in the cluster report (its results are numbered
Lemma 3.x and 5.x). The intended reference is **Theorem 6.1 of the meetings
report** ("the `I` shape with two robots of the same colour is fatal"), whose
case `mu != alpha` gives exactly the collision of Lemma A in the reading
`sigma(c_T) = towards`. (The cluster report's Lemma 5.2 covers the straight
cluster whose two *ends* share their colour, which is the same configuration
from the other side.) The argument itself is correct.

### 2.7 Lemma B (a same-coloured pair that cannot move) - VERIFIED

The argument is right and the confinement of the third robot works:

* `A` and `B` have the same view, so they apply the same rule
  `tau(c) = Idle` + flip: they stay, they both flip, and they remain of the
  same colour, so the situation repeats and **the pair never moves**;
* `Z` is isolated, so its view is `V0` and its rule is `pi(c_Z)`, which may
  change with its colour. The report's claim that there is a direction `d`
  with `z+d` not adjacent to a member of the pair is right: the only nodes
  all four of whose neighbours are adjacent to a member of the pair are the
  two nodes of the pair themselves (I checked the eight nodes of the
  `2 x 2`-plus-neighbourhood by hand; for `C, R >= 6` the wrap-around does
  not create an exception), and `Z` occupies neither. The adversary then
  alternates `Z` between `z` and `z+d`, which is legal whatever the rule
  (`Idle` or a move), so `Z` never enters the pair's view;
* the visited set is contained in at most four nodes: fatal. Correct.

This is the corrected version of the cluster report's Section 6(a), and it
agrees with the correction that the cluster report itself now carries
("the two robots of a same-coloured pair have the same view and flip
simultaneously; the pair remains same-coloured and merely oscillates").

### 2.8 Lemma C (the straight same-coloured cluster) - VERIFIED

Every cell recomputed:

* the middle moves: the adversary sends it to `(0,1)` or `(0,-1)` (legal, the
  ends do not move) and the three are pairwise at distance `2, 2, 2` -
  the isolation trap;
* the middle stays: the ends flip to `c'` and, in the next round, apply
  `sigma(c')`, while the middle still sees two opposite neighbours of the
  same colour and applies `rho'''(c)` (the same table entry, and the report
  allows its move and its bit to be arbitrary);
  - `sigma(c') = towards`: both ends move into the middle's node - collision;
  - `sigma(c') = away`: the ends go to `(-2,0)`, `(2,0)`; if the middle stays
    the distances are `2, 2, 4`, if it moves (the adversary sends it to
    `(0,±1)`) they are `3, 3, 4` - all-isolated;
  - `sigma(c') = perpendicular`: the adversary makes both ends go to the same
    side, `(-1,1)` and `(1,1)`; the distances are `2, 2, 2` (the middle
    staying) or `3, 3, 2` (the adversary sends the middle to `(0,-1)`) -
    all-isolated;
  - `sigma(c') = Idle`: the ends flip back and the configuration returns -
    the three never move.

Correct, and the conclusion does not depend on the bits of `rho'''`.

### 2.9 Lemma D (the bent same-coloured cluster) - VERIFIED

Every cell recomputed; the two delicate ones:

* `sigma(c') = away` and the corner moves into an arm's vacated node: the
  resulting adjacent pair lies in a row/column whose distance from the third
  robot is `2`, so Lemma 4.1 applies if the pair is rigid, and Lemma 3.3(b)
  of the cluster report (the sixteen-case analysis) applies otherwise - fatal
  either way. The geometry in the report is right (the corner at `(1,0)`, the
  east arm at `(2,0)`, the north arm at `(0,2)`: the corner is adjacent to
  the east arm, and the north arm is at perpendicular distance `2` from the
  row `y = 0`);
* `sigma(c') = perpendicular`: the arms diverge to `(1,-1)` and `(-1,1)`; if
  the corner stays the distances are `2, 2, 4`; if it moves into an arm's
  vacated node the resulting pair is at perpendicular distance `2` from the
  third robot, and the previous sub-case applies.

Correct. As the report says, the conclusion does not depend on the bits of
`rho'`.

### 2.10 Lemma E.1 (the bits of `tau`) - VERIFIED, with one imprecision

* **`tau(c_L)` is flip.** The argument reproduces Theorem 4, Part 3, first
  bullet, of the structural report: if the lone robot kept its colour in
  round 1 of the side meeting, then in round 2 the lone robot's view is
  `V1`-other (`sigma(c_L) = away`, it moves North to `(x0,2)`), the leader's
  view is `V1`-other (`sigma(c_L) = away`, it moves South to `(x0,-2)`), and
  the trailer's view is `V2o-**eq**` - the leader of colour `c_L` at South and
  the lone robot of colour `c_L` at North - so the adversary sends the trailer
  East or West; the three robots are then at `(x0,2)`, `(x0,-2)`,
  `(x0±1,0)`, at pairwise distances `min(4,R-4) >= 2`, `3`, `3`: the
  all-isolated configuration. Correct, and the argument does not depend on
  the bit of `rho'''` (only on its move) nor on the bit of `rho''(c_T)`.
* **`tau(c_T)` is flip.** It is used in the round `P5`, where the old leader
  (of colour `c_T`, because it just flipped at the head-on meeting) sees the
  trailer `T` (of colour `c_T`) to the South. If the bit were "keep", the
  lone robot would arrive at the next side meeting with the colour `c_T`,
  i.e. the trailer's colour; the `L`-shape of that meeting would then have
  its two arms (the trailer, of colour `c_T`, and the lone robot, of colour
  `c_T`) of the same colour, and such a meeting is fatal by Theorem 5.1 of
  the meetings report. I checked the geometry of that meeting: the pair
  `{T,Z}` sweeps the row `y = -3` and meets the lone robot at the foot
  `(x0,-3)`, where the corner is the leader `Z` (colour `c_L`), the arms are
  the trailer `T` (West, `c_T`) and the lone robot `L` (North, `c_T` under
  the hypothesis) - the arms do share their colour, and Theorem 5.1 applies.
  Correct.
* **Imprecision.** In the proof of the parity (Section 7, the transverse) the
  report writes that the lone robot "has not changed colour during the side
  meeting, because its rule there is `sigma(c_L)`". In round 1 of the side
  meeting the leader's rule is `rho(c_L)` (its view is `V2p-diff`), not
  `sigma(c_L)`; in round 2 it is `sigma(c_L)`. The conclusion is unaffected,
  because Lemma F.3 says `rho(c_L)` keeps the colour and Lemma G says
  `sigma(c_L)` does. It would be better to cite F.3 and G here.

### 2.11 Lemma F (the bits of `rho` and `rho''`) - VERIFIED

All four sub-lemmas recomputed:

* **F.1 (`rho''(c_T)` keeps the colour).** If the trailer flipped, it would
  take the colour `c_L` in round 2 of the side meeting, while the lone robot
  (which has just flipped back) is also `c_L`: the pair `{T,Z}` is then a
  same-coloured adjacent pair with the lone robot `L` isolated (distances `2`
  and `3`), i.e. exactly the configuration of Lemma B, whose hypotheses hold
  by E.2. Fatal. Correct.
* **F.2 (`rho''(c_L)` keeps the colour).** If the leader flipped at the
  head-on meeting, it would take the colour `c_T`; the lone robot also
  becomes `c_T` there (it applies `tau(c_L) = Idle` + flip), and the trailer
  is `c_T`: all three are `c_T`, and they occupy three cells of a `2 x 2`
  block (the corner is the trailer, the arms the leader and the lone robot) -
  the configuration of Lemma D, whose hypotheses hold by E.2. Fatal.
  Correct. (The move is perpendicular for the reason given: the trailer moves
  into the leader's node and the lone robot does not move, so both along-line
  moves are illegal.)
* **F.3 (`rho(c_L)` keeps the colour).** If the leader flipped at the side
  meeting, it would take the colour `c_T` in round 1; the lone robot also
  becomes `c_T` there (it applies `tau(c_L) = Idle` + flip), so the three
  robots - the trailer at `(x0,0)`, the leader at `(x0,-1)`, the lone robot at
  `(x0,1)` - would be three consecutive nodes of the column `x = x0`, all of
  colour `c_T`: the configuration of Lemma C, whose hypotheses hold by E.2.
  Fatal. Correct.
* **F.4 (`rho(c_T)` keeps the colour).** If the trailer flipped in the round
  `P5`, it would take the colour `c_L`; the old leader has just flipped back
  to `c_L` and the old leader `Z` is `c_L`: the pair `{T,Z}` is then a
  same-coloured adjacent pair with the old leader isolated (distances `2` and
  `3`) - Lemma B again. Fatal. Correct. The move (towards the other-coloured
  neighbour) is forced and the only legal one: towards `L` is a collision
  (`L` does not move), away from `L` and away from `Z` are the all-isolated
  configuration - I checked the distances (`2, 2, 3` and `2, 3, 2`).

### 2.12 Lemma G (the bits of `sigma`) - VERIFIED, with one imprecision

During the sweep the lone robot is adjacent to neither member of the pair
(it is one row off the line of the pair, and the pair is elsewhere along the
line), so it is isolated. If `sigma(c_T)` flipped, the trailer would take the
leader's colour `c_L` in the next round, and the pair would become a
same-coloured adjacent pair with the lone robot isolated - and the lone robot
is of colour `c_L` as well, so all three would be of colour `c_L`: Lemma B
(the hypotheses hold by E.2). Fatal. Correct.

For `sigma(c_L)` the conclusion also holds (Lemma B: a same-coloured pair
`{T,L}`, both of colour `c_T`, with the lone robot of colour `c_L` isolated),
but the parenthetical "the same for `sigma(c_L)`" reads as if the three
robots were all of the same colour, which they are not. The text should say
that in that case the pair becomes same-coloured (`c_T`, `c_T`) with the lone
robot of colour `c_L` isolated, and cite Lemma B again.

### 2.13 Lemma H (the "alone" bit) - VERIFIED (the main result)

**1.** `pi(c_L)` prescribes `Idle`: this is Theorem 2, Part 4, of the
structural report (a lone robot that the adversary could move would be kept
in its own row, and the visited set would be contained in two rows). Correct.

**2. The parity.** The argument is sound, and I checked every step:

* *Who can change the lone robot's colour?* In the standard chain the lone
  robot applies `pi(c_L)` while alone, and `tau(c_L)` or `tau(c_T)` at the
  meetings (round 1 and round 2 of the side meeting, the head-on meeting, and
  the round `P5`). The `tau` flips happen **at** the meetings, not between
  two meetings, so they do not enter the parity count; and their bits are
  "flip" by Lemma E.1, which is what makes the bookkeeping of the chain
  consistent. `pi(c_T)` is never used (Remark 7.3, which I checked - see
  2.15). So **no rule other than the "alone" rule can interfere with the
  count** - this answers the question in the brief.
* *The transverse.* At the end of round 2 of the side meeting the lone robot
  is the old leader `L`, of colour `c_L` (it has not changed colour during
  the side meeting: `rho(c_L)` and `sigma(c_L)` both keep it, by F.3 and G).
  By Lemma 0 the lone robot is alone in exactly the `R-4` rounds of the
  transverse, so its colour flips `R-4` times. At the head-on meeting it must
  have the leader's colour `c_L` (B2 = Corollary A.2), so `R-4` must be
  even, i.e. `R` must be even. Correct.
* *The sweep.* At the end of the round `P5` the lone robot is again the old
  leader `L`, of colour `c_L` (it has just flipped back, by
  `tau(c_T) = Idle` + flip, Lemma E.1). By Lemma 0 it is alone in exactly
  the `C-2` rounds of the sweep, and at the side meeting it must have the
  leader's colour `c_L` (B1 = Corollary 5.4 of the meetings report), so `C-2`
  must be even, i.e. `C` must be even. Correct.
* Hence `6 | C` and `6 | R` (given `3 | C`, `3 | R`). Correct.
* **No circularity.** The two colours used at the beginning of the two phases
  (`c_L` at the end of round 2 of the side meeting, and `c_L` at the end of
  `P5`) do not depend on the bit of `pi(c_L)`: in both cases the lone robot
  is adjacent to another robot at that moment, so it applies a `tau` rule and
  not `pi`. The argument is therefore not circular in the bit it is about.
* The script confirms the two counts independently (§5).

**The scope of the conclusion.** The report is careful, and correctly so:

> if `3 | C`, `3 | R` and one of `C, R` is an odd multiple of 3 ... then the
> bit of `pi(c_L)` is off.

This is the right conclusion: the parity is a **necessary** condition, and it
rules the bit out exactly on the tori with an odd side (`9x9`, `6x9`, `15x15`,
`9x12`, ...). On the tori with `6 | C` and `6 | R` (`6x6`, `6x12`, `12x12`,
...) the parity is even and the argument says nothing - and the report says
so, in Lemma H and again in Section 9, item 3. **This is correct and should
not be strengthened.**

**One point about the status document.** `proof/torus-two-colours-status.md`,
Section 5, goes further:

> **an algorithm has to work on every torus**, not on one. So if the "alone"
> bit were on, the algorithm would already be refuted on the `9 x 9` torus ...
> The bit must therefore be off, and the exception `6 | C`, `6 | R` never has
> to be used.

That argument is valid only if the **rule table** must be the same on every
torus. In the model of these reports it is not: the structural report states
that `Init` "is a map from tori to non-empty sets of configurations; it may
depend on the torus", and Statement S is a *per torus* statement ("Let `A` be
any algorithm ... on a `C x R` torus"). So the cross-torus argument used in
the status document needs either (i) an explicit statement of the model -
"one rule table for all tori" - or (ii) a separate obstruction for the tori
with `6 | C` and `6 | R`. As it stands, the tori `6x6`, `6x12`, `12x12`,
`12x18`, ... are not covered by the parity argument. The colours report
itself is honest about this (Section 9, item 3); it is the status document
that should be adjusted. I record it here because Lemma H is the source of
the claim.

### 2.14 Remarks 7.1-7.3 - VERIFIED

* **Remark 7.1.** The first transverse does have length `R-4`: after the
  first side meeting the pair is at `(x0,0)`, `(x0,1)` and the lone robot at
  `(x0,-2)`, all of which is forced by the geometry of the meeting, so the
  leader reaches `(x0,-3)` after `R-4` rounds whatever the initial
  configuration. The second sweep has length `C-2` for the same reason. Only
  the *first* sweep is free. Correct.
* **Remark 7.2 ("the algorithm may not choose the parity").** Correct: the
  obstruction comes from the cycle, and the two lengths that enter it
  (`R-4` and `C-2`) are forced by the geometry. Choosing the initial
  configuration changes only the length of the *first* sweep, which does not
  enter the parity argument at all. This is a genuine answer to the question
  in the brief.
* **Remark 7.3 (`pi(c_T)` is never used).** Correct: in the standard chain
  the lone robot is of colour `c_T` only in round 2 of the side meeting
  (between the two flips), and in that round it is adjacent to the trailer,
  so it applies `tau(c_T)`, not `pi(c_T)`. In every other round the lone
  robot is of colour `c_L`.

### 2.15 Remark 5.2 and the by-product - VERIFIED

The corrected version of the cluster report's residual case agrees with the
correction that the cluster report itself now carries, and the statement of
the scope ("the `B+` lines are closed **in the regime in which the two
same-colour rules are "`Idle` + change the colour"") is the right one.
Remark 5.1 states the same restriction for Lemmas B-D. Both are honest, and
they are exactly the restrictions I verified.

---

## 3. What the report establishes, and what it does not

**Established.**

1. The head-on meeting with the lone robot of the trailer's colour is fatal:
   a collision in the meeting round (Lemma A). This closes the meetings
   report's item 5 of Section 10, and its conjecture ("a rigid line of three
   robots") is refuted.
2. At every head-on meeting the lone robot has the leader's colour
   (Corollary A.2).
3. In the regime "`Idle` + flip" of the two same-colour rules: a same-coloured
   pair, a straight same-coloured cluster and a bent same-coloured cluster
   are fatal (Lemmas B, C, D). This closes the last conditional case of the
   cluster report in that regime.
4. The rule table of the standard chain is completely determined, including
   the colour actions (Lemmas E, F, G, and the table of Remark 6.2).
5. The parity obstruction (Lemma H): if the "alone" bit flips the colour of
   the lone robot, then `C` and `R` are both even, i.e. `6 | C` and `6 | R`;
   hence the bit is off on every torus with `3 | C`, `3 | R` and an odd side.

**Not established.**

1. The bit of `pi(c_T)` (only used before the first meeting), the bits of
   `rho'` and `rho'''`, and the bits in the open branches of the cluster
   analysis (Section 9, items 2, 4, 5) - correctly left open.
2. The bit of `pi(c_L)` on the tori with `6 | C` and `6 | R` (Section 9,
   item 3) - correctly left open, and this is the gap the status document
   should not paper over.
3. The general statements of Lemmas B-D for arbitrary bits (Remark 5.1) -
   correctly restricted.
4. Statement S - not claimed, correctly.

---

## 4. The corrections, in one list (for the author)

1. Remark 2.2: "after round 1 of the side meeting the trailer sees two
   **perpendicular** neighbours" should be "**opposite**" (the perpendicular
   view occurs in the round `P5`).
2. Remark A.3: "the **cluster report's** Theorem 6.1" should be "the
   **meetings report's** Theorem 6.1" (the cluster report has no Theorem
   6.1; its analogous result is Lemma 5.2).
3. Lemma E.1 / Section 7: the lone robot's rule in round 1 of the side
   meeting is `rho(c_L)` (not `sigma(c_L)`); cite F.3 and G.
4. Lemma G: the phrase "The same for `sigma(c_L)`" should be replaced by the
   correct sentence (the pair becomes same-coloured of colour `c_T`, the lone
   robot keeps `c_L` and is isolated; Lemma B again).
5. `proof/torus-two-colours-status.md`, Section 5: the sentence "an algorithm
   has to work on every torus, not on one" needs the model to say so
   explicitly, or the tori with `6 | C` and `6 | R` have to be declared open.
   (This is in the status document, not in this report; I record it because
   Lemma H is the source of the claim.)

---

## 5. The checks I ran

All by hand, except where noted; the script only re-does the arithmetic of
hand-written items and **no output of it is a step of any proof**.

| check | outcome |
|---|---|
| The six stabilisers and direction-orbits (Lemma 2.2 of the meetings report, reproduced here) | recomputed in `D_4`; all correct. |
| The standard chain, phase by phase, with the colours | every move and every colour correct (Section 2.3). |
| Lemma 0: the sweep length `C-2`, the transverse length `R-4`, the alone-rounds | the hand computation is right; the script confirms the maximal runs of "alone" rounds are exactly `C-2` and `R-4`, alternating, on `6x9`, `9x9`, `12x12`, `6x6`, `9x12`. |
| Lemma A: the collision at the head-on meeting | real and simultaneous: the trailer and the lone robot both move into the leader's vacated node in the same round (script: both land on `(5,5)`). |
| Lemma B: the confinement of the third robot | the eight-node check is right for `C, R >= 6`; the alternation between `z` and `z+d` is legal for either value of `pi(c_Z)`. |
| Lemma C: all cells | correct. |
| Lemma D: all cells | correct. |
| Lemma E.1: the `V2o-eq` argument of round 2 | the distances `min(4,R-4) >= 2`, `3`, `3` are right; the argument does not use the bit of `rho'''`. |
| Lemma F.1-F.4: the three configurations | all four distances and all four colour assignments correct. |
| Lemma G | correct; see the imprecision in 2.12. |
| Lemma H: the counts and the parity | the counts are exact, no other rule enters them, and the conclusion follows. |
| The head-on meeting of the meetings report's Theorem 7.2 (a cross-check of the geometry) | the trailer and the lone robot both apply `sigma(c_T) = towards` there and collide - see my review of the meetings report, section 2.11. |

---

## 6. Overall verdict and confidence

This report is sound. The bit analysis of Section 6 is complete for the
standard chain, and each of its six conclusions reduces to one of three
concrete configurations that can be checked with three distance computations
each; I checked them all and they are right. The main result, Lemma H, is
correct: the lone robot is alone in exactly `C-2` rounds of the sweep and
`R-4` rounds of the transverse, no other rule can change its colour between
two meetings, and the parity of these two numbers really does force `C` and
`R` to be even. The report is also careful about the scope of its own
conclusion: it says "off **unless** `6 | C` and `6 | R`", and Section 9,
item 3, repeats that the tori with `6 | C` and `6 | R` are not settled. That
is the right level of claim.

The only substantive point for the author is external to the report: the
status document uses Lemma H to declare the "alone" bit off on the strength of
the `9x9` torus, which presumes that one rule table must serve every torus.
That presumption is not made in the model of these reports, so the tori
`6x6`, `6x12`, `12x12`, ... remain open on this argument; the status document
should say so, or the model should be stated to require a torus-independent
rule table.

Confidence:

* that Lemmas A, B, C, D, E, F, G and the tables of Remarks 6.1 and 6.2 are
  correct: **92%**;
* that Lemma H (both parts) is correct as stated and proved: **92%**;
* that the scope of Lemma H is correctly stated in this report: **95%** (it
  is the status document that over-extends it);
* that the chain's use of this report (the bits of the standard chain are
  forced or irrelevant; the "alone" bit cannot break the chain) is sound:
  **90%**.

Recommendation: apply the five corrections of Section 4 (all of them
presentational), and adjust Section 5 of the status document.
