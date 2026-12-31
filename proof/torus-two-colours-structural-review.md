# Referee report on `proof/torus-two-colours-structural.md`

Subject: a structural (non-computational) attack on the survey question "Can three robots
with two colours and phi = 1 explore a torus perpetually without common chirality?".

Referee: independent agent, 20 October 2026. Report checked: `proof/torus-two-colours-structural.md`
(about 1,000 lines). Context read: `proof/torus-two-colours.md` (the round-2 report, in
particular Sections 1, 6.1, 6.3, 6.4), `proof/crash-colours.md`, and the referee report
`proof/torus-two-colours-structural` has no companion; the search artefacts
`search/torus/algB.preset` and the sweep logs were used only to check that the hand
analysis of Algorithm B matches the code.

**No computation was used as a proof.** The only check I ran was the existing engine on the
9-rule table of Algorithm B, to confirm that the hand analysis of the "standard travelling
pattern" reproduces the behaviour of the code (Section 6.3 of the report). It does.

## 1. Overall verdict

| Item | Verdict |
|---|---|
| The model, and the reduction to a rule table on view orbits | **Correct.** Lemma 1 (the classification of the six view types and the adversary's freedom in each) is right, and I checked several of its entries by hand. |
| Theorem 1 (the isolation trap) | **Correct after a repair.** The conclusion is right; the justification of one sub-case was wrong. Repaired in the report. |
| Theorem 2 (the travelling pair) | **Correct after a repair.** One case of Part 1 did not imply failure on its own. Repaired in the report. |
| Theorem 3 (the pair must turn) | **Correct after a repair.** The side-meeting case was argued circularly; the conclusion is a corollary of Theorem 4. Repaired in the report. |
| Theorem 4 (the side meeting) | **Correct as far as I could check.** This is the technical heart of the report, and I followed the case analysis of the forced moves; it hangs together. |
| Theorem 5 (the standard patterns are obstructed) | **Correct for STP3; the STP2 part was wrong and is now repaired.** The repaired argument is *stronger* than the original. |
| Statement S (two colours never suffice when 3 \| C and 3 \| R) | **Not proved.** The report does not claim it: the reduction to the standard patterns is left as the open items (O1)-(O5). |
| The four "invariants that do not work" (Section 8) | Useful and correctly refuted. |

Confidence in the lemmas and theorems as they now stand: about 85%. Confidence that the
*strategy* (reduce every correct algorithm to a rigid travelling pattern, and show that the
pattern advances its sweep line by 2 or 3 nodes) is the right one: about 75%.

## 2. The repairs I made to the report

The report is left in the repository with the four corrections, each marked "Correction" in
the text, so that no false claim survives in it. I checked every one of them myself before
making it.

### 2.1 Theorem 1, Case 2 (the two "safe direction" sets)

The report claimed that the two sets of unsafe positions of `p_3` "are disjoint as soon as
`C >= 5` (they can meet only on a 4-column torus)", and that if the two robots are moved in
opposite directions "their distance grows". **Both claims are false.** The two sets do meet
when `p_2 = p_1 + 2E` (for instance `p_3 = p_1 + (1,1)` is unsafe for `E` at `p_1` and
unsafe for `W` at `p_2 = p_1 + (2,0)`), and two robots moving towards each other get
*closer*, not further.

The conclusion is nevertheless right, and for `C >= 6` (which is all that the theorem needs
in the setting of Statement S, where `3 | C` gives `C >= 6`). I rewrote the sub-case: with
`Safe(1) = {E,N}` and `Safe(2) = {W,S}`, the unsafe sets are
`{p_1 + (-1,0), p_1 + (-1,1), p_1 + (-1,-1), p_1 + (0,-1), p_1 + (1,-1)}` and
`{p_2 + (1,0), p_2 + (1,1), p_2 + (1,-1), p_2 + (0,1), p_2 + (-1,1)}`; with
`p_2 = p_1 + (a,0)` they meet only for `a = 4` on a 5-column torus and for `a = 3` on a
4-column torus. So for `C >= 6` the configuration does not exist, the two robots do not
collide, and their distance cannot fall below 2. The report's claim that the theorem holds
for `C >= 5` is not established; I have left that claim alone, since it is not used.

### 2.2 Theorem 2, Part 1, the "`Idle`" case

The report concluded, from "the pair never leaves its two nodes", that the execution is not
a PTE execution. That does not follow: the third robot `Z` could still explore. The fix is
short, because `Z` is isolated in this situation (it is adjacent to neither member of the
pair, by the hypothesis of the theorem), so the same argument as in Theorem 1 applies to it:
if its rule for the empty view prescribes a move, the adversary moves it East in every round
and it stays in its row; if the rule is `Idle`, it is frozen. The visited set is then
contained in two nodes and one row. I added this to the report.

### 2.3 Theorem 3, the side-meeting case

The report argued that at a side meeting "nothing forces the pair to change direction",
because the pair's motion is rigid and "is not affected by `Z` as long as `Z` is not adjacent
to it". This is circular: a meeting is precisely a round in which `Z` *is* adjacent to the
pair, and the pair's views change there, so the rigidity of Theorem 2, Part 3 does not apply
across the meeting. The conclusion ("the pair must turn") is right, but it follows from
Theorem 4, which shows that the only surviving outcome of a side meeting is the leader's
retreat, which is perpendicular to the old direction. I rewrote the paragraph to say that.

### 2.4 Theorem 5, the spacing-2 pattern (STP2)

This is the most important repair. The report claimed that the sweep lines of STP2 are
`y ≡ 0 (mod 2)` and that the pattern repeats, so that the visited set is a union of `R/2`
rows and one column; and it asserted that "`3 | R`" implies "`R` is even", which is false
(`R = 9` is a multiple of 3 and odd). So the obstruction as stated did not cover, for
instance, the `9 x 9` torus, and the claimed repetition is not correct either.

I traced the pattern by hand and it **dies in the second cycle**:

* *Cycle 1.* After the side meeting the configuration is `T` (colour `c_T`) at `(x_0,-1)`,
  `L` (colour `c_L`) at `(x_0,-2)`, and the lone robot `Z` (colour `c_L`) at `(x_0,1)`. The
  pair marches South, laps the column, and meets `Z` head-on with the leader `L` at
  `(x_0,2)` and the trailer `T` at `(x_0,3)`. There `Z` (still `c_L`) sees `L` (`c_L`) to the
  North, so the same-colour rule makes it change colour to `c_T`; the leader `L` has the
  trailer to the North and `Z` to the South, so its along-line moves are illegal and it turns
  perpendicularly; the trailer moves South into `L`'s vacated node. The new pair marches
  East or West along the row `y = 2`, with `Z` frozen at `(x_0,1)`, one row South of it.
* *Cycle 2.* The pair laps the row `y = 2` and meets `Z` in a side meeting with `Z` to the
  South; the leader retreats North, `T` follows, and `Z` changes colour to `c_T` once more.
  The pair then marches North along the column and meets `Z` head-on with the leader `L` at
  `(x_0,0)`, the trailer `T` at `(x_0,-1)`, and `Z` (now of colour `c_T`) at `(x_0,1)`.
  Now `Z` sees `L` (`c_L`) to the South, i.e. a *different* colour, so the trailer's rule
  "towards" applies and `Z` moves South into `L`'s vacated node `(x_0,0)` -- which is also
  where the trailer `T` is moving. **Collision.**
  (If the same-colour rule were "`Idle`" without a colour change, the pattern would survive
  that round, but then Theorem 4, Part 3 of the report shows that branch is already fatal
  in the first cycle, at the next side meeting.)

So STP2 is obstructed for **every** `C, R >= 6`, which is stronger than the original claim
and covers every torus of the theorem. The report has been amended accordingly, and its
Theorem 5 statement now says so.

### 2.5 A remark on Definition 6.1, phase P5

The report's P5 has the lone robot change colour back to `c_L` while it is alone, which
requires the rule for the view "own colour `c`, no neighbour" to be "`Idle` **and** change
the colour" for `c = c_T` (and to be "`Idle`" without a change for `c = c_L`, so that the
lone robot keeps its colour during the sweep). This is possible -- the rule may depend on
the robot's own colour -- but the report should say so, since Theorem 2, Part 4 only
requires the rule to be `Idle`. I did not change the text; the point is worth flagging to
whoever completes item (O3b).

## 3. What the report establishes, and what it does not

**Established.** Let `A` be any 3-robot, 2-colour algorithm on a `C x R` torus (`C, R >= 6`)
with `phi = 1`, FSYNC, no chirality, self-inconsistent frames, exclusivity. Then:

1. If at any moment the three robots are pairwise non-adjacent, the adversary can keep the
   visited set inside three rows, so `A` does not solve PTE. (Theorem 1.) So a correct
   algorithm always keeps two robots adjacent.
2. The adjacent pair must have different colours, must travel rigidly at speed 1 in a
   direction fixed by the colours, and the third robot must be frozen and parked on the
   pair's line or one row off it. (Theorem 2.)
3. At a meeting the pair must turn; the head-on case is forced (both along-line moves are
   illegal), and the side meeting has exactly one surviving outcome: the leader retreats and
   the roles rotate. (Theorems 3 and 4.)
4. Any execution that follows the resulting standard pattern fails: the spacing-3 pattern
   sweeps only the rows `y ≡ a (mod 3)` and the transverse marches stay in one column, and
   the spacing-2 pattern cannot repeat at all. (Theorem 5, as corrected.)

**Not established.** That *every* correct algorithm is forced into one of those two
patterns. The report is explicit about this, and lists the missing steps (O1)-(O5): entering
the pattern from an arbitrary configuration, the exhaustive list of outcomes of a meeting,
the colours of the lone robot at every meeting, the direction of the turns, and the first
meeting. This is a finite case analysis on rule tables, and I agree with the report that it
is the natural next piece of work. I would add:

* the case analysis should be organised by the *configuration type* (the six cluster shapes
  of Lemma 1) rather than by the meeting, and
* it should be checked that the reduction does not need the assumption that the robots stay
  on the torus's rows and columns: the "sweep line" of Definition 6.1 is a row or a column
  of the torus, but nothing in Theorem 2 says that a travelling pair moves along a row or a
  column; it says it moves in a direction fixed by the colours, and the direction may be
  any of the four. In Definition 6.1 the direction is taken to be East, which is
  legitimate "up to a symmetry of the square" only if the *whole configuration* can be
  rotated to make it so. That is a gap in the statement of Theorem 4 and Definition 6.1, and
  I would fix it by requiring, in the statement of the pattern, that the pair's direction is
  fixed (which Theorem 2 does give) and that the sweep line is the line of the pair (which
  is automatic).

## 4. Other checks

* **The view classification (Lemma 1).** I checked the six types and the stabilisers by hand
  for 3 robots with 2 colours. The two cases that drive the whole analysis are the ones the
  report uses: "one neighbour of the other colour" (the stabiliser is the reflection in the
  axis through the neighbour, so the along-line move is forced) and "two perpendicular
  neighbours of different colours" (the stabiliser is trivial, so the move is forced). Both
  are right.
* **The claim that the third robot is frozen (Theorem 2, Part 4).** Right, and it is the
  hinge of the whole analysis: an "alone" robot has a symmetric view, so the adversary can
  move it in any of the four directions, and can therefore keep it out of the way.
* **Section 8 (invariants that do not work).** Correct and worth keeping. In particular the
  refutation of the `pi(x,y) = (x+y) mod 3` invariant by an explicit configuration of
  Algorithm B is decisive, and the note that the 9-fold cover does not simply descend
  (because two robots can land on the same node in the quotient) is the right observation.
* **The literature.** The report says that web search was unavailable in that session and
  that it used the arXiv API and the local Darwich et al. PDF. I checked the same three
  papers (Darwich et al. SSS 2022 and TCS 2023, and the survey's problem statement) and
  agree with the assessment that no published result answers the question. DBLP,
  Semantic Scholar and Google Scholar were not reachable from this session either.

## 5. Recommendation

Take the report as a solid partial result, with the four repairs. It identifies the
mechanism ("two colours force a rigid pair plus a frozen landmark, and the geometry of the
role rotation forces the sweep line to advance by three nodes per cycle") and it is the
first account I have seen that explains the factor 3 without appealing to the search. The
remaining gap, the reduction to the standard patterns, is a finite case analysis on rule
tables, and the report's list of open items (O1)-(O5) is the right list.

I do not recommend claiming Statement S on the strength of this report. I recommend
finishing (O1)-(O3) and then re-checking the claim by hand, because the STP2 episode shows
that a plausible-looking pattern can die in a detail, and the hand analysis of a pattern is
exactly where such details hide.
