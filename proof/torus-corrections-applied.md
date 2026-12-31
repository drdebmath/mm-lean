# The four referee reports applied to the four reports

Companion file to the four reports and their referee reports. It records, for each of
the four reviews, how many corrections it lists, how many were applied, and — where a
correction could not be applied as stated — why. It was written on 21 October 2026, after
the four reviews of 20-21 October 2026.

**No proof was re-checked by computer.** The only computation performed was a one-off
script (a fraction of a second, one core) that counts the pipes of the table rows I had
edited, to make sure that the tables are still well formed; and the hand checks of the
arithmetic that the reviews themselves report (the two successors of the cell
`to_W`/`perp`/`Idle`, the four-round cycle of the hand-off (vi), the eight re-labelled
cells of Lemmas 5.1-5.3, the distances of Lemma 3.1 and of Lemma 3.3). No output of any
script is a step of any proof, and no step of any proof was changed on the strength of a
search.

## 1. The summary

| report | corrections in the review | applied | not applied as stated | what is left open |
|---|---|---|---|---|
| `torus-two-colours-cluster.md` | 12 (Errors 1-12) | 12 | 0 (Error 7 applied in its **first** of the two options the review offers; Error 12 needed no change) | the general same-coloured-pair statement (item (O3b)); the recursion of Section 6(a) |
| `torus-two-colours-meetings.md` | 12 (corrections 1-12 of Section 4) | 12 | 0 | the `staircase`; the two new legal continuations of the corner's West move; the `P-off` branch of the side meeting |
| `torus-two-colours-branches.md` | 9 numbered items (3.1-3.9), comprising 28 individual fixes, plus the gaps G1-G6 (the report's own refereeing note says "eleven corrections", which does not match the review's numbering) | 9 | 0 | the gaps G1 and G3 (the general same-coloured-pair statement) |
| `torus-two-colours-final.md` | 6 (R1-R6) | 6 | 0 | the strong form of the cluster report's Theorem 2, i.e. item (O3b) |

**Total: 39 corrections, 39 applied, 0 left unapplied.** Two of them (Error 7 of the
cluster review and R1 of the final review) were applied in the *weaker* of the two
options the review offers, and the "strong" form they would have produced is now
recorded as **open** in the reports themselves, with a pointer to the reviews. In four
places my own recomputation disagreed with the review, and the report follows the
recomputation; these are listed in Section 2.

## 2. The places where I did not follow the review literally

| where | the review says | what I did |
|---|---|---|
| meetings, correction 5, cell `(towards, away)` | "the pair is rigid only if `sigma(gamma) = towards`" | the pair is rigid only if `sigma(gamma) = **away**`: in that cell the `alpha`-arm's rule is `towards` (it is the trailer), so the leader's rule must be `away`. The other three readings are a swap, a collision and the `staircase`. The report says so; the *conclusion* of the cell (a `P` configuration) is the review's |
| branches, 3.4, the cell `from_B`/`perpendicular` of Lemma 5.1 | "one outcome `P`-**off**, the other `P`-distant" | on recomputation **both** outcomes are at perpendicular distance `1` from the line of the pair, so both are `P-off`. The cell is relabelled `P-off`, as the review asks |
| branches, 3.9, the cell `tau(gamma) = away` of Lemma 5.4 | one of the two `P*` cells is `P`-**off** | that cell is at perpendicular distance `2` from the line of the pair, so `P*` is correct there; only the other cell (the lone robot at `(-1,1)`) is relabelled `P-off` |
| branches, 3.8(b), the reading *towards the lone robot* | "the actual successor is: the middle `L` at `(x+1,0)`, the lone robot `Z` at `(x+1,1)`, the trailer `T` at `(x-1,0)`" | that successor omits the trailer's move (its rule is `sigma(c_T) = towards`, so it moves into the middle's vacated node). With the trailer's move the successor is the canonical `L` shape, as the report said; the report now writes the positions out. The review's *second* misidentification (the reading *perpendicular* with the lone robot staying put) is applied as stated |

## 3. What each correction was, and where it went

### 3.1 `proof/torus-two-colours-cluster.md` (review: `...-cluster-review.md`, 12 errors)

| # | the correction | where it is applied |
|---|---|---|
| 1 | the cell `to_W`/`perp`/`Idle` of the table of Lemma 5.6: the corner of the successor is `W`, not `N`; the successor is a B2 state and the cell is closed in two rounds, ending in `B+` | the verification of the cell, and the parenthesis of the cell `Idle`/`Idle`/`perp` |
| 2 | the cell `to_N`/`perp`/`perp`: the verification was geometrically wrong; the four outcomes are listed | the verification of the cell |
| 3 | the hand-off (vi): the claimed collision in three rounds cannot happen; the state is fatal by a four-round cycle | the table of Lemma 5.6, the hand-off (vi), and the reference in (vii) |
| 4 | Lemma 3.3(a): the `perp` reading is not "diverging"; the pair translates away from `Z` | Lemma 3.3(a), and the sentence of Lemma 3.4 |
| 5 | Lemma 3.3(b): the adversary's choices have to be specified in six readings, and `(perp, perp)` is argued by the translation | Lemma 3.3(b) |
| 6 | Lemma 3.3(b): the multi-round combinations have to be closed by an induction that tracks the colour actions | the induction at the end of Lemma 3.3(b), and the opening sentence of Section 6 |
| 7 | the caveat of Theorem 2 and of Lemma 3.4 has to be stated consistently, or the four-case analysis has to be added | **the first option**: the caveat is stated in Theorem 2, in Lemma 3.4, in Section 6(a) and in Section 7, item 1, and the colours report's Lemma B is cited for the regime in which it is settled. The four-case analysis (which would make Theorem 2 unconditional) is *not* carried out: it is new mathematics, and it is the same open item (O3b) |
| 8 | Section 6(a): "the pair never moves" and "move `Z` East" are both unjustified | Section 6(a) is rewritten; the conclusion of the file is now the conditional one of Theorem 2 |
| 9 | Section 6(b): the two branches of the frozen states are not exclusive | Section 6(b) |
| 10 | Theorem 2: the bound "at most four rounds" is not established with colour actions | Theorem 2 now carries the hypothesis "no rule carries a colour change", and a remark states what is open (the termination of the iteration) |
| 11 | nine slips of the verification paragraphs (two distances, one false collision, one pair of wrong names, one swap for a collision, one column/distance, one missing choice, and two "only the good play" passages) | Lemma 5.3, Lemma 5.4, Lemma 5.5, Lemma 5.6 and Section 5.7 (i) and (iii) |
| 12 | the two `F` rows of the table of Lemma 5.5: nothing to correct | a note in Section 10 recording the referee's verification |

### 3.2 `proof/torus-two-colours-meetings.md` (review: `...-meetings-review.md`, 12 corrections)

| # | the correction | where it is applied |
|---|---|---|
| 1 | Lemma 3.2 needs the hypothesis "reached in an execution of a correct algorithm" | Lemma 3.2 (and the note on the restriction inherited by Observation 2.3 and Theorem 5.2) |
| 2 | Observation 2.3 and Lemma 4.3: the caveat of the cluster report's Lemma 3.4 has to be mentioned, and the third robot has to be confined in the `Idle` case | Observation 2.3, Lemma 4.3 |
| 3 | Theorem 5.2, case (1): the rule `tau(gamma)` of the second arm was never analysed; three rows are missing, and three cells are wrong | Theorem 5.2 (statement and proof), and Section 9.2 |
| 4 | Theorem 5.2, case (2): the exception is spurious | Theorem 5.2 (statement and proof) |
| 5 | Theorem 5.2, case (3): five cells of the 16-cell table | the table of case (3) |
| 6 | Lemma 5.3: the setting line, the false perpendicular cell, the missing `tau(gamma) = towards` reading, one distance | Lemma 5.3 and the statement of Theorem 5.2, item 4 |
| 7 | Theorem 6.1: the coordinates of the perpendicular moves, and the collision when the middle moves along the line | Theorem 6.1 |
| 8 | Theorem 6.2: the colours of the two arms were swapped in points 4 and 5 | Theorem 6.2 (points 4, 5 and their proof) |
| 9 | Theorem 7.1: the "South" cell of the "the colour does not change" sub-case, and the swap/collision in round 1 | Theorem 7.1 |
| 10 | Theorem 7.2: the analysis of the head-on meeting used views that cannot occur; the correct argument is a collision in the meeting round itself; the last cell of the Variant; the case without the colour change | Theorem 7.2 |
| 11 | Remark 7.3 has to be adjusted to the new argument | Remark 7.3 |
| 12 | the terminology has to be aligned with the cluster report | the title, the headline, Section 3, Lemma 3.2, Sections 9.1, 9.3 and 12 |

### 3.3 `proof/torus-two-colours-branches.md` (review: `...-branches-review.md`, 9 numbered items, gaps G1-G6)

| # | the correction | where it is applied |
|---|---|---|
| 3.1 | Lemma 2.2: the "away" and the "`Idle`" bullets are false | Lemma 2.2 and the new Remark 2.2a; the statement is narrowed to the three readings that are proved |
| 3.2 | Remark 2.3: the observation is right, the closure does not follow | Remark 2.3 |
| 3.3 | Lemma 2.5: the "all-isolated" claim is false in seven of the sixteen readings | Lemma 2.5 and the new Remark 2.5a; the statement is narrowed |
| 3.4 | eight mislabelled cells in the tables of Lemmas 5.1-5.3, and two arithmetic errors | the three tables, their verifications, and the symbol table (which gains `P-line` and `P-off`) |
| 3.5 | Theorem 6.1 and Remark 6.2: the "Correction" note had the geometry backwards | Theorem 6.1 and Remark 6.2 |
| 3.6 | Corollary 4.3: the case division is garbled | Corollary 4.3 |
| 3.7 | Lemma 7.2: the "if and only if" about the region `R` is false | Lemma 7.2 |
| 3.8 | Theorem 7.4: one case is not analysed, and two outcomes are misidentified | Theorem 7.4 |
| 3.9 | Lemma 3.1's distances; Lemma 5.4's two cells; Lemma 5.5's superseded traces; the steps 2, 3 and 4 of the chain of Section 8 | Lemma 3.1, Lemma 5.4, Lemma 5.5 and Section 8 |
| G1, G3 | the two gaps that the report's Lemma 2.2 and Lemma 2.5 leave open | recorded in Remarks 2.2a and 2.5a, in the chain of Section 8, in the new item 2 of Section 9, and in the confidence section |
| G6 | the closure of the cluster report's residual | recorded in Remark 2.3 and in the new item 2 of Section 9: it is closed today only in the regime of the standard chain (the colours report's Lemma B) |

### 3.4 `proof/torus-two-colours-final.md` (review: `...-final-review.md`, 6 recommendations)

| # | the correction | where it is applied |
|---|---|---|
| R1 | Lemmas 4 and 5 and Section 8: the strong form of the cluster report's Theorem 2 is not established, and the report must not present it as such | the headline of Section 0, the bullet of Section 2.5, the entries of the two tables, the chain of Section 3, Section 8, and Section 13 |
| R2 | Section 3, step 2: the same asterisk | the table of Section 3 (steps 2 and 11) and the note below it |
| R3 | Remark 5.4: the "frozen" outcome of Theorem 5.1 of the meetings report is not stable under the bits | Remark 5.4 and the four entries of the two tables that cite it |
| R4 | Remark 6.2 was a mis-correction | Remark 6.2 (rewritten) and the list of known slips of Section 8 ("two" becomes "one") |
| R5 | the list of known slips | Section 8 |
| R6 | the confidence of Lemmas 4 and 5 | Section 11 (85% becomes 60%) |

Two further edits were made in the final report for **consistency** with the corrections of
the other three reports, and are marked as such in the text: the bullet of Section 2.5
about Lemma 2.2 of the branches report (that lemma is no longer proved in the reading
*away*), and Remark 3.1 (the cluster report's cell for the `march` state is a four-round
cycle, not "a collision in three rounds", after the cluster review's Error 3).

## 4. The state of the proof after the corrections

The corrections do not change any conclusion that the reviews said was right, and they
make three claims weaker, in the direction the reviews ask for:

* the **cluster report's Theorem 2** is now stated for the regime in which no rule
  carries a colour change, and it keeps the caveat of Lemma 3.4; the general
  same-coloured-pair statement (item (O3b)) is recorded as open, in the cluster report
  (Section 7, item 1), in the branches report (Remarks 2.2a and 2.5a, Section 9, item 2)
  and in the final report (Sections 0, 2.5, 3, 8 and 13);
* the **meetings report's Theorem 5.2** is no longer "exhaustive": two of the readings of
  the corner's West move, and the perpendicular reading of the retreat, are legal
  continuations, and they are listed in the statement of the theorem and in Section 10,
  item 3;
* the **branches report's Lemma 2.2 and Lemma 2.5** are proved only in the readings whose
  analysis is finished, and the two recursions they leave are recorded as the gaps G1
  and G3 of the referee report.

The parts the reviews **verified** are untouched: the classification of the
configurations and the 144 outcome tags of the two tables of the cluster report, the
standard chain and the spacing 3 of the meetings report (Theorem 8.2), the two block
cycles and the enumeration of the three bits of the final report, and the parity
obstruction of the colours report.

## 5. One pointer

While these corrections were being applied, a new file appeared in the repository,
`proof/torus-two-colours-samepair.md`, which attacks the very residual that the three
weakened statements point at (the strong form of Lemma 2.2 of the branches report). It
is **not** part of this batch and I have not touched it; I only record that it exists
and that its verdict — "the strong form is not a local lemma, and this file does not
claim to have proved it" — agrees with the state in which these four reports now are.

