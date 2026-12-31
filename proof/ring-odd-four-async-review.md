# Referee report: `proof/ring-odd-four-async.md`

Report under review: *Four oblivious robots on odd rings under ASYNC: terminating exploration*,
together with its code in `search/ring-odd-async/` (`mc.c`, `paper.py`, `ring4.py`, `symstrat.py`,
`minconf.py`, `run_all.sh`).

Referee's scripts: `search/ring-odd-async/review/`:
- `indep.py` is an independent re-implementation of Algorithms 5–8, written from the paper's text
  without reusing `paper.py`;
- `check.py` contains the equivariance test, the table comparison, the SSYNC exhaustive check,
  the replay of Theorem 1 and an ASYNC exploration search;
- `async_live.py` is an ASYNC fair-livelock search;
- `literal_ssync.py` gives an SSYNC counterexample to the literal line 23 for every odd $n$;
- `partners.py` brute-forces the "shared X" map of Lemma 3.

All the referee's checks together took under 30 s of CPU on one core. The livelock-robustness
check of §4 is `live_robust.py`, which is `async_live.py` restricted to states with at most one
tower of two robots.

## Verdict

| claim | verdict |
|---|---|
| (a1) Line 23 of Algorithm 6, read literally, makes Exploration-odd fail under SSYNC | **Correct.** The reviewer's counterexample below is simpler and holds for every odd $n \ge 9$. Calling it a "bug of the paper" needs one qualification: it is a defect of the printed pseudo-code, and the paper's own proofs describe the corrected rule. |
| (a2) The corrected Exploration-odd is correct under SSYNC for odd $9 \le n \le 21$ | **Correct, relative to the stated reading.** Independently confirmed for $n = 9, 11$. The tables agree with an independent transcription for every $n \le 21$. |
| (b) Theorem 1: the algorithm fails under ASYNC for every odd $n \ge 13$ | **Correct.** Replayed by hand and by an independent simulator for $n = 13, \dots, 25$. The generalisation holds. Two small presentation fixes are needed. |
| (b′) Failures for $n = 9, 11$ and fair livelocks | **Correct.** The witnesses and the state counts are reproduced exactly by an independent search ($n = 9, 11$). |
| (c1) Lemma 2: a persistent algorithm is ASYNC-correct iff it is sequentially correct | **Correct with fixes.** Two points must be made explicit: the induction that keeps configurations sequentially reachable, and nondeterministic (symmetric-view) moves. |
| (c2) Lemma 3: the partner map and the S-tower-plan/4-block conflict | **Correct with fixes.** The partner formulas in the text are each right for only one sign of the move (the code is right). The sentence "so no algorithm that uses both steps is persistent" is stronger than what is proved. |
| (c3) The SAT/MaxSAT computation ($h-2$ conflicts) | **Correct as a computation.** Reproduced for $h = 3, \dots, 9$, and the partner map was checked by brute force for $h \le 12$. Its meaning depends on a restriction that must be stated: each $X$ enables only its lagging twin. |
| (d) Literature verdict | **Plausible.** The reviewer's spot searches found nothing that contradicts it. |

The overall status in §0 ("not solved; the SSYNC algorithm fails under ASYNC; …") is accurate.

## 1. The model against the paper

- **ASYNC.** [Lamani2010Ring, §2] gives "the CORDA model with the following constraint: the Move
  operation is instantaneous … a robot can move according to an outdated view". This matches §1
  of the report and the semantics of `mc.c`: a robot is either idle or holds one pending move,
  whose direction was fixed at its Look. A Look that yields "stay" is a null cycle. Fairness:
  "each robot is activated infinitely many times". This also agrees.
- **Multiplicity detection.** The paper says "Each robot can detect whether several robots are on
  the same node or not", which is weak multiplicity. But its formal view uses "$d_i(t)$ the
  multiplicity of robots on $u_i$", which could be read as strong multiplicity. This does not
  matter for any claim:
  - under SSYNC (fixed reading), no configuration with a tower of 3 or with two towers is
    reachable (checked exhaustively for $n = 9, 11$);
  - every configuration in Theorem 1 and in the $n = 9, 11$ witnesses has at most one tower of
    exactly 2 robots, so a strong and a weak view coincide there.

  The report should add one sentence saying so.
- **The rest of the model.** The paper confirms:
  - initial configurations without towers ("initially every node of the ring contains at most
    one robot");
  - an unoriented ring;
  - a symmetric view lets the adversary choose the direction;
  - termination means "the algorithm eventually stops".

  The report's requirement that a final configuration contain a tower comes from the survey
  primer. It is not used anywhere.
- **The SSYNC algorithm in the paper.** The appendix is explicitly for the ATOM model, and its
  conclusion poses the CORDA question (item 2). The report quotes this correctly.

## 2. Transcription of Algorithms 5–8

The reviewer compared `paper.py` line by line with the arXiv appendix (pp. 14–22). Separately,
the reviewer wrote `review/indep.py` from the paper's text alone. It uses generic notions, namely
runs of occupied nodes, reflection axes found by search, and the nearest occupied node along each
direction, rather than the gap-index arithmetic of `paper.py`.

**Results.**
- **Equivariance.** `indep.py` commutes with all rotations and reflections: 0 violations for
  $n = 9, 11$, both readings.
- **Agreement.** `indep.py` and the report's tables `tables/paper-{fixed,literal}-n.txt` agree on
  every robot of every multiset of 4 positions, for $n = 9, 11, \dots, 21$ and both readings:
  **0 disagreements**.

**Interpretation choices.** Each point the text leaves open, and whether the report's reading is
forced:

| # | point | report's reading | forced? |
|---|---|---|---|
| 1 | Algorithm 5 as printed runs Phase 3 only when a configuration has a tower *and* a tower plan, which is impossible. So a configuration with a tower would run Phase 1, which is undefined for it. | tower-block or tower-sole: stay; tower: Phase 3; plan: Phase 2; otherwise Phase 1 | **Forced.** The literal text is not executable. |
| 2 | Distance(me, symRobot) | edges of the twin arc that contains no other robot | **Essentially forced.** With the shortest-path distance, both pairs can have the same parity (for example $h=6$, $(a,c,b) = (2,1,3)$), and then "SymRobotEv/Od" is undefined. The reviewer also notes that for $n = 13$ the two readings agree on $C_0$ and $C_2$, so for $n = 13$ Theorem 1 does not depend on this choice. |
| 3 | distance(RobotAxes) $= c$ in edges, and "1.block" means adjacent robots | as stated | Forced by the proofs (Lemma 6: "at least two empty nodes …"). |
| 4 | Line 23 | fixed and literal, both checked | See §3. |
| 5 | "closest isolated robot" (line 35): the hole to the block, or the shortest-path distance to the nearest block robot | the hole | **Not stated in the report.** Immaterial: the reviewer's `CLOSEST='sp'` variant gives identical tables for $n = 9, 11, 13$ and the same SSYNC verdict for $n = 9, 11$. |
| 6 | "isolated" in Phase 3 | no occupied neighbouring node | Natural. It is in the report's caveats. If instead every single counts as isolated, then in $C_5$ the robot on 7 steps onto 8, giving two towers. In the transcription every robot then stays, so node 0 is still never visited. The paper does not define two-tower behaviour, so this alternative is not fully settled. |
| 7 | Configurations with two towers, or a tower of $\ge 3$ | everybody stays | **Not stated in the report.** Unreachable under SSYNC with the fixed reading (checked for $n = 9, 11$), so (a2) does not depend on it. Not used by Theorem 1 or by the $n = 9, 11$ witnesses. Under ASYNC such states are reachable. For $n = 9, 11$ the reviewer checked that a fair livelock exists without them (§4). |
| 8 | Phase 3, line 4 ("move towards the isolated robot") and line 23 ("through the hole we share") | the direction of the nearer other single, and the direction whose first occupied node is the tower | Forced in every case that occurs. |
| 9 | A-tower-plan, Phase 2: middle robot | moves toward the end without a robot at distance 2 beyond it | Forced. |

**Fix T1.** Add choices 5 and 7 to §3 of the report, with the facts above: 5 is immaterial, and 7
is unreachable under SSYNC.

## 3. Line 23: a bug of the paper or an artefact?

**It is a genuine defect of the printed pseudo-code.**
- In the paper, the `else` of line 27 is aligned with the `if` of line 23. So it applies to every
  robot whose twin distance is not "even and $> 2$". That includes the A twins with $E = 2$.
- Attaching the `else` to line 24 instead would be a different and worse reading: the A twins with
  $E > 2$ that are not in a 1.block would then move outward.
- The literal rule contradicts the paper's own proofs:
  - Lemma 8 ($E < O$, $c \ne 1$) says "R3 and R4 are the only robots allowed to move";
  - Lemma 6 (case $E \ne O+1$) discusses R1 and R2 moving only when they are in a 1.block.

So the proofs describe the fixed rule. The report's correction is the one the proofs intend.

**Fix L1.** Change the parenthesis "(Lemma 6 overlooks it)" in §3 to "the printed pseudo-code
disagrees with the proofs of Lemmas 6 and 8, which assume that only R3 and R4 move". The paper's
*intended* algorithm is not wrong under SSYNC on the checked range. Its printed text is.

**A simpler and general counterexample (literal reading, SSYNC), suggested for the report.**
Start $\{1,3,5,7\}$ on any odd $n \ge 9$.
- The holes are $2,2,2,n-6$. So the A twins are $\{3,5\}$ with $E = 2$, the B twins are
  $\{7,1\}$ with $O = n-6 \ge 3$, and $c = 2$. Since $E \ne O+1$, the literal rule moves both
  pairs outward.
- **Round 1.** The scheduler activates only the robots on 1 and 3. Both move to node 2, giving a
  tower on 2 and singles on 5 and 7.
- **Phase 3.** No robot is at distance 1 or 2 from the tower, and there is no tower-guide. The
  single on 5 is isolated and not at distance $h$, so it may move away from the tower.
- **Round 2.** Only the robot on 5 is activated and moves to 6.
- **Final configuration.** The tower is on 2 and the singles are on 6 and 7. The singles are
  adjacent, so neither is isolated, and the configuration is not a tower-sole. It is terminal.
  Only nodes 1, 2, 3, 5, 6, 7 have been visited.

`review/literal_ssync.py` checks this for every odd $n$ from 9 to 39. Under FSYNC the same start
gives two towers (on 2 and 6), which is the mechanism the report describes.

**Independent SSYNC check** (`check.py ssync 9 11`). Robots are labelled, every non-empty set of
robots may be activated, and the search runs over (positions, visited set):

| n | reading | reachable | exploration | fair livelock |
|---|---|---|---|---|
| 9 | fixed | 5400 | ok | none |
| 9 | literal | 5670 | fails (terminal at tower 1 with singles 5 and 6; nodes 3 and 7 unvisited) | 6 SCCs |
| 11 | fixed | 12012 | ok | none |
| 11 | literal | 12870 | fails | 6 SCCs |

The counts 5400 and 12012 are exactly $n$ times the report's rotation-reduced counts
(600 and 1092).

## 4. Theorem 1, replayed

The reviewer replayed it by hand for $n = 13$ and with `check.py replay` for
$n = 13, 15, \dots, 25$, under both readings. Each Look decision and the final state are checked
by assertion. Robots are named by their initial node.

| step | configuration | event | check |
|---|---|---|---|
| 0 | $C_0 = \{1,4,5,8\}$, holes $3,1,3,6$, axis $i \mapsto 9-i$ | Look r4 → −1, Look r5 → +1 | A pair $\{8,1\}$ with $E = 6$; B pair $\{4,5\}$ with $O = 1$; $c = 3$; $E \ne O+1$. The A pair does nothing because $c \ne 1$, and the B pair moves outward. ✓ |
| 1 | $C_1 = \{1,3,5,8\}$, holes $2,2,3,6$, asymmetric | Move r4 → 3; Look r1 → +1 | One 2.block of size 3, $\{1,3,5\}$, with $d = 2 > 1$, so the border robots move inward. The move prescribed now for r5 is −1, so r5's pending +1 is **stale**. ✓ |
| 2 | $C_2 = \{1,3,6,8\}$, holes $2,3,2,6$, axis $i \mapsto 9-i$ | Move r5 → 6 (stale); Look r4 (on 3) → −1 | $E = 6$, $O = 3$, $c = 2$, $E \ne 4$. Only the B pair $\{3,6\}$ moves outward. ✓ |
| 3 | $C_3 = \{2,3,6,8\}$ | Move r1 → 2 (stale: nothing is prescribed for it in $C_2$ or $C_3$) | ✓ |
| 4 | $C_4$: tower on 2, singles on 6 and 8 | Move r4 → 2 (stale) | Distances to the tower are 4 and 6. Nodes 0, 1, 3, 4 are empty, so there is no tower-guide and no robot at distance 1 or 2. ✓ |
| 5 | $C_5$: tower on 2, singles on 7 and 8 | Look r5 (on 6) → +1, Move → 7 | The singles are adjacent, so neither is isolated. It is not a tower-block, and not a tower-sole because the distances are 5 ≠ 6. No robot is pending and every robot stays. **Terminal.** ✓ |

The nodes visited are $\{1, \dots, 8\}$, so nodes $0, 9, \dots, n-1$ are never visited. The
execution is fair: every robot completes cycles forever, as null cycles after $C_5$. The trace is
identical to the shortest witness that `mc` prints for $n = 13$ (rerun by the reviewer).

**The generalisation to all odd $n \ge 13$ holds.** Each condition, and where it is needed:

| condition | holds when |
|---|---|
| $C_0$ and $C_2$ symmetric with $E = n-7$ even and $\ge 6$ | always ($n$ odd, $n \ge 13$) |
| $C_1$ asymmetric (holes $2,2,3,x$ with $x \ne 2, 3$) | $x = n-7 \ge 6$ |
| $E \ne O+1$ in $C_2$ | $n \ne 11$ |
| in $C_5$, both singles within distance $h$ of the tower and the distances unequal | $n \ge 13$ |

**Presentation fixes for Theorem 1.**
- **T2.** For $n \ge 15$ the single on 8 is *also* enabled in $C_4$: it is isolated and at
  distance $6 \ne h$. The proof should say that the adversary activates only the single on 6 in
  $C_4$, and that the single on 8 does its next Look in $C_5$, where it stays. As written ("Every
  robot stays, and no robot is pending") the claim is true, but the reader has to check this
  point unaided.
- **T3.** Name the stale moves explicitly. There are three: r5 at $C_1 \to C_2$, r1 at
  $C_2 \to C_3$, and r4 at $C_3 \to C_4$.

**Independent ASYNC checks** (`check.py async 9 11`, `async_live.py 9 11`):
- **Exploration.** There are 14572 states for $n = 9$ and 79871 for $n = 11$, avoiding node 0.
  These are identical to `mc`. The shortest witnesses are the report's:
  - $n = 9$: start $\{1,3,6,7\}$, ending with a tower on 2 and singles on 6 and 7;
  - $n = 11$: start $\{1,4,6,10\}$, 12 steps, ending with a tower on 9 and singles on 1 and 2.
- **Fair livelock.** One fair non-terminating SCC exists for $n = 9$ (236412 labelled states,
  which is $9 \times 26268$) and for $n = 11$ ($561990 = 11 \times 51090$).
  - So property L fails, as the report says.
  - The report's state counts for $n = 9, 11$ are in fact complete, although §5 calls them
    partial.
  - **Robustness (reviewer's check, n = 9).** States with two towers or a tower of 3 are
    reachable under ASYNC (1836 of them for $n = 9$), and there convention 7 applies. The
    reviewer therefore removed all such states and searched again (`review/live_robust.py`).
    A fair non-terminating SCC still exists that uses only configurations the paper specifies,
    for both $n = 9$ and $n = 11$. So for these $n$ the livelock does not depend on the
    convention. **Fix A1:** the report should state that this robustness was checked only for
    $n = 9, 11$; for $13 \le n \le 21$ the livelock verdict is relative to the convention, unless
    it is rechecked the same way.

## 5. Lemma 2

The argument is right. Two points should be written out.

- **(F1) Sequential reachability.** Persistence is defined only for configurations reachable
  under the sequential scheduler. The proof must therefore carry, by induction, the conjunction
  of two facts:
  1. the current ASYNC configuration is sequentially reachable;
  2. every pending move is prescribed in it.

  Fact 2 at a Move gives fact 1 for the next configuration. As written, the proof uses
  persistence at ASYNC configurations without saying why they are sequentially reachable.
- **(F2) Nondeterministic moves.** When a robot's view is symmetric the adversary picks the
  direction, so "the move prescribed" is a set of moves. Persistence should read: for every
  allowed $m_L$ and $m_R$, the move $m_L$ is still allowed after $m_R$. With this reading the
  proof goes through unchanged. Exploration-odd never moves a robot whose view is symmetric, but
  Lemma 2 is stated for every algorithm.
- **(F3) "Sequential executions are ASYNC executions" (the "only if" direction).** This needs one
  line on fairness. A robot that is enabled infinitely often but never moves, which weak fairness
  allows, must still complete cycles in ASYNC. Schedule its Looks at moments when it is disabled
  (null cycles). This is possible because it is not enabled forever.

The "if" direction's fairness argument is correct: a robot that is enabled forever Looks; by
persistence its move stays prescribed; and it eventually Moves.

## 6. Lemma 3 and the SAT/MaxSAT computation

**The partner map.** `review/partners.py` places the four twin moves on actual rings for every
$(a,c,b)$ with $h \le 12$. It computes $X$ up to rotation and reflection and checks three things:
1. two twin moves give the same $X$ exactly when their undirected edge keys are equal or are
   partners under the code's map, namely A-edge $(a,b) \leftrightarrow (b+1, a-1)$ and B-edge
   $(a,b) \leftrightarrow (b,a)$;
2. no third key gives the same $X$;
3. self-paired keys give a symmetric $X$.

There were no mismatches for $h = 3, \dots, 12$. So `symstrat.py` and `minconf.py` encode the
right constraint.

**Error in the prose (fix S1).** The two formulas in Lemma 3 are each right for only one sign of
the move:
- A pair:
  - inward ($2a \to 2a-1$): the partner is the A-move of $(b+1, c, a-1)$, as written;
  - outward ($2a \to 2a+1$): the partner is the A-move of $(b, c, a)$, not $(b+1, c, a-1)$;
- B pair:
  - inward ($2b+1 \to 2b$): the partner is $(b, c, a)$, as written;
  - outward ($2b+1 \to 2b+2$): the partner is $(b+1, c, a-1)$.

The simplest fix is to state the lemma for undirected edges, as the code does.

**Terminology (fix S2).** The 4-block's move is described as "the A twins stepping outward". In
the lemma's own convention it is an *inward* A-move: the A hole $2h-2$ shrinks, giving the holes
$(1, 2h-3, 2, 1)$. With that reading it matches the upper sign and the partner $(1,1,h-2)$, which
is the S-tower-plan. That is the point of item 1, and it is correct.

**Overstatement (fix S3).** In item 1, "So no algorithm that uses both steps (Exploration-odd
does) is persistent" does not follow. Lemma 3 shows only that $X^\ast$ would have to enable *two*
lagging robots: the middle robot toward the end next to the isolated robot, and the far end
outward. Persistence does not by itself forbid that. Following it one step, the far end's move
leads to $(h-2, 2, 0)$. There persistence would force the B twins, which are adjacent, to step
onto each other and create a tower. That move is outside the report's family but not outside all
algorithms.

So the sentence holds:
- within the family of item 2 (towerless twin moves except at F, and each $X$ enables only its
  lagging twin); or
- for Exploration-odd specifically, whose Phase 2 rule at $X^\ast$ (the middle robot moves *away*
  from the isolated robot) matches neither completion. Its non-persistence is in any case shown
  directly by $C_0 \to C_1$.

The same remark applies to §0 ("within the natural family … persistence cannot hold"). The
family must be defined to include "an $X$ enables only its lagging twin". The report's own
hand-worked remark about enabling both lagging robots is, rightly, labelled as not a proof.

**The computation.** The reviewer reran it: `symstrat.py 3 9` is UNSAT for every $h$, and
`minconf.py 3 8` gives minimum costs $1, 2, 3, 4, 5, 6 = h-2$, as reported. $h = 9, 10$ were not
rerun.
- The encoding forces exactly one move at each non-F point, and acyclicity through rank
  variables, which together with "exactly one move" gives reachability of F. This matches the
  stated family.
- The F/4-block conflict is not counted, because F has no encoded move. This is consistent with
  "at least $h-2$" being a count that excludes the $X^\ast$ conflict. Say so in the text.

## 7. The checker `mc.c`

The reviewer read the code.
- **Liveness.** It searches for an SCC whose internal edges carry all four robot labels, outside
  terminal states. This is complete and sound for fair non-termination, because a terminal state
  has only self-loops and so is a singleton SCC.
- **Tarjan.** The low-link of a finished node is overwritten with a negative component tag only
  after the parent's low has been updated, so the bookkeeping is right.
- **Exploration.** The BFS avoids node 0 and stops at the first terminal state. Using node 0 is
  valid by rotation, since every start without towers is included.
- **Robots in a tower.** Co-located robots read the same table entry, so they get the same
  decision. Decision 3 ("either direction") is never produced by `paper.py`. This is correct,
  because no moving robot has a symmetric view in this algorithm.

The independent Python checker reproduces every number it was asked to (§§3–4), so the reviewer
considers `mc` validated for $n \le 11$, and by the table agreement also for its inputs up to
$n = 21$.

## 8. Literature

The reviewer did a spot check, not a full re-search:
- a web search for four oblivious robots on odd rings under ASYNC;
- the Bonnet–Défago–Petit–Potop-Butucaru–Tixeuil SSS 2012 brief announcement and its HAL version,
  which concern *exclusive perpetual* exploration and so are not relevant;
- a search for Lamani's thesis, which was not found.

Nothing answering the question turned up. One nuance is worth recording: the arXiv abstract says
"no deterministic exploration is feasible with less than five robots whenever the size of the
ring is even". The report correctly notes that the impossibility is proved only for even $n$. The
verdict ("no published answer, about 85%") is reasonable. The items the report could not access
(Lamani's thesis, the SIROCCO version) are also inaccessible to the reviewer.

## 9. Summary of required fixes

1. **T1.** In §3, list the two unstated choices: the "closest" metric (immaterial) and the
   behaviour with two towers or a tower of $\ge 3$ (unreachable under SSYNC).
2. **L1.** Reword "Lemma 6 overlooks it": the printed pseudo-code contradicts the paper's own
   proofs of Lemmas 6 and 8. Optionally add the general literal-reading counterexample
   $\{1,3,5,7\}$ (§3 above).
3. **T2, T3.** In Theorem 1:
   - for $n \ge 15$, note that the single on 8 is enabled in $C_4$ but is not activated before
     $C_5$;
   - name the three stale moves.
4. **A1.** Say that the ASYNC fair livelocks were found with the "everybody stays" convention for
   two towers and towers of 3, and that for $n = 9, 11$ the livelock persists without them (reviewer's
   check). In §5, the state counts for $n = 9, 11$ are complete.
5. **F1–F3.** In Lemma 2, add:
   - the induction on sequential reachability;
   - the set-valued (nondeterministic) moves;
   - the fairness remark for the "only if" direction.
6. **S1–S3.** In Lemma 3:
   - correct the partner formulas for the outward moves, or state the lemma for undirected edges;
   - call the 4-block's move an inward A-move;
   - restrict "no algorithm that uses both steps is persistent" to the family in which each $X$
     enables only its lagging twin (or to Exploration-odd itself), and do the same in §0.

None of these affects the main results: Theorem 1, the SSYNC confirmation with the corrected
line 23, and the open status of the question.
