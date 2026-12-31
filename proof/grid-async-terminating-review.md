# Referee report: `proof/grid-async-terminating.md`

Report under review: terminating grid exploration under ASYNC, phi = 1, no chirality: four robots suffice,
and three (very likely) do not. Code: `search/grid-async-stop/` (`model.py`, `alg4.py`, `async4.py`,
`seqgait.py`, `game3c.py`, `merge4.py`). The referee's scripts are in `search/grid-async-stop/review/`.
Total CPU time is about 2 minutes, on one core.

## Verdicts

| Claim | Verdict | Confidence |
|---|---|---|
| **A.** 4 robots with 5 colours, ASYNC, phi = 1, no chirality, towers, corner start, every m x n grid with m, n >= 3 | **Correct.** The model matches Nagahama et al. I confirmed the algorithm with an independent re-implementation, an independent ASYNC checker and an independent column-by-column pattern check. The proof is sound; one editorial fix and one presentational fix are listed below. | 97% |
| Lemma 1 (sequential implies ASYNC-robust) | **Correct** as stated and proved. | 99% |
| **B.** 3 robots cannot under SSYNC, any number of colours | **Not proved; a sketch, as the report says.** Lemma B2 is confirmed by an independent re-implementation. Three gaps are not acknowledged in the report: (i) the quantification over initial configurations; (ii) a "central node" conclusion that is false for some allowed starts; (iii) composite runs along a row in B4. They are listed below, together with the gaps the report already acknowledges. | That B is true: about 80%. That the sketch is complete: below 50%. |
| Literature verdict (nothing in the literature closes 3-6) | **Agree.** | about 85% |

The survey wording recommended in Section 7.4 of the report is appropriate, provided "three robots are
believed impossible" stays hedged.

## 1. Model check against Nagahama, Ooshita, Inoue (IJNC 12(1), 2022)

I read Sections 2.1-2.4 and 3, and Sections 4.3.5-4.3.6, of the local PDF. Each point below agrees with
the report.

- **Colour visibility in ASYNC.** The paper says: "The robot may change its color at the end of the
  Compute phase. If the robot decides to move, it moves instantaneously to a neighboring node during the
  Move phase."
  - A robot is never seen on an edge.
  - A new colour is visible before the move.
  - A robot "can move based on the outdated snapshot". The paper's own case analysis in Section 4.3.6
    ("finishes the compute phase of R5 before ...") confirms this reading.
  - The algorithm never recolours and moves in the same action. So it is also safe under the other
    reading, where the colour appears only with the move. I checked that reading too (Section 2 below).
- **View at phi = 1.** The view is:
  - the robot's own colour;
  - the multiset on its own node, which includes itself;
  - the multisets on its four neighbours;
  - bottom for a neighbour that does not exist.

  This is exactly the 6-tuple of Section 2.2.2.
- **No chirality.** The robot obtains all eight views. "If several views of robot r match some guard or
  some view of r matches several guards, one combination of a view and a rule is selected by the
  scheduler." Both `model.actions` and my checker enumerate all 8 frames and all rules, so a symmetric
  view gives the adversary every world direction in its orbit.
- **Enabled and terminal.** The paper calls a robot *enabled* if some view matches some guard, even when
  the action is null. `model.py` instead treats a null action as "not enabled".
  - This makes no difference here, because the table has no null rule.
  - My checker uses the paper's definition, guard matching, and finds the same unique terminal
    configuration.
- **Towers and the start.** Towers are allowed during the execution and in the start: the paper's own
  Algorithm 11, the 6-robot ASYNC algorithm, starts with the tower {W, B} at v_{1,0}.
  - Solvability is existential: "there exists an initial configuration C0".
  - So the designated start m@(0,0), {a,b}@(1,0), c@(2,0) is of the kind the paper allows.
  - It also needs the same m, n >= 3 as Algorithm 11.
- **Fairness and termination.** The paper defines terminating exploration as: (1) every node is visited,
  and (2) the execution has a suffix in which no robot is enabled. The report states this correctly.

**One editorial point.** "Six robots, three colours" for Section 4.3.6 is correct: the initial
configuration lists five nodes, one of them a tower.

## 2. Theorem A: independent checks

All of the following scripts were written from the rule list in Section 4.1 of the report only, and import
nothing from the authors' `model.py` or `alg4.py`.

### Re-implementation (`review/indep4.py`)

- Each guard is written as a tuple of sets of allowed multisets.
- Matching uses the 8 elements of D4 as permutations of N, E, S, W.
- "Enabled" is guard matching.

### Strict sequential run (`python indep4.py seq 20`)

- All 324 grids with 3 <= m, n <= 20 are OK.
- At every step, exactly one robot is enabled.
- That robot has exactly one world action (over every frame and every rule), and the action is never
  combined (a recolour and a move) and never null.
- The run ends in a terminal configuration with every node visited.
- All 22 rules are used. The step count on 25 x 25 is 3735, matching the report.
- Large grids, also OK: 3 x 60, 60 x 3 and 31 x 47.

### Independent ASYNC checker (`python indep4.py async 10`, 0.9 s)

- **State.** The state is (configuration, pending action of each robot, visited set).
- **Events.**
  - A Look fixes the world action; the adversary chooses among all matching frames and rules, on the
    current, possibly later stale, snapshot.
  - The colour change is a separate event, visible from then on.
  - The Move is a separate event.
  - The events of all robots interleave arbitrarily.
- **Results.** On all 64 grids with 3 <= m, n <= 10:
  - the event graph is acyclic;
  - there is exactly one terminal state, and it has visited every node;
  - at most one robot is ever enabled, and at most one action is ever pending.
- **The other colour reading** (colour visible only with the move, `review/mutate.py`): the same holds on
  every grid with 3 <= m, n <= 8.

### Mutation tests (`review/mutate.py`)

These test whether the checker can see faults:

- Widening G6 so that two robots become enabled is caught: on 4 x 4, 13 terminal states, of which 12 have
  unvisited nodes; at most 2 robots are enabled.
- Making R2 recolour and move at once is caught: IMPURE in the sequential run, and bad terminal states in
  the ASYNC check.
- One harmless widening (C1 accepting the marker on its sides) correctly passes.

### The move-or-colour property and Lemma 1

- Every rule in the table is either a pure recolour or a pure move. This is checked at every step.
- The proof of Lemma 1 is correct. The essential facts are:
  - a Look by a robot that is not enabled is a null cycle;
  - the unique enabled robot r is the only robot that can change the configuration, so r's snapshot
    cannot be stale when it acts;
  - a pure action is one atomic event;
  - fairness gives liveness.

  One small point. After a pure recolour, r still has a null Move phase pending, and r may itself be the
  next enabled robot. It acts after its current cycle ends, by fairness. The proof covers this implicitly.

### Induction over columns (`review/pattern.py`)

The report's "length independence" paragraph is informal, but correct. I checked the exact rule sequence
it implies, for all 196 grids with 3 <= m, n <= 16:

```
B1 (C1 A1 B1)^(m-3) R1 R2 B1 (C1 A1 B1)^(m-3)  H1..H8
[ (C1 A1 B1)^(m-2) R1 R2 B1 (C1 A1 B1)^(m-2)  G1..G9 ]  for x = 1..n-2
  (C1 A1 B1)^(m-2) R1 R2 B1 (C1 A1 B1)^(m-2)            for x = n-1, then terminal
```

There were no mismatches. This sequence also gives the exact count of 6mn - 15 steps (3735 on 25 x 25).

**Suggested tightening (not an error).** Make the induction the following explicit argument.

- Every configuration listed in Section 4.1 is a translate of one of finitely many templates:
  - the inchworm in a column, with its rows and its neighbouring columns empty except the marker;
  - the reversal at the south wall;
  - G1-G9, and H1-H8.
- The view of each robot depends only on its 3 x 3 neighbourhood: its row class (0, 1, interior, m-2,
  m-1) and its column class (0, 1, interior, n-2, n-1).
- So "exactly one enabled robot, unique action" needs checking only on the finitely many template
  instances. The grids with m, n <= 8 contain every class combination, and they pass.

Stated this way, the computer check up to 25 x 25 becomes a proof for all m, n >= 3, not just evidence.

### Small errors in the report

1. **Section 5, "How the rule table was debugged":** it mentions "H9 against C0", but the final table has
   no rule H9. Fix: say this refers to an earlier draft, or delete it.
2. **Section 4.1, "Column 0":** it says "the trace is steps 22-30 of `alg4.py` on 6 x 4". Counting the
   initial configuration as step 0, H1 is step 23 and H8 is step 30. Fix: "steps 23-30".
3. **Section 4.1, "Length independence":** "the same form for all m >= 4" is stronger than needed. The
   pattern above holds already for m = 3 and n = 3. This is harmless.

The authors' own scripts reproduce:

- `alg4.py 12`: 100 grids, 0 bad.
- `async4.py`: on the grids it was run on here, it agrees with the independent checker.
- `seqgait.py`: K=3, D=5 gives no nontrivial SCC; K=4, D=4 gives 0 translating SCCs; K=5, D=3 gives 1.
- `merge4.py 9`: every merge to 3 or 4 colours conflicts.

As the report says, `merge4` only shows that *this* table needs 5 colours.

## 3. Claim B: what is proved and what is missing

### Lemma B1 (the mirror principle)

Correct. In fact it holds for every configuration, not only for symmetric ones: the mirror image of a
wall-free execution segment is an execution. Its use is that, from a sigma-invariant configuration (all
robots on line l, so each robot is fixed by sigma), both futures start at the *same* configuration.

**Missing sentence.** After the adversary picks the mirrored future, it must follow the
sigma-*conjugate* of its B2 strategy. That conjugate is again a safe strategy, because the game is
D4-invariant. Please state this.

### Lemma B2 (the interior game)

I confirmed it with an independent re-implementation, `review/game_indep.py`. It computes the adversary's
freedom as the stabiliser in D4 of the labelled view, instead of the hard-coded case split of `game3c.py`.

| Run | States | Controller wins | Connected starts lost | Phase 2 starts | Starts with drift > 2 |
|---|---|---|---|---|---|
| D = 5, R = 2 | 24 843 | 900 | 0 | 948 | 0 |
| D = 4, R = 2 | 11 163 | 756 | 0 | 588 | 0 |

These numbers are identical to `game3c.py`. `game3c.py 5 1` also gives drift <= 1.

`review/game_indep_all.py` adds *all* configurations of side <= 2 as starts, disconnected ones too:

- none is lost;
- there are 1692 phase-2 starts, none with drift > 2.

Both over-approximations are sound for an impossibility proof:

- generic colours give the adversary less freedom than equal colours would;
- the global controller is at least as strong as the algorithm.

### Gaps in Claim B

**G1. The quantification over starts does not match the paper. Claim B is too weak as a lower bound.**

- The paper's solvability is "there exists an initial configuration C0", and C0 may depend on the grid
  and may lie anywhere: in the interior, or at the middle of a side.
- Nagahama et al.'s Theorem 1 handles every start. Claim B fixes starts within d0 of the border.
- So even if Claim B were proved, it would not establish "three robots cannot" in the paper's sense.
- Fix: quantify over all C0, including interior starts. The interior case is a free period from the
  start, so B2-B4 apply with "information carried in" replaced by the start's colours.

**G2. The conclusion "the central node is never visited" is false as stated for some allowed starts.**

- Take a start within d0 of the middle of the north wall, which Claim B allows. The first run (B4
  exempts it) can be an aligned dive straight down the central column. Its direction is fixed by the
  wall, so no mirror choice is available.
- Fix: replace "the central node" by "a node at distance > C from the border and from the start's row
  and column". Such a node exists when min(m, n) > 4C + O(1).
- B4 already allows "one row or column through the start region"; the Conclusion forgets it.

**G3. B4 omits composite runs along a row.**

- σ_l for a *row* l mirrors north and south only. The east-west order of the colours survives, so the
  east-west heading survives.
- So the robots can repeat: a short run east on row l, a non-aligned excursion (drift <= 2, with the
  north-south sign chosen by the adversary), a short run east on row l ± 1, and so on.
- This is neither a single "long run" (B3) nor bounded, so the sign-game sentence of B4 does not cover
  it.
- It is harmless, because it stays within O(L) of one row. But B4 needs an argument for it, for example:
  - fix the adversary's sign policy as a finite-state rule (e.g. keep the partial sum in [-L, L]);
  - observe that the composite motion, up to translation, is then finite-state and deterministic;
  - conclude that it is eventually periodic, so it either stops turning within bounded time or goes to
    a wall.

  Then redefine a "long run" to include it.

**G4. B2 does not cover every way a free period can start.**

- B2 covers connected starts and, by my check, every start of side <= 2.
- A free period may begin after a wall phase from a disconnected configuration of side 3-5.
  - For side > 5 the robots are invisible to each other, and the "pairs and singles cannot travel"
    argument applies.
  - Side 3-5 is still uncovered.
- Fix: run phase 1 with starts = all configurations of side <= 5. Phase 1 needs some care here: spread
  > D should not count as a controller win when it is caused by an isolated robot.

**G5 (acknowledged by the authors). There is no walled analogue of B2.**

- What is missing is a game in a half-plane strip bounding how deep a non-aligned configuration can go
  while keeping one robot within sight of the wall.
- The idea is plausible: a pair cannot travel, so a robot left on the wall as an anchor bounds the
  depth. But it is not checked.

**G6 (acknowledged by the authors). Lemma B5 and the corners are informal.**

- In particular, "after a reset the adversary chooses the heading towards the nearer corner" needs the
  non-aligned drift that follows the reset to be sign-controlled as well.
- B1 gives this, since the drift is perpendicular to the dive column. But it should be written out.

### Why the claim is plausible

Three facts make the claimed mechanism convincing:

- three robots make progress in the interior only while aligned, and lose the side there;
- no robot can be left as a marker, because a pair cannot travel;
- finite-state wall walks dive only within L_w of a corner.

That is why the probability that B is true is high. But the sketch is not yet a proof. The verdict
"claim with a detailed proof sketch" is right, and with G1-G4 added the confidence that the sketch is
complete "as written" should be lowered (65% in the report).

## 4. Literature

- **Semantic Scholar** forward citations of arXiv 2102.06006, fetched again on 21 October 2026:
  - Bramas et al., TCS 2026;
  - Bramas et al., SSS 2024;
  - Altisen et al., ICDCS 2026;
  - "Techniques to Break Symmetry and Periodicity in Grids with Asynchronous Robots" (SN Computer
    Science 2025);
  - Kim et al., Computer Journal (MIS).

  This is the same list as the report's.
- **Web searches** ("extended" mode) found no 2024-2026 work on terminating grid exploration with
  ASYNC, phi = 1 and no chirality.
- **Bramas et al. (TCS 2026).** I checked its model in the local PDF. Its configurations are sets of
  (node, colour) pairs: robots never share a node, and its impossibility at phi = 1 is for *perpetual*
  exploration. So it does not apply to an algorithm that uses towers. The report's reading is right.
- **Not accessed:**
  - DBLP and Google Scholar;
  - the full text of the SN Computer Science 2025 paper (only its title; the search did not resolve it);
  - the IEICE domestic reports.

**Verdict.** The 4-robot result appears new, and the gap 3-6 was open. Confidence about 85%, as the
report says.

## 5. Required changes, in summary

1. Section 5: remove or explain "H9" (editorial).
2. Section 4.1: change "steps 22-30" to "steps 23-30" (editorial).
3. Section 4.1: optionally restate the length-independence argument as the finite-template argument
   above, and cite the exact rule-sequence pattern.
4. Claim B:
   - quantify over all initial configurations, as the paper's definition requires (G1);
   - replace "the central node" (G2);
   - add composite row runs to B4 (G3);
   - extend B2 to every start of side <= 5 (G4);
   - state the conjugate-strategy remark in B1;
   - lower the stated confidence that the sketch is complete.

## Referee's scripts (`search/grid-async-stop/review/`)

| Script | Purpose | Result | Time |
|---|---|---|---|
| `indep4.py seq 20` | independent strict sequential run | 324/324 OK | 8 s |
| `indep4.py async 10` | independent exhaustive ASYNC check | 64/64: acyclic, one terminal state, all visited, at most 1 enabled | 0.9 s |
| `mutate.py` | mutation tests; colour-visible-at-move reading | faults caught; the other reading OK on 3..8 | 0.4 s |
| `pattern.py 16` | exact column-by-column rule sequence; large grids | 196/196 match; 3x60, 60x3, 31x47 OK | 3.5 s |
| `trace.py m n` | prints the trace (compared with Section 4.1) | matches A0, the G and H sequences | < 1 s |
| `game_indep.py 5 2`, `4 2` | independent Lemma B2 | identical numbers to `game3c.py` | 18 s, 11 s |
| `game_indep_all.py 5 2 all` | B2 with disconnected starts of side <= 2 | none lost | 18 s |
