# Referee report: three robots cannot explore a grid (SSYNC/ASYNC, phi = 1, no chirality)

Report refereed: `proof/grid-async-three-impossible.md` (Theorem B and its Corollary), with its code in
`search/grid-async-three/`. Referee's code and outputs: `search/grid-async-three/review/` (`mygame.c`,
`myconfine.c`, `results-review.txt`, `my14.txt`). Date: 22 October 2026. The referee's CPU time was
about 2.5 minutes on one core.

## Verdicts

| Claim | Verdict | Confidence |
|---|---|---|
| Model (Section 1): the scheduler picks the frame among the symmetric images of the view **at every activation** | **Correct** for the formal model of Nagahama et al. (Sections 2.2.2-2.2.3). Their own Theorem 1 proof uses the same power. See M1 for one informal sentence. | 95% |
| The games over-approximate every algorithm (labelled robots, global controller, controller-chosen walls, any k) | **Correct** | 97% |
| Lemma L1 (spread <= 14; Lost has isolation >= 13) | **Reproduced exactly** by an independent implementation at D = 5, 9 and 14 | 99% (as a finite computation) |
| Lemma L2 (drift <= 1 until aligned, robust to walls) | **Reproduced**, and in a **stricter** form (the anchor is within 1 also at the aligned state) | 99% |
| Lemma L3 (lone robot radius 2, pair radius 4) | **Reproduced exactly** (all published instance counts, including `4 9 16`) | 99% |
| Lemma F (far start, 95 nodes) | **Correct** | 98% |
| Canonical frames and the abstract dynamics (Section 4.3) | **Correct after a fix** (E4, E6) | 90% |
| Centre phase, NS/EW/corner modes, Lemmas S1-S3, assembly, count (Section 4.4) | **Correct in substance.** There are presentation gaps E5 and E7-E10, each with a short fix. The constants do not depend on m or n. | 85% |
| "Every initial configuration" covers the designated start | **Correct** | 99% |
| Theorem B | **True** | about 90% |
| Corollary "exactly four" (with Theorem A, refereed at 97%) | **True in the paper's model** (self-inconsistent robots). It is not proved for robots that each keep a fixed private frame (M1). | about 88% |
| Literature verdict (new) | **Agree** | about 85% |

No error invalidates the theorem. Every item below is a gap in the write-up or an imprecision, and each
has a fix.

## 1. The model

- **Frames.** Nagahama, Ooshita and Inoue (IJNC 12(1), 2022), Section 2.2.2: without common
  chirality, a robot "obtains eight views V1,ν, ..., V1,w,µ when it takes a snapshot". Section 2.2.3:
  "If several views of r match some guard or some view of r matches several guards, one combination
  of a view and a rule is selected by the scheduler." When the view has a symmetry g, the views V and gV
  are the same tuple, and the rule's movement, read in the two frames, gives d or g(d). So the scheduler
  picks within the orbit at **every** activation. The robots have no fixed frame in the formal model.
  The paper's own proof of Theorem 1 (Section 3) uses exactly this: "when rx moves, the scheduler can
  decide which direction rx moves toward". **The proof applies.**
- **M1 (wording, not an error).** Section 2.1 of the paper says "each robot distinguishes clockwise and
  counterclockwise directions according to its own chirality". Read alone, this suggests a fixed
  private chirality. The formal view definition overrides it, and the report correctly says (Caveats,
  Section 7.3) that the theorem is not proved for self-consistent robots. *Fix:* put "self-inconsistent
  (the scheduler resolves symmetric views at each activation, as in Nagahama et al. Section 2.2.3)"
  into the statement of Theorem B and into the proposed survey wording (Section 7.4), not only into the
  caveats. As written, the survey line "four ... necessary" would be read as covering every
  no-chirality model.
- **Towers and multiplicity.** The view contains the multiset M_{i,j} of each node, so towers are
  allowed and visible with multiplicity. The games put robots on one node freely. Correct.
- **Executions.** The paper requires consecutive configurations to differ, so no-op activations of
  the round-robin are simply dropped. If an algorithm reached a configuration in which only no-op
  rules were enabled, the execution would end at a non-terminal configuration and the algorithm would
  fail anyway. This is harmless. SSYNC executions are ASYNC executions. Fairness holds under
  round-robin.
- **Solving.** "A solves P if there exists C0 such that A solves P from C0" (Section 2.3). Theorem B
  defeats every C0 on every large grid, so it defeats any designated start, including one that
  depends on m and n. Item (4) of the brief: **correct**.

## 2. The games: do they over-approximate every algorithm?

- **Labels versus colours.** If g fixes the mover's labelled view (wall or set of labels in each
  neighbour), it fixes the coloured view, because colour is a function of the robot. So the game
  adversary's options are a subset of the real scheduler's options. The mover's own node is invariant
  under D4. Correct.
- **Controller.** A global controller that sees everything, with history, chooses stay or any
  requested direction; colour changes are abstracted into it. A real algorithm (deterministic, or
  with several matching rules, where the scheduler picks) is one of the controller's strategies.
  Because colours are abstracted away completely, **one finite game covers every k**; k enters only
  through N_p and S in the global argument. Correct.
- **Walls.** Context 'N' means some robot is on row 0 or 1, with absolute rows. Only a robot on row 0
  sees the wall ("bottom"), and the code builds the view from the neighbours' existence, which is
  correct. From 'F' the box can grow by one row, to a minimum row of 1 or of at least 2, and the code
  offers both, chosen by the controller after the adversary's choice. That only strengthens the
  controller. The opposite wall is out of reach because m, n are large. Correct.
- **SSYNC.** One labelled robot per step, in round-robin order. Correct.
- **Robust L2.** An outcome counts for the adversary only if every wall alternative of it is safe.
  Correct.
- **Independent implementation (`review/mygame.c`).** Written from the report's specification. The
  'high' wall contexts are stored mirrored. Symmetries are signed permutation matrices applied to
  vectors. Phase 1 is a greatest-fixed-point removal. Phase 2 is **strict**: an outcome that leaves
  [-R, R]^2 is bad even if it is aligned. (In `wallgame.c` an aligned outcome is accepted before the
  offset is checked, so L2 there guarantees only drift <= R + 1 at the aligned state.) Results, all
  identical to `results.txt`:
  - D = 5 walls: 621 075 states, 29 664 lost, the same isolation and context histograms; D = 5 plane:
    24 843 states, 900 lost;
  - D = 9: 5 508 075 states, 49 248 lost, isolation >= 8;
  - **D = 14: 29 862 075 states, 73 728 lost, isolation histogram starting at 13, per-context
    counts identical; phase 2 strict and robust with R = 1: 0 of 1 188 576 lost** (42 s).
- **Independent L3 (`review/myconfine.c`).** Safe-set iteration. It reproduces lone rho = 1: 5 of 16
  lost; lone rho = 2: 0 of 25 (and 0 of 289 with homes up to 16); pair rho = 2, M = 6: 119 of 1295;
  pair rho = 4, M = 9: 0 of 5277; and **`4 9 16`: 0 of 42 949**.
- **Sanity check of the encoding (new).** With rotations only (common chirality) the same games
  collapse: 3 642 519 of 5 508 075 states are lost at D = 9 (even triple towers), a lone robot cannot
  be confined at a wall, and 1748 of 5277 pairs escape. This agrees with Nagahama et al.'s
  three-robot ASYNC algorithm *with* chirality. It is good evidence that the games use exactly the
  reflections that the absence of chirality provides.
- **E1 (minor).** In L3.1, "every node of a quarter plane up to distance 16 ... `./confine2 4 9 16`
  and `confine2.py 2 lone`": the lone run only covers homes in [0, 4]^2. That is enough, because a
  lone robot within radius 2 of a home at distance >= 3 from a wall never sees that wall. *Fix:* say so
  (the referee's `myconfine 2 0 16 lone` also confirms it).
- **E2 (minor).** Section 5 says drift <= 1 (R = 1) was checked at D = 9. `results.txt` has only
  `./wallgame 9 2`. *Fix:* add the run (the referee's `mygame 9 1 robust`, strict, gives 0 lost).
- **E3 (minor).** State L2 precisely: in `wallgame.c` the bound may be 2 at the aligned state. The
  strict form (bound 1 everywhere) holds, by the referee's run, and can be cited instead.

## 3. The hand argument (Sections 4.3-4.4)

The structure is sound:
- far starts are confined (Lemma F);
- every other start keeps spread <= 14 forever;
- away from the walls the abstract dynamics is a deterministic map on finitely many states;
- the only free choices are mirror bits and row/column choices, whose two options are exact mirror
  images;
- greedy mirror bits pin every phase to a window of bounded width around a target column;
- runs across the grid happen only in windows that lie in the frame (near a wall) or in the initial
  windows.

The bound is then O(m + n) visited nodes, with constants N_p, S, c0, D_s, F, W0 that depend only on k
and on the game (D = 14). Checked in detail:

- **Lemma F.** On three vertices, a "within 7" graph with no isolated vertex is connected, so
  Manhattan <= 14 and spread <= 14. After confinement, r stays at distance >= 8 - 2 - 4 = 2 from the
  others, so the robots are mutually invisible and the L3 games are exact. A pair at distance >= 10
  becomes two lone robots at distance >= 6. Round-robin restricted to the pair alternates. 13 + 41 + 41
  = 95. **Correct.**
- **Equivariance.** A labelled state (mod translation) with a non-trivial stabiliser in D4 is
  row-aligned, column-aligned, on a diagonal, or a triple tower. The referee checked this: g(p_i) =
  p_i + t for three points forces one of these. So the free choices listed in the report are the only
  ones. **Correct.**
- **E4 (frame of sigma2 at a diagonal X0).** "The g0 whose first move is horizontal" is not well
  defined: the first step may be a stay, or a move forced by an asymmetric view, while the two frames
  still give different later play. *Fix:* K = {id, row reflection, column reflection, rotation by 180}
  acts freely on diagonal non-aligned states (a fixed point would be aligned or a tower). So choose
  g0 on one representative of each K-orbit and transport it. This is K-equivariant, and in particular
  Sym-equivariant in NS-mode.
- **E5 (S2, segment length).** "Every finite segment has at most S + 2P steps" is false when a
  segment contains a **straight** vertical run (column-aligned throughout), whose length is about m.
  What holds, and what the proof uses, is a bound on **horizontal displacement**. A straight run
  makes no horizontal move. After it the configuration is column-aligned, so the next horizontal
  move is a mirror bit and ends the segment. A non-straight run has a mirror bit in every period
  (P2 + P1'). Likewise, in "infinite mirror-free tail with non-zero drift ... it is not a vertical
  run", add the reason: a mirror-free tail cannot contain a non-straight run, and after a straight
  run it stays column-aligned (zero horizontal drift). Without this sentence, a mirror-free zigzag
  across the grid (dive, shift, dive, shift) is not excluded on the page. It is excluded by this
  argument. *Fix:* replace "steps" by "horizontal displacement" and add the two sentences.
- **E6 (periods modulo K).** Abstract states are taken modulo row and column reflections. A repeat
  X_{t+p} = k X_t + v with k != id gives a pure translate only after 2p steps. Also, a cycle whose k
  contains the row reflection has zero vertical drift: X_{t+2p} = X_t + (2v_x, 0). So runs have k
  without the row reflection, and the S3 argument (period boundaries at mirror bits) is unaffected.
  *Fix:* use P := 2 N_p wherever a period or preperiod is bounded (P1, S1's "N_p", S2, S3), and say
  that "zero displacement" in P1 means a bounded orbit (the anchor of sigma2 stays within 1). The
  constants only double. Also say explicitly that when several rules match, the scheduler's choice of
  rule (and so of the colour) is made by the same K-equivariant rule, so that the abstract dynamics
  is deterministic.
- **The corrected EW phase (internal item 1).** After the centre phase, a horizontal run is in a
  cycle with row-aligned states (P2), so its rows are steered to within 2 N_p of y0 by the greedy row
  choices of Lemma C. The next phase is EW with reference row about y0 and d0 <= Q + 15 <= Y. Its
  window is near y0 (initial windows) or, if y0 is within c0 of a north/south wall, inside the frame.
  If y0 is far from the north/south walls, that EW-phase can never end, since its rows stay in the
  window. That is consistent. **Correct.**
- **Lemma S1.** Row-context-F intervals start at depth <= max(d0, 2). Depth at row choices never
  increases, by rule Y, whose two options are exact row mirrors until a wall is in reach. Between row
  choices a finite gap is at most P steps, and an infinite one is a vertical run or bounded. Dives
  occur only before the interval's first row choice. **Correct.**
- **E9 (rule Y ties).** The case Δ = 0, and the case "neither option has a next row choice and
  neither is a run", are not specified. *Fix:* in both, choose the move towards the nearer
  north/south wall. This is Sym-equivariant.
- **Lemma S2 (greedy).** |a' - r'| <= max(|a - r'|, δ) with δ <= S + 2P (after E5), and the axes are
  monotone while far below r'. **Correct.** The constants S, c0 and D_s count strip states of
  bounded depth, which is independent of m. The strip *dynamics* depends on m (dives), but only its
  determinism is used.
- **Lemma S3.** Runs whose axes are within S + 2P of r' >= c0 stay more than 2S + 3P away from the
  walls. Runs that start near a wall repeat up to a non-negative translation between mirror-bit
  boundaries, using the same forced or tie-broken choice, so they can reach column 1 only in their
  first period, at depth <= D_s + 2P. **Correct**, with P = 2 N_p from E6.
- **E7 (W0).** For the first non-centre phase, if its reference r is within c0 of an east/west wall,
  then r' != r, and the window reaches 2c0 + S + 3P + 2N_p + 15 from x0, which is more than W0. That
  window lies inside the frame F, so the count is unaffected. *Fix:* state the case split ("r' = r:
  initial window; r' != r: frame").
- **E8 (wording).** "Every phase other than the first starts with a reference within D_s + 2P + 16 of
  a wall": the phase that follows the centre phase must count as "first" (its reference is about x0
  or y0). Say so.
- **E10 (Lemma C).** "Look ahead to the next column-aligned state" should read "to the next mirror
  bit" (a horizontal move out of a column-aligned state), as in S2. A column-aligned state left by a
  vertical move involves no choice.
- **Corner mode and transitions.** One move changes one coordinate, so an NS-phase ends with a robot
  in column 1 or n-2. Corner mode stays in a 16 x 16 square. **Correct.**
- **Count.** Every visited node is in the frame (width F), in the initial windows (width 2 W0 + 1 per
  axis), or among the 95 nodes, so at most (2F + 4W0 + 2)(m + n) + 95 nodes are visited, which is less
  than mn once min(m, n) > 2(2F + 4W0 + 2) + 95. None of N_p, S, Q, Y, D_s, c0, F, W0 depends on m or n.
  **Correct.**

## 4. Literature

The report's search is adequate. The referee repeated web searches on 22 October 2026 (extended
mode), with these results:

| Paper | Model | Relevance |
|---|---|---|
| Nagahama, Ooshita, Inoue, IJNC 2022 / arXiv 2102.06006 | terminating grid, phi = 1, SSYNC/ASYNC | Lower bound 3 (2 impossible), upper bound 6 without chirality; source of the question |
| Bramas, Devismes, Lafourcade et al., perpetual exclusive, no chirality | FSYNC/ASYNC, exclusive | Does not cover towers, not terminating |
| Dam et al. 2025 (LIMOS) | **infinite** grid, FSYNC, phi = 1 | Different problem; not relevant |

Nothing found settles three robots in this model. **Agree** with the report's verdict (new, about
85%). Not accessed: Google Scholar, DBLP, paywalled full texts (as in the report).

## 5. Required changes (summary)

1. M1: put the self-inconsistency assumption into Theorem B and into the survey wording.
2. E5: segment bound in terms of horizontal displacement; the straight-run argument; the mirror-free
   tail argument.
3. E6: P := 2 N_p, bounded-orbit reading of P1, equivariant choice of the rule.
4. E4: K-equivariant choice of the sigma2 frame at diagonal states.
5. E7-E10: case split for W0, "first phase" wording, rule-Y ties, "next mirror bit" in Lemma C.
6. E1-E3: L3.1 coverage sentence, add the D = 9, R = 1 run, state L2 in its strict form (the
   referee's run).

After these, the referee considers Theorem B proved (computer-assisted). The machine part is
reproduced independently and exactly. The hand part has no remaining gap known to the referee.
