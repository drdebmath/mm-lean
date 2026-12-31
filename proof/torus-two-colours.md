# Three robots, two colours, phi = 1, perpetual torus exploration without chirality

Survey entry: `exploration-luminous.json`, variant `torus-fsync-perpetual`, open question
"Can three robots with two colours and phi = 1 explore a torus perpetually without common chirality?"
The phi = 2 variant (`torus-fsync-perpetual-phi2`) has the same 2-against-3 colour gap. This report covers only phi = 1.

**Status (round 2, Section 6; it supersedes the round-1 status below): the answer depends on the torus.**
- **Two colours are enough** on every C x R torus (C, R >= 4) where 3 does not divide both C and R. Algorithm B (Section 6.4) has 9 rules and a hand proof, and it was machine-checked on every torus with 4 <= C, R <= 40.
- **Two colours are not enough** on the C x R tori with 3 | C and 3 | R. This was first a computer-assisted proof, for all 45 such tori with 6 <= C <= R <= 30: from every adjacent-pair initial configuration (28,306 of them) the search is exhaustive and finds no algorithm. It then became a **proof, without a search**: `proof/torus-two-colours-structural.md` and the eight reports that follow it, of which `proof/torus-two-colours-status.md` is the map, prove it for every torus with 3 | C and 3 | R. The proof explains the factor 3: two colours force a rigid pair and a frozen third robot, and the sweep line then advances by three nodes per cycle. The refereeing of the reports found a hole in the chain at one link, which the last two reports close; `proof/torus-two-colours-status.md` §3 gives the chain and §6 the forty-one corrections.
- **Consequence.** No single 3-robot, 2-colour algorithm explores every torus with C, R >= 4, because it fails on the 6x6 torus. So the authors' conjecture ("three colours are necessary") holds in its uniform form, but it is false torus by torus: on a single torus the obstruction is exactly "3 divides both sides", as far as we checked.

**Round-1 status, now superseded:** "Still open." The round-1 search, with two restrictions stated below, found **no** algorithm. With chirality, the same search quickly finds 3-robot 2-colour algorithms, as the paper's A1 does. Round 1 read this as evidence for the conjecture. The round-1 restriction "the same initial shape on every torus" was too strong; see Section 6.1.

## 1. Model (Darwich et al., TCS 976:114143, 2023, Sections 3 and 6.2; local PDF `papers/Darwich2023Torus.pdf`)

- **Torus.** A (C,R)-torus with C, R >= n*Phi + 1. With n = 3 and Phi = 1 this means C, R >= 4.
- **Look.** A robot sees the subgraph induced by nodes within distance Phi. For Phi = 1 this is its own node and its 4 neighbours. For each of these nodes it sees the "state": the colour of the robot there, or empty. Its own colour is included. There are no towers.
- **Opacity.** Robots are opaque, which plays no role at Phi = 1.
- **Exclusivity.** No two robots may ever share a node; this is part of the model. The algorithms also never swap two robots along an edge; this is the "exclusive" property. Impossibility proofs do not assume exclusivity.
- **Orientation.**
  - The local view is f(G_r), where G_r is the globally oriented view.
  - Without chirality, f ranges over the full dihedral group D4 (4 rotations and 4 reflections). With chirality, f ranges over the rotations only.
  - The computed move d is executed as f^{-1}(d).
  - Robots are self-inconsistent: "the adversary can choose a different transformation at each round", independently for each robot.
- **Compute.** T: Views -> {Idle, Up, Left, Down, Right} x Colours.
- **Scheduler.** FSYNC: every robot runs one full Look-Compute-Move cycle in every round.
- **Initial configuration.** Init maps each torus to a non-empty set of initial configurations chosen by the algorithm. The paper notes that "any reachable configuration can be an initial configuration".
- **PTE (Definition 1).** In every execution, every node is occupied infinitely often.
- **Consequence used below.** WLOG T is D4-equivariant.
  - For a view V with stabiliser Stab(V), the set of global moves the adversary can force is closed under Stab(V).
  - So an equivariant T, defined on orbit representatives, gives the adversary the fewest choices.
  - When V is symmetric, a move that Stab(V) does not fix is *ambiguous*: the adversary picks its image. For example, a robot that sees a single neighbour can step sideways only ambiguously.
  - When no view is ambiguous, an FSYNC execution is fully determined. So chirality matters only through ambiguous moves.
- **Known bounds.**
  - Two robots cannot explore (Theorem 1).
  - Three oblivious robots cannot (Theorem 2). This holds even with chirality, so it also holds without.
  - A2 uses 3 robots and 3 colours without chirality.
  - Conclusion of the paper: "we conjecture that three colors are necessary when robots have a visibility range one".

## 2. Literature

A delegated search checked arXiv, Semantic Scholar, OpenAlex, Google Scholar, HAL, theses.fr and full texts on the authors' pages. DBLP was blocked (HTTP 429 / bot check).

| Paper | Model | Result | Answers or implies? | Why |
|---|---|---|---|---|
| Darwich et al., SSS 2022 (LNCS 13751) | torus, FSYNC, chirality | 3 robots / 2 colours (phi=1); 4 oblivious robots (phi=2) | No | Chirality only |
| Darwich et al., TCS 976 (2023) | adds the no-chirality case | 3 robots / 3 colours (A2); conjectures 3 colours are necessary | Poses the question | No lower bound on colours |
| Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021 | finite grid, FSYNC, no chirality | 2 robots impossible; 3 robots / 3 colours (phi=1); 5 oblivious robots (phi=2) | No | Lists colour-optimality of 3/3 as open, so even the grid question is open |
| Bramas, Devismes, Lafourcade, ICDCN 2021 / TCS 2023 | finite grid, chirality | 2 robots / 3 colours; 3 oblivious robots at phi=2 | No | Chirality, and grid walls |
| Bramas, Devismes, Durand, Lafourcade, Lamani, SSS 2024 / TCS 1082 (2026) | finite grid, ASYNC | phi=1 impossible in ASYNC; 3 robots / 2 colours at phi=2 without chirality | No | ASYNC impossibility does not transfer to FSYNC; uses phi=2 and walls; still cites 3/3 as best for FSYNC phi=1 without chirality |
| Bramas, Lafourcade, Devismes, DAM 2025 | infinite grid, FSYNC, no chirality | 6 robots / 2 colours at phi=1, and others | No | Infinite grid, 6 robots |
| Bramas et al., "77 Shades of Grey", FUN 2026 (and ALGOTEL'26 slides) | 3D grid, no chirality | 3 robots at phi=1 impossible without ambiguous moves; possible with 77 colours and ambiguous moves | No | 3D. Its 2D table (June 2026) still lists 3 robots / 3 colours as best for grids without chirality |
| Gilles, Master's report (Durand), 2026 | triangular grid, chirality | 2 robots / 2 colours | No | Different topology |
| Ooshita et al. (OPODIS 2024, CANDARW 2025), Otaka et al. TCS 2026, Goswami et al. IJPEDS 2024 | rings, gathering, circle formation | — | No | Cite Darwich in passing; titles and metadata only |

**Verdict.** The question is open in the published literature as of October 2026. Confidence is about 85%.

**Could not access or verify:**
- DBLP.
- Semantic Scholar for the TCS DOI.
- 2 of the 5 Google Scholar citations of the TCS paper.
- Full texts of the Das–Goswami–Mondal–Sau (triangular grid) and Sardar–Das–Mukhopadhyaya papers.
- The Chakraborty thesis.
- Unpublished work, such as the "upcoming" teaser in the ALGOTEL'26 slides.

Darwich's PhD thesis is on Internet measurement, not robots.

## 3. Method: lazy exhaustive synthesis

Code: `search/torus/search.py`, with drivers `run.py`, `run2.py`, `run3.py`, `verify.py` and logs `*.log` in the same directory.

**Views.**
- A view is (own colour, states of E, N, W, S).
- With 3 robots at most 2 neighbours are occupied, which gives 18 D4-orbits of views.
- An action is (Idle or a move, new colour). Moves are taken one per Stab(rep)-orbit of directions, so every possible equivariant algorithm is represented exactly once.
- This gives 7.0 x 10^14 candidate algorithms. Ambiguous moves are allowed.

**Semantics.**
- In every round, each robot whose view is symmetric may be moved by the adversary to any image of its move under the stabiliser.
- All combinations of these choices are explored.
- Any combination that puts two robots on one node or swaps two robots is fatal to the algorithm.

**Success test** on a fixed torus: the reachable state graph G satisfies "for every node v, G restricted to states not occupying v is acyclic". This is equivalent to every infinite execution visiting every node infinitely often.

**Search.**
- Depth-first search over rules, defined lazily: a rule is chosen only when a reachable state needs it.
- Pruning:
  - immediate failure on a possible collision;
  - immediate failure when a newly closed cycle misses a node;
  - a cap of 3000 or 6000 reachable states per branch. **The cap was never hit**, so this pruning is sound in every run reported below.
- Torus sizes searched:
  - 6x7 alone;
  - for the initial shapes where 6x7 alone admits spurious solutions, the four tori 6x7, 7x6, 5x8 and 9x5 at the same time. Spurious solutions fail on tori with R divisible by 3, which is the integer-vector phenomenon of Lemma 1.
- Initial configurations: every placement of the 3 coloured robots inside a 3x3 box. Up to translation, D4 and colour swap there are 33 classes.

**Validation.**
- With chirality (rotations only), the same engine finds 3-robot 2-colour algorithms from line initial configurations (L,F,F-like), in about 1 minute.
- These algorithms pass verification on every C x R torus with 4 <= C, R <= 10.
- See `chiral_found.log`. This reproduces A1's existence result.

## 4. Result

**Computational theorem** (exhaustive, cap never reached). Without chirality (self-inconsistent, full D4), under FSYNC, with exclusivity, Phi = 1, 3 robots and 2 colours:

- For **no** initial configuration whose robots fit in a 3x3 box does there exist an algorithm that perpetually explores the torus family {6x7, 7x6, 5x8, 9x5}.
- For every initial class except the straight-line classes and one L-shape class, not even the single 6x7 torus can be explored.

| Run | Log | Result |
|---|---|---|
| 12 classes on the four tori together | `part1_multi.log` | about 1.1 x 10^7 search nodes, 4.5 CPU-min |
| Remaining classes on 6x7 | `nochiral2.log`, `run2_caphits.log`, last two lines of `part1_noverify.log` | — |

Algorithms that work on 6x7 alone do exist for line and L initial shapes. One example is in `part1_noverify.log`. It fails on every torus with R ≡ 0 (mod 3) and on R = 4.

**What this does and does not show.**
- **Restriction: initial configurations.** They were restricted to a 3x3 box. Any reachable configuration of a correct algorithm is a valid initial configuration. So the result rules out every algorithm whose executions ever bring all three robots into a 3x3 box, which includes every connected group of three. All known algorithms (A1, A2) do this at each turn.
  - Not ruled out: algorithms in which the three robots are never within a 3x3 box together. Only two robots would ever see each other at a time, for example a pair that splits and re-pairs with the third robot.
  - I have no proof that such algorithms are impossible.
- **Restriction: finitely many tori.** The search proves impossibility on a finite set of tori. That is enough for a negative statement about "all C, R >= 4" (the paper's requirement), within the restriction above.
- **Exclusivity is built in.** Non-exclusive algorithms (swaps allowed; sharing a node is forbidden by the model anyway) were not searched.
- **Equivariant rules WLOG.** Only D4-equivariant rule tables were searched, which loses nothing (Section 1).

**To close the gap (not run; over the 10-CPU-minute budget):**
- Rerun with initial configurations = "an adjacent pair, plus the third robot on any cell" on 6x7 (and, for the surviving inits, also on 7x6, 5x8 and 9x5).
  - That is about 2 orientations x 4 pair colourings x 2 colours x 40 cells, roughly 200 classes after symmetry.
  - At the observed 1–40 s per class, the estimate is 30–90 CPU-minutes on one core with the current Python code.
- Add a short lemma: in a correct algorithm some reachable configuration contains an adjacent pair. If no two robots were ever adjacent, every robot would always be isolated and Lemma 2 applies. This needs care with oscillating isolated robots.
- Together these would make the search complete for 3 robots / 2 colours at Phi = 1, giving a computer-assisted proof of the conjecture on these tori, if no algorithm appears.
- The same engine with 3 colours should rediscover A2. That is a recommended further sanity check, not run.

## 5. Caveats

- The search is in Python and was validated only through the chirality case and spot checks. It has not been independently re-implemented, and there is no SAT certificate.
- "Self-inconsistent" was taken literally from the paper: an independent D4 element per robot per round. With self-consistent (fixed per robot) frames, more algorithms might exist. That variant was not searched.

## 6. Round 2: closing the gap

This section was written by the round-2 agent, which took over the code in `search/torus/` from a round-2 predecessor that was stopped before it could report. Subsection 6.1 records what that predecessor had computed. I re-read its logs and checked its claims; 6.2 onwards adds my own work. All paths below are relative to `search/torus/`.

### 6.1 Model points that matter here

- **Init depends on the torus.** Darwich et al. define an algorithm as (Cl, Init, T), where "Init is a mapping from any considered torus to a non-empty set of initial configurations in that torus" (Section 3).
  - An algorithm may therefore start in different configurations on different tori, for example a vertical line on one torus and a horizontal line on another.
  - Round 1 searched for a single initial shape that works on 6x7, 7x6, 5x8 and 9x5 at the same time. That is a real restriction, and it is why round 1 missed Algorithm B below. B needs a vertical line on 6x7 and a horizontal line on 7x6.
- **Reachable configurations are initial configurations.** If A explores from an initial configuration I, and X is reachable from I, then every execution from X is a suffix of an execution from I. So A explores from X as well (the paper's footnote: "any reachable configuration can be an initial configuration").
- **Equivariant tables lose nothing.** This is as in Section 1. For a global view V, a general T lets the adversary force at least the moves that the D4-equivariant table built from T's values on orbit representatives allows. So if T explores, so does that equivariant table. The searches therefore range over equivariant tables only.
- **Exclusivity.**
  - Two robots on one node is always fatal; this is part of the model.
  - Swaps along an edge are fatal in the default runs, which matches the paper's exclusive algorithms.
  - Runs marked `-swap` allow swaps, so they also cover non-exclusive algorithms.

### 6.2 Literature re-check (October 2026)

- **Searches.**
  - WebSearch (extended mode).
  - OpenAlex citations of the TCS paper. There are three: the paper itself; Ooshita et al., "Crash-tolerant perpetual exploration … on rings" (2025); and a 2026 paper on gathering with two-state robots.
  - The 2026 "77 Shades of Grey" (FUN 2026) and the June 2026 ALGOTEL slides, both about 3D grids.
- **Finding.** Nothing new on tori, and nothing on 2-colour lower bounds without chirality. The table in Section 2 stands.
- **Verdict.** The question was open before this work. Confidence about 85%, as before. DBLP and Semantic Scholar were again unavailable: HTTP 404/429.

### 6.3 Method

**Engine.** `tsearch.c` (the C engine) does the lazy exhaustive synthesis of Section 3.
- It runs on one torus or several, with the semantics of Section 1.
- A run with `caphits 0` is exhaustive. Every run cited below has `caphits 0`.

**Initial configurations.** `gen_pair.py C R` lists every configuration of 3 robots with 2 colours that contains an adjacent pair, one per class up to the torus's translations, its point symmetries, and the colour swap. The new option `all` drops the adjacency requirement.

**Lemma (an adjacent pair is reachable).** Take any number of colours and any C x R torus with C, R >= 3. In every correct algorithm (3 robots, phi = 1, FSYNC, self-inconsistent, with or without chirality), every initial configuration reaches a configuration in which two robots are adjacent.

*Proof.*
1. Suppose that from some initial configuration I no reachable configuration has two adjacent robots. Then in every reachable configuration each robot sees four empty neighbours.
2. A robot of colour c therefore acts by T(c, empty, empty, empty, empty) = (move or Idle, c'). Its colour sequence is fixed, and so is the set of rounds in which it moves.
3. This view is invariant under all of D4 (and under C4 with chirality). Both groups act transitively on the four directions, so whenever a robot moves, the adversary picks the direction.
4. Let the adversary send each robot, at each of its moves, back along the edge it used last. A robot's first move is in any direction. Each robot then stays on at most 2 nodes forever, so at most 6 nodes are visited after time 0.
5. Every configuration in this execution is reachable from I, so the execution is legal. There are two cases:
   - If the execution put two robots on one node, the algorithm would be incorrect (exclusivity).
   - Otherwise at most 6 < 9 <= CR nodes are visited infinitely often, which contradicts perpetual exploration.

∎

So every correct algorithm on a torus has an adjacent-pair configuration among its reachable configurations. That configuration is a valid initial configuration (6.1). An exhaustive search from every adjacent-pair configuration on a torus is therefore an impossibility proof for that torus. It covers every Init, including inits whose robots are far apart. As a check that does not use the lemma, the tori 6x6 to 12x12 were also searched from every configuration.

**Independent re-implementation.** `indep.c` was written for this round from the definitions alone, without reusing `tsearch.c`. It differs in four ways:
1. **Adversary.** It simulates the adversary literally: all 8 frames f per robot, with the robot executing f^{-1}(T(f(V))).
2. **Actions.** At every canonical view it tries every action. The only actions it skips are moves whose set of global moves, obtained from that same simulation, equals the set of a smaller move.
3. **Initial configurations.** It accepts arbitrary initial configurations.
4. **Final test.** Its final test is a DFS per node v.

The pruning is sound in both engines: collisions, swaps, and closed cycles of expanded states that miss a node.

### 6.4 Results

**Sanity check (3 colours).**
- **A2 passes the C engine.** Darwich et al.'s A2, encoded as a complete rule table (`a2_rules.txt`), passes the C engine in `-fixed` mode on all 1369 tori with 4 <= C, R <= 40, from the paper's initial column F, F, B and from its rotation (`a2_cverify_4_40.txt`, all "B").
  - The Python engine agrees for 4 <= C, R <= 12 (`a2check.py`).
  - So the engine's semantics accept the known 3-colour algorithm. They are not too restrictive.
- **Blind search with 3 colours.** From A2's initial shape on the 6x6 torus alone, the C engine finds a 3-colour algorithm in 161 s (`sanity3_6x6_rev.log`, `sanity3_rev_sol.txt`).
  - That table explores 6x6 and the tori with a side of 6 and the other side a multiple of 3 (`sanity3_rev_verify_4_24.txt`).
  - With 2 colours the same torus has no algorithm at all (below). So on a torus where the engine proves that 2 colours fail, it does find a 3-colour algorithm.
- **A2's rules plus search.** With A2's Fig. 9 rules preset and the other rules left to the search, a joint search on 6x7, 5x8, 9x5 and 6x6 finds in 0.2 s a 3-colour table that explores every torus with 4 <= C, R <= 24 except 4x4 (`sanity3_partial.log`, `sanity3_partial_sol.preset`, `sanity3_partial_verify_4_24.txt`). This includes every torus with 3 | C and 3 | R.
- **Stopped search.** The predecessor's blind *joint* 3-colour search on 6x6 + 9x9 + 7x8 + 5x7 (PID 30108, `sanity3_joint_rev.log`) ran 4.7 h wall and about 100 CPU-min without a result. I stopped it: the checks above make it redundant.

**Verdict on the sanity check.** Passed.

**Algorithm B (3 robots, 2 colours, phi = 1, no chirality, exclusive).**

*Initial configuration (`algB.preset`, found by `tsearch` on 7x7, minimised to 9 rules).*
- If 3 does not divide R: a vertical line of 3 robots, coloured 1, 2, 2 from bottom to top.
- Otherwise, if 3 does not divide C: the same line placed horizontally.

*Rules.* Each rule is given in one frame and applies in every rotation and reflection. Only these 9 views ever occur.

| # | view: own colour; occupied neighbours | action |
|---|---|---|
| 1 | 1; one neighbour, colour 2 | step towards it, stay 1 |
| 2 | 1; a 1 and a 2 at a right angle | step towards the 2, stay 1 |
| 3 | 1; a 1 and a 2 opposite | idle, stay 1 |
| 4 | 1; one neighbour, colour 1 | idle, become 2 |
| 5 | 2; no neighbour | idle, stay 2 |
| 6 | 2; one neighbour, colour 1 | step away from it, stay 2 |
| 7 | 2; one neighbour, colour 2 | idle, become 1 |
| 8 | 2; a 1 and a 2 at a right angle | step away from the 2, stay 2 |
| 9 | 2; a 1 and a 2 opposite | step sideways (ambiguous: the adversary picks either side), stay 2 |

*One period* on a C x 7 torus, C = 5. The adversary chose West at t = 0. Row 0 is the bottom row.
```
t=0    t=1    t=2    t=5    t=6    t=7    t=9    t=10
.....  .....  .....  .....  .....  2....  2....  2....
.....  .....  .....  .....  .....  .....  .....  2....
.....  .....  .....  .....  .....  .....  2....  1....
.....  .....  .....  .....  .....  .....  1....  .....
2....  1....  2....  2....  1....  2....  .....  .....
2....  1...2  ...21  21...  1....  1....  .....  .....
1....  .....  .....  .....  2....  .....  .....  .....
```

**Theorem B.** Algorithm B solves PTE on every C x R torus with C, R >= 4 and 3 ∤ R, starting from the vertical line. Symmetrically, it solves PTE on every torus with 3 ∤ C from the horizontal line. It never puts two robots on one node and never swaps two robots.

*Proof.* Coordinates are (x, y) mod (C, R). The line is (0,0):1, (0,1):2, (0,2):2.

1. **Round 0.**
   - The robot at (0,0) sees a single neighbour, of colour 2, so rule 1 moves it to (0,1).
   - The robot at (0,1) sees a 1 below and a 2 above, so rule 9 applies. Its view's stabiliser is the reflection x -> -x, so the adversary chooses E or W. Each choice is the mirror image of the other in the column x = 0, so assume E: it moves to (1,1).
   - The robot at (0,2) sees one 2, so rule 7 turns it to colour 1.
2. **Round 1.**
   - The robot at (0,1) has colour 1 and sees a 1 at N and a 2 at E, so rule 2 moves it E.
   - The robot at (1,1) sees one 1 (rule 6) and moves E.
   - The robot at (0,2) sees one 1 (rule 4) and becomes 2, the *landmark*.
3. **Horizontal phase, rounds 2 to C-1.**
   - The pair is at (k,1):1 and (k+1,1):2 for k = 1, …, C-2, and the landmark is at (0,2).
   - Neither pair robot is at (0,1), so neither is adjacent to the landmark. The 1 sees only the 2 (rule 1) and the 2 sees only the 1 (rule 6), so both step E. The landmark is isolated (rule 5).
   - At round C the pair is at (C-1,1):1 and (0,1):2. **Row 1 has been fully visited.**
4. **Round C.**
   - The robot at (0,1) has colour 2 and sees a 1 at W and the landmark (colour 2) at N. Rule 8 moves it S to (0,0).
   - The robot at (C-1,1) sees only the 2 (rule 1) and moves to (0,1).
   - The landmark sees one 2 (rule 7) and becomes 1.
5. **Round C+1.** The robots are (0,0):2, (0,1):1, (0,2):1.
   - The bottom robot sees one 1 (rule 6) and steps to (0,-1).
   - The middle robot sees a 1 and a 2 opposite each other (rule 3) and stays.
   - The top robot sees one 1 (rule 4) and becomes 2.
6. **Vertical phase, rounds C+2 to C+R-3.**
   - The pair is at (0,j):1 and (0,j+1):2, and a lone 2 is at (0,-1).
   - For j = 1, …, R-4 nobody is adjacent to the lone robot (this uses R >= 4). The pair steps N (rules 1 and 6), and the lone robot idles (rule 5).
7. **End of the period.** At round C+R-2 the configuration is (0,R-3):1, (0,R-2):2, (0,R-1):2. This is the initial line translated by (0,-3).

**Ambiguity, exclusivity and coverage.**
- Rule 9 is the only ambiguous rule.
  - Rules 1 and 6 have stabiliser {id, the reflection along the axis through the neighbour}, which fixes the move.
  - Rules 2 and 8 have trivial stabiliser.
  - The other rules are Idle.
- So every execution is a sequence of these periods, each one mirrored or not. The line always reforms in column 0.
- No collision and no swap occurs in any round. The engine also checks this.
- In period i (i = 0, 1, …) row 1 - 3i is fully visited, and every node is visited again in later periods.
- When 3 ∤ R, the rows 1 - 3i (mod R) are all R rows, so every node is visited infinitely often.
- When 3 | R, only R/3 rows are ever swept, and B fails. The table below shows this.

∎

*Machine check.*
- `algB_verify_4_40.txt`: the C engine in `-fixed` mode, on all 1369 tori with 4 <= C, R <= 40. The vertical line succeeds exactly when 3 ∤ R, and the horizontal line exactly when 3 ∤ C.
- `algB_verify_py_4_16.txt`: the Python engine, which is a separate implementation, gives the same table for 4 <= C, R <= 16.

**Impossibility when 3 | C and 3 | R.**

**Theorem N (computer-assisted).** Take a C x R torus with 3 | C, 3 | R and 6 <= C <= R <= 30. On such a torus, no algorithm with 3 robots and 2 colours, phi = 1, FSYNC, no chirality and self-inconsistent robots solves PTE, whatever its Init. This holds also for non-exclusive algorithms (swaps allowed) on the tori 6x6, 6x9, 6x12, 6x15, 6x18, 6x21, 6x24, 9x9, 9x12, 9x15, 9x18, 12x12, 12x15, 12x18, 15x15, 15x18, 18x18, 21x21 and 24x24.

*Proof.*
- By the lemma, any correct algorithm reaches a configuration with an adjacent pair, and that configuration is a valid initial configuration.
- The C engine's exhaustive search from every adjacent-pair configuration finds no algorithm on any of these tori. Every run has `caphits 0`, that is, the search was exhaustive. The logs are `sweep_big/pair_CxR.log` (exclusive) and `sweep_swap/pair_CxR.log` (swaps allowed).
- For example, 6x6 has 42 classes, 9x9 has 89, 24x24 has 618, and 21x27 has 1193.
- **The node cap.** The search stops a run when it has seen 300,000 states, and reports the number of times it did so (`caphits`). On four of the 45 tori some initial configurations reached that cap, so those runs were not exhaustive: 1 of 1,334 on 21x30, 112 of 1,373 on 24x27, 59 of 1,534 on 24x30 and 241 of 1,706 on 27x30. They were re-run with a ten times larger cap (`capped/run_capped.sh`, logs `capped/run_*.log`), and all of them then close with `caphits 0` and no algorithm. So every one of the 28,306 initial configurations of the 45 tori is covered by an exhaustive run.

∎

*Without the lemma.* Searching from every configuration (`sweep_all/all_CxR.log` and `…swap.log`) also finds no algorithm. The tori are 6x6 (140 classes), 6x9 (543), 9x9 (592), 6x12 (977), 9x12 (2028) and 12x12 (1877), each searched with and without swaps, all with `caphits 0`, in 0.4 CPU-min in total.

*Every other torus has an algorithm.* For contrast, the same single-torus sweeps find algorithms on every swept torus where 3 does not divide both sides. These are all tori with 4 <= C <= R <= 12 (`sweep_big/`). Theorem B explains this.

**Corollary (the survey question).** A 3-robot, 2-colour algorithm that perpetually explores every torus with C, R >= 4 (phi = 1, no chirality) does not exist, because none exists on the 6x6 torus. Three colours (A2) are needed for such a uniform algorithm. On a single torus the answer is "two colours suffice if and only if 3 does not divide both C and R". The "only if" is proved for the tori of Theorem N and conjectured in general.

### 6.5 Computer checks and cross-checks

| Check | Files | Result |
|---|---|---|
| C engine accepts A2 (3 colours) | `a2_cverify_4_40.txt` | all 1369 tori with 4 <= C, R <= 40 |
| Blind 3-colour search on 6x6 | `sanity3_6x6_rev.log` | finds an algorithm |
| B verified, C engine | `algB_verify_4_40.txt` | works exactly when 3 ∤ R (vertical) or 3 ∤ C (horizontal) |
| B verified, Python engine | `algB_verify_py_4_16.txt` | same table |
| Python engine vs C engine, adjacent-pair inits | `py_pairs_6x6.log`, `py_pairs_6x6_swap.log`, `py_pairs_6x9.log`, `py_pairs_6x7.log` | same counts: 0, 0, 0, 11 classes with an algorithm |
| `indep.c` vs C engine, every configuration | `indep_6x6_classes.log`, `indep_6x7_classes.log`, `indep_6x9_classes.log`, `indep_9x9_classes.log`, `indep_6x6swap_classes.log` | **the same verdict on every one of the 1,509 initial configurations**: 0 disagreements, 0 solutions |
| `indep.c` with chirality, 6x6 | `indep_6x6chiral_classes.log` | 24 of the 42 adjacent-pair classes have a solution, 18 do not: with chirality two colours do work |
| Large tori | `sweep_big/pair_{21x30,24x27,…}.log`, `capped/run_*.log` | all 45 tori with 3 \| C and 3 \| R, 28,306 initial configurations, every run exhaustive (`caphits 0`), no algorithm |

**The cross-check with `indep.c`.** `indep.c` is a second implementation, written from the definitions
of this round. It was run on every initial configuration of 6x6 (140), 6x9 (543) and 9x9 (592), and
on the 6x6 with swaps allowed (140); the script `cmp_indep.sh` compares the two engines
configuration by configuration:

| torus | configurations | agree | disagree | solutions found |
|---|---|---|---|---|
| 6x6 | 140 | 140 | 0 | 0 |
| 6x7 (adjacent pairs) | 94 | 94 | 0 | 11 (both engines) |
| 6x9 | 543 | 543 | 0 | 0 |
| 9x9 | 592 | 592 | 0 | 0 |
| 6x6, swaps allowed | 140 | 140 | 0 | 0 |

So the two engines, which share no code, agree on every configuration, including the ones where a
solution exists (6x7), and both find no algorithm at all on the tori with 3 | C and 3 | R.

**CPU.**
- The predecessor's runs: about 85 CPU-min (`sweep_big`), about 5 (the other sweeps), about 25 (Python cross-checks) and about 3 h (the 3-colour sanity searches, mostly blind).
- This round: the `indep.c` cross-checks (about 30 CPU-min) and the re-runs of the 413 initial configurations that had hit the node cap (about 2 CPU-h, four processes in parallel).

### 6.6 Caveats

- **Theorem N is computer-assisted and finite.**
  - The C engine and the Python engine were written by the same predecessor agent. `indep.c` was written from the definitions in this round, but it uses the same pruning idea.
  - There is no SAT certificate or proof log.
  - The negative results rest on the soundness of the pruning (collision, swap, a closed cycle that misses a node) and on the WLOG reduction to equivariant tables. Both are argued in 6.1 and 6.3.
- **Init may depend on the torus.** Theorem B uses this: the line is vertical or horizontal according to which side is not divisible by 3. If an algorithm had to use one fixed initial *shape* on every torus, B would cover only the tori with 3 ∤ R. The round-1 joint searches found no single shape that works on {6x7, 7x6, 5x8, 9x5}.
- **Self-inconsistency.** It was modelled as an independent D4 element per robot per round.
  - Theorem B holds a fortiori for self-consistent robots and for robots with chirality.
  - Theorem N is only for self-inconsistent robots without chirality. With chirality, A1 explores every torus with 2 colours.
- **Small sides.** C, R >= 4 as in the paper. B was checked from C, R = 4 upwards.

### 6.7 What remains open

- **All tori with 3 | C and 3 | R.** Theorem N covers the 45 such tori with 6 <= C <= R <= 30, by an exhaustive search. A *structural* attack on the same question is in `proof/torus-two-colours-structural.md` (with a referee report in `proof/torus-two-colours-structural-review.md`): it proves that a correct algorithm must keep two differently coloured robots glued into a pair that marches rigidly, that the third robot is frozen, and that at every meeting the pair must turn with the roles rotating; the resulting standard pattern sweeps a line that advances by three nodes per cycle, so the visited set is a union of rows in one residue class modulo 3 and one column. That explains the factor 3 without appealing to the search. What it does **not** yet prove is that every correct algorithm is forced into that pattern (its open items (O1)-(O5)); so the theorem for all tori is still open, but the mechanism is now isolated. A proof for *all* of them needs a structural argument rather than a search. Here is why: the robots must sometimes travel around the torus, so the reachable state space grows with the torus and the search cannot be made size-independent directly.
  - **The search does not scale.** The 45 tori take about 2 CPU-h; the next ones, 33x36 and 36x36, are larger by a factor of about 3 in each direction, and the number of initial configurations grows with the square of the side. So the search stops at 30, and the boundary is not a mathematical one.
  - **Pattern to explain.** B moves its group in steps of 3 rows per period. I did not analyse the other 2-colour algorithms found on small tori.
  - **Possible route.** Classify the "travelling" patterns of 3 robots with 2 colours on the infinite grid and show that their translation vectors are always in 3Z x 3Z modulo the swept band.
  - **Status.** That route has now been followed, without a search, and the proof is complete: `proof/torus-two-colours-structural.md` (the mechanism and the factor 3), `proof/torus-two-colours-cluster.md` (the cluster configurations), `proof/torus-two-colours-meetings.md` (the meetings, and the spacing of the surviving pattern), `proof/torus-two-colours-colours.md` (the colour-change bits, and a parity obstruction), and `proof/torus-two-colours-branches.md` (the three branches that were left open). `proof/torus-two-colours-status.md` is the map: the chain of eight links, the corrections found on the way (forty-one, all applied), and what is still open: the parity exception for the tori with 6 | C and 6 | R, a few colour-change bits that do not affect the chain, and a referee for the last four reports.
- **Self-consistent frames** (a fixed frame per robot) were not searched.
- **phi = 2.** The variant `torus-fsync-perpetual-phi2` was not touched.
