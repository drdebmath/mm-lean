# The papers of the survey: what is formalised

One row per paper of the survey.  The **keys** are those of
`../MobilityMatters/data/references.json` (411 of them), the family is the
survey family whose variants record the paper, and the file is the paper's own file
`MobilityMatters/Papers/<Key>.lean`.

## The columns

| column | what it means |
|---|---|
| **key** | the citation key of the paper. |
| **family** | the survey family (`verify/survey/<family>.md`) whose variants record the paper.  Several families when the survey records the paper in several of them. |
| **statements** | the number of the survey's **obligations** that the paper carries: the results and the lower bounds of `MobilityMatters/Formalization/Claims.lean` whose Lean name carries the citation key.  These are the statements the paper lane formalises and then connects to the survey. |
| **proved** | how many of those statements are **proved** in Lean: the obligation is discharged, in a model in which the smaller values exist and some algorithm meets the goal.  A **vacuous** discharge does **not** count here (rules of `OPENCODE.md` §2), and neither does a refutation: it is recorded in the notes.  A **weakened** or **conditional** discharge does count -- the generated obligation has a Lean proof -- and the notes say what the weakening is. |
| **file** | the paper's file `MobilityMatters/Papers/<Key>.lean`, or `—` when the paper is not formalised yet. |
| **notes** | the breakdown: the vacuous, the weakened, the conditional, the refuted and the undischarged statements; for a paper with a file, the number of statements the file's own correspondence table lists and how many of them are proved. |

## The state of the tracker

* **411** papers; **26** of them have a file (`MobilityMatters/Papers/`): the 20 committed and
  audited ones (`verify/papers-audit.md`), and 6 not yet committed.
* **649** survey statements in all; **13** of them are proved (11 papers carry at least one).
* **8** are discharged vacuously, **6** in a weakened form, **0** under a hypothesis that carries part of the proof; **8** are refuted by a theorem of the library; **0** are placeholders (`True`) and are discharged trivially; **620** are not discharged.
* the per-family rows are in `verify/survey/<family>.md`, which is the ledger of the
  statuses; this file is the summary over the papers.

## The papers

| key | family | statements | proved | file | notes |
|---|---|---|---|---|---|
| `Acharjee2019Shoreline` | evacuation | 0 | 0 | — |  |
| `Agarwalla2018DynamicRings` | dispersion | 1 | 0 | — | 1 not discharged |
| `Agathangelou2013Fat` | gathering | 1 | 0 | — | 1 not discharged |
| `Agmon2006Fault` | gathering | 3 | 0 | — | 3 not discharged |
| `Akitaya2021Musketeers` | centralised-transformations | 0 | 0 | — |  |
| `Albers2000Exploring` | exploration | 1 | 0 | MobilityMatters/Papers/Albers2000Exploring.lean | 1 not discharged; the file lists 6 statements of the paper (audit of 22 Oct 2026): 0 proved (1 auxiliary counting fact); model DEFINED, WRONG MODEL for the deficiency |
| `Aleliunas1979Random` | exploration | 1 | 0 | MobilityMatters/Papers/Aleliunas1979Random.lean | 1 not discharged; the file lists 6 statements of the paper (audit of 22 Oct 2026): 0 proved; Lemma 2 and Theorem 4 only restate unfaithful structure fields (WRONG MODEL: `ExpectedTimes` not tied to the walk) |
| `Aljohani2018Faults` | mutual-visibility | 2 | 0 | — | 2 not discharged |
| `Almethen2020Pushing` | centralised-transformations | 1 | 0 | — | 1 not discharged |
| `Alsaedi2022Fat` | mutual-visibility | 2 | 0 | — | 2 not discharged |
| `Alsaedi2025Pattern` | pattern-formation | 1 | 0 | — | 1 not discharged |
| `Ambuhl2011Tree` | exploration | 2 | 0 | — | 2 not discharged |
| `Ando1999Convergence` | convergence | 1 | 0 | — | 1 not discharged |
| `AndresArroyo2018Bridging` | bridging-amoebots | 1 | 0 | — | 1 not discharged |
| `Asahiro2025MAS` | gathering | 2 | 0 | — | 2 not discharged |
| `Augustine2018Tradeoffs` | collaborative-exploration, dispersion | 16 | 1 | MobilityMatters/Papers/Augustine2018Tradeoffs.lean | 15 not discharged; the file lists 7 statements of the paper (audit of 22 Oct 2026): 0 proved in the file's own model; 2 CONDITIONAL (Theorem 1 on `hall`; a counting reading of Theorem 2 on `LabelInState`); Theorem 3 is a tautology; WRONG MODEL (non-anonymous nodes) and WRONG ALGORITHM (Algorithm 1 ignores the entry port). **22 Oct 2026:** Theorem 2 (`⌈log₂ k⌉ ≤ M` bits) and the `Ω(D)` bound of §3.1 are PROVED in the faithful model `MobilityMatters/Papers/DispersionModel.lean` (`theorem2`, `omegaD`), non-vacuous (`theorem2_tight`, `dist_path_end`); survey obligations not yet re-discharged |
| `BaezaYates1993Searching` | linear-search | 3 | 2 | MobilityMatters/Papers/BaezaYates1993Searching.lean | 1 not discharged (`rays_0`); the lower bound `obligation_lb_BaezaYates1993Searching_line_0` (`RNeeds model_line 9`) is now PROVED, non-vacuously, over `model_line` of `Survey/LinearSearch.lean` (and `obligation_optimal_time_line` with it); the file lists 10 statements of the paper: 4 proved (Theorem 2.1 lower bound for arbitrary unit-speed trajectories and for causal strategies; the step from Inequality (2) to `c ≥ 4`, by the quotient argument instead of the paper's `g(k)`; linear spiral search `9n` in the survey file), 6 NOT STATED (the reduction to `f`, the `g(k)` polynomials, the `9n - Θ(lg n)^i` remark, §2.2, §2.3, §3 on) |
| `BaezaYates1995Parallel` | evacuation | 2 | 0 | — | 2 not discharged |
| `Bagheri2019Triangles` | evacuation | 1 | 0 | — | 1 not discharged |
| `Balabonski2018Certified` | oblivious-exploration | 0 | 0 | — |  |
| `Balamohan2016Tokens` | black-hole-search | 3 | 0 | — | 3 not discharged |
| `Bampas2009LockIn` | exploration-recolourable | 1 | 0 | — | 1 not discharged |
| `Bampas2019Speeds` | evacuation, linear-search | 6 | 1 | — | 1 proved in a weakened form; 5 not discharged |
| `Bandettini2011Survey` | gathering | 0 | 0 | — |  |
| `Banerjee2024UnorientedGrids` | dispersion | 3 | 0 | — | 3 not discharged |
| `Banerjee2025OrientedGridsFT` | dispersion | 2 | 0 | — | 2 not discharged |
| `Barriere2002Capture` | decontamination | 1 | 0 | — | 1 not discharged |
| `Bazzi2019Stationary` | leader-election-amoebots | 2 | 0 | — | 2 not discharged |
| `Beck1964Linear` | linear-search | 0 | 0 | — |  |
| `Behrouz2025Byzantine` | evacuation | 2 | 0 | — | 2 not discharged |
| `Bellman1963Optimal` | linear-search | 0 | 0 | — |  |
| `Bender2002Pebble` | exploration | 1 | 0 | — | 1 not discharged |
| `Berard2016Formal` | oblivious-exploration | 1 | 0 | — | 1 refuted by a theorem of the library |
| `Bhagat2021kCircle` | partitioning-plane | 1 | 0 | — | 1 not discharged |
| `Bhagat2022Meet` | rendezvous | 0 | 0 | — |  |
| `Bhagat2024Fat` | mutual-visibility | 1 | 0 | — | 1 not discharged |
| `Blin2008Chasing` | decontamination | 0 | 0 | — |  |
| `Blin2010Exclusive` | oblivious-exploration | 3 | 0 | MobilityMatters/Papers/Blin2010Exclusive.lean | 2 proved vacuously; 1 refuted by a theorem of the library; the file (audited 22 Oct): 18 statements of the paper, 5 proved (Observation 1, Lemma 12, Corollary 1 for odd n, Theorem 1 for n = 3, 4, 5), 2 of them in part |
| `Blum1978Compass` | black-hole-search, exploration, exploration-recolourable | 0 | 0 | — |  |
| `Bockenhauer2023Inports` | exploration-recolourable | 7 | 0 | — | 7 not discharged |
| `Bojko2022Dual` | exploration-recolourable | 4 | 0 | — | 4 not discharged |
| `Bonnet2011Grid` | oblivious-exploration | 0 | 0 | — |  |
| `Bonnet2014Metrics` | oblivious-exploration | 0 | 0 | — |  |
| `Borowiecki2025Discrete` | evacuation | 0 | 0 | — |  |
| `Bose2020Fat` | pattern-formation | 1 | 0 | — | 1 not discharged |
| `Bose2021Opaque` | pattern-formation | 3 | 0 | — | 1 not discharged; 2 not discharged |
| `Bouchard2016Byzantine` | gathering-graphs | 1 | 0 | MobilityMatters/Papers/Bouchard2016Byzantine.lean | 1 not discharged; rewritten on the faithful model `GatheringModel` (22 Oct 2026): Theorem 3.2 (`theorem3_2`, the lower bound quoted from Dieudonne2014 Theorem 4.7) PROVED for 2 ≤ k ≤ f (k = 1 not covered by the paper's proof); Theorems 3.1 (if), 3.3, 4.1-4.3 NOT STATED |
| `Bouchard2022Polynomial` | gathering-graphs | 1 | 0 | MobilityMatters/Papers/Bouchard2022Polynomial.lean | 1 not discharged; the file lists 1 statement of the paper (audit of 22 Oct 2026): 0 proved; NOT STATED (placeholder removed); team size corrected to 5f²+6f+2 |
| `Bouchard2023Almost` | treasure-hunt | 1 | 0 | — | 1 not discharged |
| `Bouchard2023Chatter` | gathering-graphs | 1 | 0 | MobilityMatters/Papers/Bouchard2023Chatter.lean | 1 not discharged; the file lists 4 statements of the paper (audit of 22 Oct 2026): 0 proved; NOT STATED (placeholders removed); the silent perception is defined but unused |
| `Bournat2017Perpetual` | dynamic-exploration | 0 | 0 | — |  |
| `Bournat2019Highly` | dynamic-exploration | 0 | 0 | — |  |
| `Bouzid2011Homonyms` | gathering | 0 | 0 | — |  |
| `Bouzid2013Crash` | gathering | 1 | 0 | — | 1 not discharged |
| `Bramas2015WaitFree` | gathering | 1 | 0 | — | 1 not discharged |
| `Bramas2016Probabilistic` | pattern-formation | 1 | 0 | — | 1 not discharged |
| `Bramas2017RandomBit` | scattering | 2 | 0 | — | 2 not discharged |
| `Bramas2018Four` | pattern-formation | 0 | 0 | — |  |
| `Bramas2020Poleless` | exploration-luminous | 0 | 0 | — |  |
| `Bramas2021Infinite` | exploration-luminous | 0 | 0 | — |  |
| `Bramas2022Beedroids` | exploration-luminous | 0 | 0 | — |  |
| `Bramas2023Chirality` | exploration-luminous | 18 | 0 | — | 1 proved vacuously; 17 not discharged |
| `Bramas2023Indulgent` | gathering | 1 | 0 | — | 1 not discharged |
| `Bramas2025TradeOff` | exploration-luminous | 0 | 0 | — |  |
| `Bramas2026AsyncGrid` | exploration-luminous | 6 | 0 | — | 6 not discharged |
| `Bramas2026Grey` | exploration-luminous | 0 | 0 | — |  |
| `Bramas2026StandUp` | exploration-luminous | 0 | 0 | — |  |
| `Brandt2017Collaboration` | evacuation | 1 | 0 | — | 1 not discharged |
| `Brandt2020Rays` | evacuation | 2 | 0 | — | 2 not discharged |
| `Briones2023Asynchronous` | leader-election-amoebots | 2 | 0 | — | 2 not discharged |
| `Buchin2022Energy` | — | 0 | 0 | — |  |
| `Budach1978Labyrinths` | exploration, exploration-recolourable | 0 | 0 | MobilityMatters/Papers/Budach1978Labyrinths.lean | the file lists 1 statement of the paper (audit of 22 Oct 2026): 0 proved; NOT STATED; WRONG MODEL (edge direction, missing directions, no finiteness) |
| `Cannon2016Compression` | compression-amoebots | 1 | 0 | — | 1 not discharged |
| `Cannon2019Separation` | separation-amoebots | 1 | 0 | — | 1 not discharged |
| `Casteigts2012TVG` | — | 0 | 0 | — |  |
| `Castenow2022Unifying` | gathering, near-gathering | 2 | 0 | — | 1 not discharged; 1 not discharged |
| `Chalopin2010Map` | map-construction | 3 | 0 | — | 3 not discharged |
| `Chalopin2010Silent` | oblivious-exploration | 0 | 0 | — |  |
| `Chalopin2025SelfStab` | leader-election-amoebots | 1 | 0 | — | 1 not discharged |
| `Chalopin2026Holes` | leader-election-amoebots | 1 | 0 | — | 1 not discharged |
| `Chalopin2026Stationary` | leader-election-amoebots | 2 | 0 | — | 2 not discharged |
| `Chand2023Cover` | mds-agents | 1 | 0 | — | 1 not discharged |
| `Chand2023FaultTolerant` | dispersion | 1 | 0 | — | 1 not discharged |
| `Chand2025Butterfly` | subgraph-counting-agents | 1 | 0 | — | 1 not discharged |
| `Chand2025Trees` | bfs-agents, mst-agents | 2 | 0 | — | 2 not discharged |
| `Chand2026MDS` | leader-election-agents, mds-agents | 2 | 0 | — | 2 not discharged |
| `Chand2026Triangle` | subgraph-counting-agents | 1 | 0 | — | 1 not discharged |
| `Chrobak2015GroupSearch` | evacuation, linear-search | 3 | 1 | — | 1 proved in a weakened form; 2 not discharged |
| `Chuangpishit2019Average` | evacuation | 0 | 0 | — |  |
| `Chuangpishit2020MultiObjective` | evacuation | 0 | 0 | — |  |
| `Chuangpishit2020Triangles` | evacuation | 6 | 0 | — | 6 not discharged |
| `Cicerone2019Asynchronous` | pattern-formation | 1 | 0 | — | 1 not discharged |
| `Cieliebak2012Gathering` | gathering | 1 | 0 | — | 1 not discharged |
| `Clement2010Cost` | scattering | 1 | 0 | — | 1 not discharged |
| `Cohen2005Gravitational` | convergence | 1 | 0 | — | 1 not discharged |
| `Cohen2008Label` | exploration, exploration-recolourable | 5 | 0 | — | 5 not discharged |
| `Cohen2008Spreading` | ring-deployment | 0 | 0 | — |  |
| `Coleman2023Delivery` | evacuation | 0 | 0 | — |  |
| `Coleman2026Plane` | evacuation | 0 | 0 | — |  |
| `Conley2025Inspection` | evacuation | 0 | 0 | — |  |
| `CordLandwehr2011Convergence` | convergence | 0 | 0 | — |  |
| `Cosson2023BFDN` | collaborative-exploration | 3 | 0 | — | 3 not discharged |
| `Cosson2024Mining` | collaborative-exploration | 1 | 0 | — | 1 not discharged |
| `Cosson2024Potential` | collaborative-exploration | 2 | 0 | — | 2 not discharged |
| `Cosson2025Asynchronous` | collaborative-exploration | 1 | 0 | — | 1 not discharged |
| `Cosson2026Polylog` | collaborative-exploration | 2 | 0 | — | 2 not discharged |
| `Czyzowicz2006Complexity` | black-hole-search | 1 | 0 | — | 1 not discharged |
| `Czyzowicz2009Fat` | gathering | 1 | 0 | — | 1 not discharged |
| `Czyzowicz2011Patrolling` | patrolling | 3 | 1 | — | 1 proved in a weakened form; 2 not discharged |
| `Czyzowicz2012Everywhere` | rendezvous | 1 | 0 | — | 1 not discharged |
| `Czyzowicz2012Forget` | rendezvous | 2 | 0 | — | 1 refuted by a theorem of the library; 1 not discharged |
| `Czyzowicz2012Periodic` | exploration | 2 | 0 | — | 2 not discharged |
| `Czyzowicz2014Evacuating` | evacuation | 9 | 0 | — | 9 not discharged |
| `Czyzowicz2015Wireless` | evacuation | 9 | 0 | — | 9 not discharged |
| `Czyzowicz2016MultipleExits` | evacuation | 0 | 0 | — |  |
| `Czyzowicz2017Faulty` | evacuation | 3 | 0 | — | 3 not discharged |
| `Czyzowicz2017Patrolmen` | patrolling | 1 | 0 | — | 1 not discharged |
| `Czyzowicz2018GodSaveQueen` | evacuation | 3 | 0 | — | 3 not discharged |
| `Czyzowicz2018Priority` | evacuation | 1 | 0 | — | 1 not discharged |
| `Czyzowicz2019Energy` | evacuation | 0 | 0 | — |  |
| `Czyzowicz2019FaultyLine` | linear-search | 1 | 1 | — | 1 proved in a weakened form |
| `Czyzowicz2019GroupSearch` | evacuation | 0 | 0 | — |  |
| `Czyzowicz2019Plane` | evacuation | 0 | 0 | — |  |
| `Czyzowicz2020FaceToFace` | evacuation | 2 | 0 | — | 2 not discharged |
| `Czyzowicz2021Byzantine` | linear-search | 1 | 1 | — | 1 proved in a weakened form |
| `Czyzowicz2021GroupEvacuation` | evacuation | 3 | 0 | — | 3 not discharged |
| `Czyzowicz2021NearMajority` | evacuation | 1 | 0 | — | 1 not discharged |
| `Czyzowicz2021TimeEnergy` | evacuation | 0 | 0 | — |  |
| `DAngelo2015Unified` | oblivious-exploration | 1 | 0 | — | 1 not discharged |
| `DAngelo2020Silent` | leader-election-amoebots | 2 | 0 | — | 2 not discharged |
| `Darwich2023Torus` | exploration-luminous | 13 | 0 | — | 13 not discharged |
| `Das2007Map` | map-construction | 2 | 0 | — | 2 not discharged |
| `Das2015Sequences` | pattern-sequences | 1 | 0 | — | 1 not discharged |
| `Das2016Lights` | gathering | 1 | 0 | — | 1 not discharged |
| `Das2019Survey` | map-construction | 0 | 0 | — |  |
| `Das2020Luminous` | pattern-sequences | 2 | 0 | — | 2 not discharged |
| `Das2021FiniteMemory` | — | 0 | 0 | — |  |
| `Das2021MemoryOptimal` | dispersion | 1 | 0 | MobilityMatters/Papers/Das2021MemoryOptimal.lean | 1 not discharged; the file lists 7 statements of the paper (audit of 22 Oct 2026): 0 of the paper's own statements proved; the "lower bound" is plain cardinality; WRONG MODEL (the coin is never flipped). **22 Oct 2026:** the cited Ω(log k) bits and Ω(D) time of Augustine–Moses and the anonymous impossibility of the abstract are PROVED in `MobilityMatters/Papers/DispersionModel.lean` (`theorem2`, `omegaD`, `anonymous_impossible`); the quoted Ω(log ∆) is not |
| `Das2022Landmark` | dynamic-exploration | 1 | 0 | — | 1 not discharged |
| `Das2024Visibility` | — | 0 | 0 | — |  |
| `Das2025MISGrid` | exploration-luminous | 0 | 0 | — |  |
| `Das2025SilentRing` | dispersion | 1 | 0 | — | 1 not discharged |
| `Das2025Triangular` | exploration-luminous | 5 | 0 | — | 5 not discharged |
| `Datta2013Local` | exploration-luminous | 4 | 1 | — | 1 proved vacuously; 2 not discharged |
| `Datta2015Enabling` | exploration-luminous | 0 | 0 | — |  |
| `Daymude2017Improved` | leader-election-amoebots | 1 | 0 | — | 1 not discharged |
| `Daymude2018Coating` | coating-amoebots | 2 | 0 | — | 2 not discharged |
| `Daymude2020Hull` | convex-hull-amoebots | 1 | 0 | — | 1 not discharged |
| `Daymude2021Energy` | energy-distribution-amoebots | 1 | 0 | — | 1 not discharged |
| `Daymude2023Canonical` | leader-election-amoebots | 0 | 0 | — |  |
| `DeMarco2006Asynchronous` | rendezvous | 1 | 0 | — | 1 not discharged |
| `Defago2002Circle` | circle-formation | 1 | 0 | — | 1 not discharged |
| `Defago2006Fault` | — | 0 | 0 | — |  |
| `Defago2008NonUniform` | circle-formation | 1 | 0 | — | 1 not discharged |
| `Defago2023ModelChecking` | gathering | 0 | 0 | — |  |
| `Degener2011Tight` | gathering | 1 | 0 | — | 1 not discharged |
| `Delporte2013Homonyms` | gathering | 0 | 0 | — |  |
| `Deng1999Exploring` | exploration | 1 | 0 | — | 1 not discharged |
| `Derakhshandeh2014Amoebot` | — | 0 | 0 | — |  |
| `Derakhshandeh2015Leader` | leader-election-amoebots, shape-formation-amoebots | 2 | 0 | — | 1 not discharged; 1 not discharged |
| `Derakhshandeh2016Universal` | shape-formation-amoebots | 2 | 0 | — | 2 not discharged |
| `Derakhshandeh2017Coating` | coating-amoebots | 2 | 0 | — | 2 not discharged |
| `Dereniowski2015Fast` | collaborative-exploration | 2 | 0 | — | 2 not discharged |
| `Dessmark2006Deterministic` | rendezvous | 4 | 0 | MobilityMatters/Papers/Dessmark2006Deterministic.lean | 4 not discharged (the survey's lower bounds are Ω(n²) (Thm 4.4), Ω(n + log λ) on trees, Ω(d log λ) on rings with simultaneous start; none is discharged by this file); new file (22 Oct 2026, not yet audited), on the new faithful two-agent model `MobilityMatters/Papers/RendezvousModel.lean` (§1.1: labels only, degree and entry port, adversarial ports, starts and startup times, agents not present before startup, cost from the later startup): PROVED Theorem 2.1 (Extend-Labels meets on K₂ within 2⌊log l⌋+6 steps, arbitrary startup; `theorem2_1`), Theorem 2.3's Ω(log l) part on the two-node graph with simultaneous start (`theorem2_3_log`, `theorem2_3_log_cost`: cost ≥ ⌊log₂ l⌋), the optimality of Extend-Labels on K₂ up to a factor 2 (`k2_optimal_cost`, which also witnesses non-vacuity), Proposition 3.1's Ω(n) part on the oriented ring with arbitrary startup (`prop3_1_linear`, `prop3_1_linear_cost`: cost ≥ (⌊n/2⌋−2)/4, any start distance D' ≤ n/2), non-vacuous per pair of labels (`waitOrWalk_meets`, `waitOrWalk_antipodal`); NOT STATED: Theorems 2.2, 2.3 (Ω(n) part, two stars), 3.1 (Θ(D log l)), 3.2, 3.3, 4.1–4.4 and the lemmas of §3–§4 |
| `Devillez2021Tree` | evacuation | 0 | 0 | — |  |
| `Devismes2010Small` | oblivious-exploration | 0 | 0 | — |  |
| `Devismes2012Grid` | oblivious-exploration | 2 | 0 | — | 2 not discharged |
| `Devismes2013Probabilistic` | oblivious-exploration | 4 | 0 | — | 4 not discharged |
| `Devismes2019Torus` | oblivious-exploration | 0 | 0 | — |  |
| `Devismes2026Homonymous` | gathering-graphs | 1 | 0 | MobilityMatters/Papers/Devismes2026Homonymous.lean | 1 refuted by a theorem of the library; the file lists 3 statements of the paper (audit of 22 Oct 2026): 0 proved; NOT STATED (placeholders removed, including `Gatherable := True`); WRONG MODEL for homonyms (label leak) |
| `DiLuna2014Robots` | mutual-visibility | 0 | 0 | — |  |
| `DiLuna2017Mutual` | mutual-visibility | 9 | 0 | — | 1 not discharged; 8 not discharged |
| `DiLuna2020Dynamic` | dynamic-exploration | 2 | 0 | — | 2 not discharged |
| `DiLuna2020MobileRAM` | shape-formation-amoebots | 0 | 0 | — |  |
| `DiLuna2020Shape` | shape-formation-amoebots | 3 | 0 | — | 3 not discharged |
| `DiLuna2025Byzantine` | black-hole-search | 2 | 0 | — | 2 not discharged |
| `DiLuna2025DynamicBHS` | black-hole-search | 2 | 0 | — | 2 not discharged |
| `Dieudonne2008Circle` | uniform-circle-formation | 1 | 0 | — | 1 not discharged |
| `Dieudonne2009Scatter` | scattering | 2 | 0 | — | 2 not discharged |
| `Dieudonne2010Leader` | pattern-formation | 1 | 0 | — | 1 not discharged |
| `Dieudonne2012Tokens` | exploration | 2 | 0 | — | 2 not discharged |
| `Dieudonne2013Geoleader` | leader-election-plane | 2 | 0 | — | 2 not discharged |
| `Dieudonne2014Mischief` | gathering-graphs | 2 | 0 | MobilityMatters/Papers/Dieudonne2014Mischief.lean | 2 not discharged; rewritten on the faithful model `GatheringModel` (22 Oct 2026): Theorem 4.7 (strongly Byzantine, size known, f good agents insufficient) PROVED for f ≥ 2 (`theorem4_7`, with the paper's two executions on the ring of 2f nodes); the speed fact PROVED (`walk_length_le`); Theorems 3.6, 3.10, 3.11, 4.4-4.6 NOT STATED |
| `Dieudonne2015Polynomial` | rendezvous | 1 | 0 | — | 1 not discharged |
| `Dieudonne2016Anonymous` | gathering-graphs | 2 | 0 | MobilityMatters/Papers/Dieudonne2016Anonymous.lean | 1 refuted by a theorem of the library; 1 not discharged; rewritten on the faithful model `GatheringModel` (22 Oct 2026): Lemma 3.1 (both cases, the homolog induction included), Theorem 3.1 only-if, and the 'every agent has a homolog' step PROVED, unconditionally (the earlier `hhom` hypothesis is now a theorem); Theorem 3.1 if-part, Theorem 4.1 NOT STATED |
| `Diks2004Tree` | exploration | 5 | 0 | MobilityMatters/Papers/Diks2004Tree.lean | 5 not discharged; the file lists 10 statements of the paper (audit of 22 Oct 2026): 1 proved (Theorem 4.1); Proposition 2.2 partial (state count); Proposition 2.1 PROVED (VACUOUS), renamed `proposition2_1_vacuous` |
| `Disser2019Pebbles` | collaborative-exploration, exploration | 4 | 0 | — | 4 not discharged |
| `Disser2019Second` | evacuation | 1 | 0 | — | 1 not discharged |
| `Disser2020General` | collaborative-exploration | 1 | 0 | MobilityMatters/Papers/Disser2020General.lean | 1 not discharged; the file lists 7 statements of the paper (audit of 22 Oct 2026): 0 proved; the survey's transfer is proved only in its pigeonhole step; the model is not the paper's |
| `Doan2017Perpetual` | oblivious-exploration | 0 | 0 | — |  |
| `Dobrev2006Searching` | black-hole-search | 8 | 0 | MobilityMatters/Papers/Dobrev2006Searching.lean | 8 not discharged (no bridge to the generated model yet); the file (not yet audited; model in `Papers/BlackHoleModel.lean`: asynchronous agents, fair schedules, whiteboards, anonymous port-labelled graph, report = a path to the black hole): 16 rows, 5 statements of the paper proved — §2.2.2 (two agents needed, `two_agents_needed`, on every simple graph with ≥ 3 nodes; candidate for `lb_..._async_sod_0`, `_async_map_0`, `_tokens_map_0`), Lemma 2.1 (`BlackHoleModel.lemma2_1`), Corollary 2.3 (cut vertex, `corollary2_3`), Corollary 2.4 (n unknown, `corollary2_4`, on the 2-connected rings of 3 and 5 nodes), Theorem 3.4 for 3 ≤ Δ ≤ n − 4 (Δ + 1 agents needed, `theorem3_4`, `theorem3_4_team`: the paper's adversary on the spoked ring and the graph of Figure 2(b); candidate for `lb_..._async_whiteboards_0`); Theorem 3.4 for n − 4 < Δ, Theorems 3.6, 3.7, 4.1, 4.2, 5.3 NOT STATED; non-degeneracy witness: two agents solve the triangle (`BlackHoleModel.triangle_solves`); the upper bound Δ + 1 (Theorem 3.7) is not formalised |
| `Dobrev2007Ring` | black-hole-search | 4 | 0 | MobilityMatters/Papers/Dobrev2007Ring.lean | 4 not discharged (no bridge to the generated model yet); the file (not yet audited; model in `Papers/BlackHoleModel.lean`): 9 rows, 2 statements of the paper proved — Lemma 1 (two agents needed, `lemma1`, `lemma1_team`, every ring of n ≥ 3 nodes; candidate for `lb_Dobrev2007Ring_async_ring_0`) and Lemma 2 (n unknown ⇒ impossible, `lemma2`, on the rings of 3 and 5 nodes; candidate for `lb_Dobrev2007Ring_async_ring_2`); Theorem 1 (Ω(n log n) moves), the algorithms and §4 (dispersed agents) NOT STATED |
| `Dobrev2013Tokens` | black-hole-search | 1 | 0 | — | 1 not discharged |
| `Dobrev2020Shoreline` | evacuation | 0 | 0 | — |  |
| `Dudek1991Robotic` | map-construction | 1 | 0 | — | 1 not discharged |
| `Dufoulon2021Efficient` | leader-election-amoebots | 1 | 0 | — | 1 not discharged |
| `Dumitrescu2004Metamorphic` | centralised-transformations | 0 | 0 | — |  |
| `Dumitrescu2014Fence` | patrolling | 3 | 0 | — | 3 not discharged |
| `Dynia2007Maps` | collaborative-exploration | 0 | 0 | — |  |
| `Efrima2007Models` | — | 0 | 0 | — |  |
| `Efrima2009Partition` | k-grouping | 3 | 0 | — | 3 not discharged |
| `Emek2019Deterministic` | leader-election-amoebots | 1 | 0 | — | 1 not discharged |
| `Erlebach2021Temporal` | exploration | 2 | 0 | — | 2 not discharged |
| `Fekete2010Rectilinear` | evacuation | 0 | 0 | — |  |
| `Feletti2018Opaque` | uniform-circle-formation | 1 | 0 | — | 1 not discharged |
| `Feletti2023Log` | uniform-circle-formation | 1 | 0 | — | 1 not discharged |
| `Feletti2023Schedulers` | uniform-circle-formation | 2 | 0 | — | 2 not discharged |
| `Feletti2024Optimal` | uniform-circle-formation | 3 | 0 | — | 3 not discharged |
| `Feletti2025Transparency` | — | 0 | 0 | — |  |
| `Feletti2026Dancing` | pattern-sequences | 1 | 0 | — | 1 not discharged |
| `Fleischer2005Exploring` | exploration | 1 | 0 | — | 1 not discharged |
| `Flocchini1998Direction` | black-hole-search | 0 | 0 | — |  |
| `Flocchini1999Hard` | pattern-formation | 0 | 0 | — |  |
| `Flocchini2005Limited` | gathering | 2 | 0 | — | 1 not discharged; 1 not discharged |
| `Flocchini2008Arbitrary` | pattern-formation | 3 | 0 | — | 3 not discharged |
| `Flocchini2008Deployment` | ring-deployment | 2 | 0 | MobilityMatters/Papers/Flocchini2008Deployment.lean | 2 not discharged; the file (audited 22 Oct): 21 statements of the paper, 1 proved (Theorem 1, oblivious sensors, even n) |
| `Flocchini2008Hypercubes` | decontamination | 2 | 0 | MobilityMatters/Papers/Flocchini2008Hypercubes.lean | 2 not discharged; the file (audited 22 Oct): 20 statements of the paper, 6 proved (Properties 1–3, Lemma 1, the §2 tree shape, Property 4 for i ≥ 3); Property 4 false at i = 2 |
| `Flocchini2010Tree` | oblivious-exploration | 0 | 0 | — |  |
| `Flocchini2011Line` | oblivious-exploration | 0 | 0 | — |  |
| `Flocchini2012Book` | — | 0 | 0 | — |  |
| `Flocchini2012PingPong` | black-hole-search | 1 | 0 | — | 1 not discharged |
| `Flocchini2013Ring` | oblivious-exploration | 3 | 0 | MobilityMatters/Papers/Flocchini2013Ring.lean | 3 not discharged (no bridge to the generated model yet); the file (not yet audited): 13 rows, 3 statements of the paper proved — the §2.1 remark (start must be tower-free), Lemma 2.1 (`k ∣ n`, `k < n` impossible) and Theorem 4.1 part 2 (`ρ(n) > log n/(log 4 + 4)` for infinitely many `n`, via Chebyshev) — all against synchronous adversaries (stronger than the paper's ASYNC; inclusion not formalised); the 17-robot algorithm and Theorem 4.1 part 1 NOT STATED; non-degeneracy witness: 3 robots explore the 4-node ring |
| `Flocchini2016Constant` | gathering | 6 | 0 | — | 5 not discharged; 1 not discharged |
| `Flocchini2017Uniform` | circle-formation, uniform-circle-formation | 3 | 0 | — | 3 not discharged |
| `Flocchini2019Synchronous` | — | 0 | 0 | — |  |
| `Flocchini2023Asynchrony` | gathering | 0 | 0 | — |  |
| `Flocchini2025Separation` | separation | 1 | 0 | — | 1 not discharged |
| `Flocchini2026Universal` | universal-pattern-formation | 2 | 0 | — | 2 not discharged |
| `Fraigniaud2004Digraphs` | exploration | 1 | 0 | — | 1 not discharged |
| `Fraigniaud2005Automaton` | exploration | 1 | 0 | — | 1 not discharged |
| `Fraigniaud2005Space` | exploration | 1 | 0 | — | 1 not discharged |
| `Fraigniaud2006Collective` | collaborative-exploration | 4 | 0 | — | 4 not discharged |
| `Fraigniaud2006Oracle` | exploration | 0 | 0 | — |  |
| `Fraigniaud2006Reduced` | exploration | 1 | 0 | — | 1 not discharged |
| `Fraigniaud2008Advice` | treasure-hunt | 0 | 0 | — |  |
| `Fraigniaud2013Delays` | rendezvous | 1 | 0 | MobilityMatters/Papers/Fraigniaud2013Delays.lean | 1 refuted by a theorem of the library; the file (audited 22 Oct): 17 statements of the paper, 1 proved (Fact 1.1 only-if), Lemma 4.4 on the line only, 1 CONDITIONAL |
| `Fujinaga2015Pattern` | pattern-formation | 1 | 0 | — | 1 not discharged |
| `GanChaudhuri2010Transparent` | gathering | 1 | 0 | — | 1 not discharged |
| `GanChaudhuri2015Leader` | gathering, leader-election-plane | 2 | 0 | — | 2 not discharged |
| `Gasieniec2008Periodic` | exploration | 1 | 0 | — | 1 not discharged |
| `Gastineau2019Leader` | leader-election-amoebots | 1 | 0 | — | 1 not discharged |
| `Georgiou2019SearchFetch` | evacuation | 2 | 0 | — | 2 not discharged |
| `Georgiou2021Treasure` | evacuation | 0 | 0 | — |  |
| `Georgiou2022Asymmetric` | evacuation | 2 | 0 | — | 2 not discharged |
| `Georgiou2023Lp` | evacuation | 0 | 0 | — |  |
| `Georgiou2023OptimalCircle` | evacuation | 2 | 0 | — | 2 not discharged |
| `Georgiou2023WeightedLine` | evacuation | 4 | 0 | — | 4 not discharged |
| `Georgiou2024Disoriented` | evacuation | 0 | 0 | — |  |
| `Georgiou2025Polygons` | evacuation | 0 | 0 | — |  |
| `Georgiou2025Spirals` | evacuation | 0 | 0 | — |  |
| `Georgiou2025WeightedDisk` | evacuation | 4 | 0 | — | 4 not discharged |
| `Georgiou2026Fermat` | evacuation | 0 | 0 | — |  |
| `Georgiou2026Triangle` | evacuation | 1 | 0 | — | 1 not discharged |
| `Gervasi2004Flocking` | flocking | 1 | 0 | — | 1 not discharged |
| `Gmyr2020Tile` | hybrid-shape-formation | 3 | 0 | — | 3 not discharged |
| `Gorain2022Pebble` | treasure-hunt | 1 | 0 | — | 1 not discharged |
| `Gorain2022Silent` | dispersion | 1 | 0 | — | 1 not discharged |
| `Gotoh2021Dynamic` | dynamic-exploration | 1 | 0 | — | 1 not discharged |
| `Guilbault2011Asynchronous` | rendezvous | 1 | 0 | — | 1 refuted by a theorem of the library |
| `Hahn2024Large` | pattern-formation | 1 | 0 | — | 1 not discharged |
| `Heriban2018Optimally` | gathering | 1 | 0 | — | 1 not discharged |
| `Hideg2020Filling` | exploration-luminous | 0 | 0 | — |  |
| `Higashikawa2014Online` | collaborative-exploration | 0 | 0 | — |  |
| `Himani2025TriangularGrids` | dispersion | 1 | 0 | — | 1 not discharged |
| `Hinnenthal2024Shape3D` | hybrid-shape-formation | 1 | 0 | — | 1 not discharged |
| `Hiraoka2026Block` | exploration-recolourable | 5 | 0 | — | 5 not discharged |
| `Ilcinkas2008Ports` | exploration | 1 | 0 | — | 1 not discharged |
| `Ilcinkas2009Monotonicity` | decontamination | 2 | 0 | — | 2 not discharged |
| `Ilcinkas2018Ring` | exploration | 1 | 0 | — | 1 not discharged |
| `Ilcinkas2019Exploration` | oblivious-exploration | 0 | 0 | — |  |
| `Inoue2022Oblivious` | exploration-recolourable | 0 | 0 | — |  |
| `Italiano2022Directed` | dispersion | 7 | 0 | — | 7 not discharged |
| `Izumi2012TwoRobots` | convergence, gathering | 0 | 0 | — |  |
| `Izumi2018Connectivity` | scattering | 2 | 0 | — | 2 not discharged |
| `Jawhar2021Bike` | evacuation | 0 | 0 | — |  |
| `Jawhar2025Asymmetric` | evacuation | 0 | 0 | — |  |
| `Jiang2015Groups` | evacuation | 0 | 0 | — |  |
| `Kamei2024MIS` | exploration-luminous | 0 | 0 | — |  |
| `Kamei2025Rings` | exploration-luminous | 0 | 0 | — |  |
| `Kaminski2026Circles` | evacuation | 0 | 0 | — |  |
| `Kao1996Randomized` | linear-search | 2 | 0 | — | 2 not discharged |
| `Katreniak2011Convergence` | convergence | 1 | 0 | — | 1 not discharged |
| `Kaur2026Dynamic` | black-hole-search | 0 | 0 | — |  |
| `Kaur2026MIS` | mis-agents | 1 | 0 | — | 1 not discharged |
| `Kawamura2015Fence` | patrolling | 1 | 1 | — | 1 proved in a weakened form |
| `Kawamura2020Simple` | patrolling | 2 | 0 | — | 2 not discharged |
| `Kedia2022Alignment` | alignment-amoebots | 1 | 0 | — | 1 not discharged |
| `Kirkpatrick2024Separating` | convergence | 1 | 0 | — | 1 not discharged |
| `Kitamura2025TwoRobot` | — | 0 | 0 | — |  |
| `Klasing2007Hardness` | black-hole-search | 1 | 0 | — | 1 not discharged |
| `Klasing2008Ring` | gathering-graphs | 0 | 0 | — |  |
| `Kosowski2012Decomposition` | exploration | 1 | 0 | — | 1 not discharged |
| `Kostitsyna2023Fast` | shape-formation-amoebots | 0 | 0 | — |  |
| `Kostitsyna2024Coating3D` | coating-amoebots, hybrid-shape-formation | 0 | 0 | — |  |
| `Koucky2002Backtracking` | exploration | 0 | 0 | — |  |
| `Kowalski2008Meet` | rendezvous | 1 | 0 | — | 1 not discharged |
| `Kranakis2024Survey` | evacuation | 0 | 0 | — |  |
| `Kshemkalyani2019Efficient` | collaborative-exploration, dispersion | 11 | 1 | MobilityMatters/Papers/Kshemkalyani2019Efficient.lean | 10 not discharged; the file lists 4 statements of the paper (audit of 22 Oct 2026): 1 proved (Theorem 2.1); **22 Oct 2026:** Theorem 2.1 also PROVED in the faithful model `MobilityMatters/Papers/DispersionModel.lean` (local communication, port labelling; `theorem2_1`, tight by `theorem2_1_tight`) |
| `Kshemkalyani2019Fast` | dispersion | 1 | 0 | MobilityMatters/Papers/Kshemkalyani2019Fast.lean | 1 not discharged; the file lists 6 statements of the paper (audit of 22 Oct 2026): 1 proved (the Ω(k) time bound, cited from [Kshemkalyani2019Efficient]); the Ω(log k) memory row is a pigeonhole fact (CONDITIONAL: `IdInState`), not the paper's bound. **22 Oct 2026:** the cited Ω(log k) bits, Ω(k) and Ω(D) time are PROVED in the faithful model `MobilityMatters/Papers/DispersionModel.lean` (`theorem2`, `theorem2_1`, `omegaD`); the `log ∆` part of Ω(log(max(k, ∆))) is not |
| `Kshemkalyani2020Dynamic` | dispersion | 5 | 0 | — | 5 not discharged |
| `Kshemkalyani2020Global` | dispersion | 0 | 0 | — |  |
| `Kshemkalyani2020Grids` | dispersion | 10 | 0 | — | 10 not discharged |
| `Kshemkalyani2021NearOptimal` | dispersion | 2 | 0 | MobilityMatters/Papers/Kshemkalyani2021NearOptimal.lean | 2 not discharged; the file lists 3 statements of the paper (audit of 22 Oct 2026): 0 proved; the memory "lower bound" is a cardinality fact |
| `Kshemkalyani2022GlobalJ` | dispersion | 3 | 0 | — | 3 not discharged |
| `Kshemkalyani2024AgentLE` | mis-agents, mst-agents | 3 | 0 | — | 1 not discharged; 2 not discharged |
| `Kshemkalyani2025Almost` | collaborative-exploration, dispersion | 8 | 0 | — | 8 not discharged |
| `Kshemkalyani2025AsyncTCS` | dispersion | 0 | 0 | — |  |
| `Kshemkalyani2025NearLinear` | leader-election-agents, mst-agents | 2 | 0 | — | 1 not discharged; 1 not discharged |
| `Kshemkalyani2026Leader` | leader-election-agents, mis-agents | 2 | 0 | — | 2 not discharged |
| `Kuhn2010Dynamic` | — | 0 | 0 | — |  |
| `Kumar2026Grid` | dispersion | 1 | 0 | — | 1 not discharged |
| `Kupavskii2018Lower` | evacuation, linear-search | 2 | 0 | — | 2 not discharged |
| `Lamani2010Ring` | oblivious-exploration | 5 | 0 | MobilityMatters/Papers/Lamani2010Ring.lean | 5 not discharged (no bridge yet); the file (not yet audited): Lemma 1 (four robots cannot explore an even ring) PROVED for even `n ≥ 8` against synchronous adversaries, by a direct symmetry argument closing both cases of the paper (the paper appeals to [3] and [5]); `n = 6` NOT STATED (the paper's case-1 argument does not cover it); conclusion `k ≤ 4` PROVED for `k = 1, 2, 4`, `k = 3` NOT STATED; the five-robot algorithm and the appendix NOT STATED |
| `Lamprou2020Fast` | evacuation | 1 | 0 | — | 1 not discharged |
| `Leonardos2023Symmetric` | evacuation | 3 | 0 | — | 3 not discharged |
| `Li2017Convex` | evacuation | 0 | 0 | — |  |
| `Liu2015Groups` | evacuation | 0 | 0 | — |  |
| `Liu2018Team` | k-grouping | 0 | 0 | — |  |
| `Liu2022Square` | evacuation | 0 | 0 | — |  |
| `Mamino2016Square` | uniform-circle-formation | 1 | 0 | — | 1 not discharged |
| `Mandal2023Live` | dynamic-exploration | 1 | 0 | — | 1 not discharged |
| `Masuzawa2026Disorientation` | gathering | 2 | 0 | — | 2 not discharged |
| `Menc2017Rotor` | exploration-recolourable | 1 | 0 | — | 1 not discharged |
| `Michail2016Temporal` | exploration | 0 | 0 | — |  |
| `Michail2019Transformation` | centralised-transformations | 5 | 0 | — | 5 not discharged |
| `Miller2015Tradeoffs` | treasure-hunt | 1 | 0 | — | 1 not discharged |
| `Molla2019Randomness` | dispersion | 5 | 0 | — | 5 not discharged |
| `Molla2020WeakRing` | dispersion | 2 | 0 | — | 2 not discharged |
| `Molla2021ByzantineGraphs` | dispersion | 2 | 0 | — | 2 not discharged |
| `Molla2023Fast` | gathering-graphs | 1 | 0 | MobilityMatters/Papers/Molla2023Fast.lean | 1 not discharged; the file lists 4 statements of the paper (audit of 22 Oct 2026): 0 proved; NOT STATED (placeholders removed); model NOT FAITHFUL |
| `Mondal2017Uniform` | uniform-circle-formation | 1 | 0 | — | 1 not discharged |
| `Mondal2020Uniform` | uniform-circle-formation | 1 | 0 | — | 1 not discharged |
| `Mondal2025DkDDynamicRing` | dispersion | 2 | 0 | — | 2 not discharged |
| `Mondal2025SimulatingChirality` | dispersion | 1 | 0 | — | 1 not discharged |
| `Moses2024Shepherd` | dispersion | 1 | 0 | — | 1 not discharged |
| `Nagahama2022Grid` | exploration-luminous | 16 | 2 | — | 14 not discharged |
| `Nagahama2023Ring` | exploration-luminous | 5 | 0 | — | 5 not discharged |
| `Naito2025Beyond` | — | 0 | 0 | — |  |
| `Nakai2021Asynchronous` | gathering | 1 | 0 | — | 1 not discharged |
| `Nakajima2024Simulations` | — | 0 | 0 | — |  |
| `Navarra2023Coating` | coating-amoebots | 2 | 0 | — | 2 not discharged |
| `Navarra2023Line` | shape-formation-amoebots | 1 | 0 | — | 1 not discharged |
| `Navarra2025Scattering` | scattering-amoebots, shape-formation-amoebots | 3 | 0 | — | 2 not discharged; 1 not discharged |
| `Ninomiya2026Disjunctive` | — | 0 | 0 | — |  |
| `Oh2024Bridge` | bridging-amoebots | 1 | 0 | — | 1 not discharged |
| `Okumura2017Rendezvous` | gathering | 0 | 0 | — |  |
| `Okumura2023External` | gathering | 1 | 0 | — | 1 not discharged |
| `Ooshita2022Ring` | exploration-luminous | 9 | 0 | MobilityMatters/Papers/Ooshita2022Ring.lean | 4 proved vacuously; 5 not discharged (obligations not re-discharged); the file (rewritten 22 Oct 2026) lists 16 statements of the paper: 6 proved (Lemmas 4, 5, 6; Theorems 3 (n ≥ 3), 8, 12 (SSYNC)), 2 partial (Theorem 9 from GWW, n ≥ 4; Theorem 13 SSYNC from WWG, n ≥ 4), Theorem 7 FALSE AS STATED (tower {G,W} solvable, Algorithm 1 never moves there), 7 NOT STATED; the vacuous `confinement_lemma_vacuous` is replaced by a genuine `lemma4` |
| `Ooshita2024Crash` | exploration-luminous | 3 | 0 | — | 3 not discharged |
| `Ooshita2025Colors` | exploration-luminous | 3 | 0 | — | 1 refuted by a theorem of the library; 2 not discharged |
| `Otaka2026TwoState` | gathering | 9 | 0 | — | 9 not discharged |
| `Padalkin2025Joint` | shape-formation-amoebots | 0 | 0 | — |  |
| `Pagli2015Near` | near-gathering | 1 | 0 | — | 1 not discharged |
| `Pattanayak2018TwoExits` | evacuation | 4 | 0 | — | 4 not discharged |
| `Pattanayak2019Chauffeuring` | chauffeuring | 3 | 0 | — | 3 not discharged |
| `Pattanayak2019Crash` | gathering | 2 | 0 | — | 2 not discharged |
| `Pattanayak2020Collaborative` | evacuation | 0 | 0 | — |  |
| `Pattanayak2021Tolerating` | dispersion | 1 | 0 | — | 1 not discharged |
| `Pattanayak2023Spite` | dispersion | 1 | 0 | — | 1 not discharged |
| `Pattanayak2024MIS` | mis-agents | 2 | 0 | — | 1 not discharged; 1 not discharged |
| `Pattanayak2024Memoryless` | exploration | 1 | 0 | — | 1 not discharged |
| `Pattanayak2024TimeColor` | uniform-circle-formation | 1 | 0 | — | 1 not discharged |
| `Pattanayak2024Treasure` | treasure-hunt | 1 | 0 | — | 1 not discharged |
| `Pattanayak2025OptimalAsync` | dispersion | 1 | 0 | — | 1 not discharged |
| `Pelc2018Crash` | — | 0 | 0 | — |  |
| `Pelc2019Survey` | exploration-recolourable, gathering-graphs, rendezvous, treasure-hunt | 0 | 0 | — |  |
| `Peleg2005Swarms` | exploration-luminous | 0 | 0 | — |  |
| `Poudel2021FaultTolerant` | mutual-visibility | 2 | 0 | — | 2 not discharged |
| `Poudel2021TimeOptimal` | gathering | 2 | 0 | — | 1 not discharged; 1 not discharged |
| `Pramanick2023MIS` | exploration-luminous | 0 | 0 | — |  |
| `Pramanick2025Mobility` | gathering | 0 | 0 | — |  |
| `Prencipe2007Impossibility` | gathering | 3 | 0 | — | 3 not discharged |
| `Priezzhev1996Eulerian` | exploration-recolourable | 0 | 0 | — |  |
| `Pyati2026Separation` | separation | 1 | 0 | — | 1 not discharged |
| `Rauch2021Chirality` | exploration-luminous | 4 | 0 | — | 4 not discharged |
| `Reingold2008Undirected` | exploration | 1 | 0 | — | 1 not discharged |
| `Rollik1980Planar` | exploration | 0 | 0 | — |  |
| `Sangnier2020Verification` | oblivious-exploration | 0 | 0 | — |  |
| `Saxena2025Balanced` | dispersion | 1 | 0 | — | 1 not discharged |
| `Saxena2025PathConnected` | dispersion | 1 | 0 | — | 1 not discharged |
| `Saxena2026Highly` | dynamic-exploration | 0 | 0 | — |  |
| `Seike2023Separation` | separation | 1 | 0 | — | 1 not discharged |
| `Shannon1951Maze` | exploration | 0 | 0 | — |  |
| `Sharma2015Optimal` | mutual-visibility | 3 | 0 | — | 2 not discharged; 1 not discharged |
| `Sharma2016Complete` | mutual-visibility | 1 | 0 | — | 1 not discharged |
| `Sharma2017Logarithmic` | mutual-visibility | 1 | 0 | — | 1 not discharged |
| `Sharma2018Fat` | mutual-visibility | 1 | 0 | — | 1 not discharged |
| `Sharma2021Constant` | mutual-visibility | 2 | 0 | — | 2 not discharged |
| `Sharma2025Discrete` | — | 0 | 0 | — |  |
| `Shimoyama2022Cactus` | exploration-recolourable | 0 | 0 | — |  |
| `Shintaku2020Knowledge` | dispersion | 1 | 0 | MobilityMatters/Papers/Shintaku2020Knowledge.lean | 1 not discharged; the file lists 8 statements of the paper (audit of 22 Oct 2026): 0 proved; Lemma 1 partial (the arithmetic step only) |
| `Sudo2015Whiteboards` | exploration-recolourable | 0 | 0 | — |  |
| `Sudo2024NearLinear` | dispersion | 2 | 0 | — | 2 not discharged |
| `Sudo2026SelfStabilizing` | exploration-recolourable | 0 | 0 | — |  |
| `Sun2020Byzantine` | linear-search | 0 | 0 | — |  |
| `Suzuki1999Formation` | convergence, gathering, pattern-formation, uniform-circle-formation | 0 | 0 | — |  |
| `TaShma2014Deterministic` | rendezvous, treasure-hunt | 2 | 0 | MobilityMatters/Papers/TaShma2014Deterministic.lean | 2 not discharged; the file lists 6 statements of the paper (audit of 22 Oct 2026): 0 proved; NOT STATED (placeholders removed); UXS/UTS/SUXS not formalised |
| `Takahashi2025Recolorable` | exploration-recolourable | 2 | 0 | — | 2 not discharged |
| `Terai2023Gathering` | gathering | 6 | 0 | — | 5 not discharged; 1 not discharged |
| `Toffoli1991Programmable` | — | 0 | 0 | — |  |
| `Vaidyanathan2015Log` | mutual-visibility | 1 | 0 | — | 1 not discharged |
| `Viglietta2013Rendezvous` | gathering | 2 | 0 | — | 1 not discharged; 1 not discharged |
| `Weber2023Energy` | energy-distribution-amoebots | 1 | 0 | — | 1 not discharged |
| `Wei2014Convex` | evacuation | 0 | 0 | — |  |
| `Wei2016Affected` | evacuation | 0 | 0 | — |  |
| `Wei2016Competitive` | evacuation | 0 | 0 | — |  |
| `Xin2007Faster` | treasure-hunt | 1 | 0 | MobilityMatters/Papers/Xin2007Faster.lean | 1 not discharged; the file (audited 22 Oct): 20 statements of the paper, 5 proved (text claims and proof steps; no numbered lemma or theorem) |
| `Xu2013Groups` | evacuation | 0 | 0 | — |  |
| `Yamauchi2014Randomized` | pattern-formation | 1 | 0 | — | 1 not discharged |
| `Yanovski2003Ant` | exploration-recolourable | 1 | 0 | — | 1 not discharged |
| `Zhang2012Ratio` | exploration-recolourable | 0 | 0 | — |  |

## The papers that are formalised

The 20 committed paper files (and the support file `GatheringSupport.lean`) were audited on
22 October 2026 (`verify/papers-audit.md`), and their counts below are the **genuine** ones:
a definition, a `True` placeholder, a tautology, a vacuous lemma, a cardinality fact presented
as a lower bound, or a result about an unfaithful model does **not** count as proved.  Over the
20 audited files, **4** paper statements are genuinely proved (Diks2004 Theorem 4.1;
Dieudonne2016 Lemma 3.1, first case; Kshemkalyani2019Efficient Theorem 2.1; the Ω(k) time
bound in Kshemkalyani2019Fast, which is cited from Kshemkalyani2019Efficient), so **3** are
results of the formalised papers themselves; **5** more are honestly CONDITIONAL on a
hypothesis that carries the key step (Dieudonne2016 Lemma 3.1 second case, Lemma 3.1 and
Theorem 3.1 only-if; Augustine Theorem 1 and the counting reading of Theorem 2).  The five
uncommitted files `Blin2010Exclusive`, `Flocchini2008Deployment`, `Flocchini2008Hypercubes`,
`Fraigniaud2013Delays` and `Xin2007Faster` were audited and repaired on 22 October 2026 under
the same rules (four of them did not compile before; all now compile with `lake env lean`);
their counts below are genuine: 18 paper statements proved over the five (Blin 5, two in part;
Flocchini Deployment 1; Flocchini Hypercubes 6; Fraigniaud 1, plus Lemma 4.4 on the line;
Xin 5, none a numbered result), and 2 CONDITIONAL.  On 22 October 2026 the gathering papers Dieudonne2016Anonymous, Dieudonne2014Mischief and
Bouchard2016Byzantine were rewritten on the new faithful model `MobilityMatters/Papers/GatheringModel.lean`
(anonymous/homonymous/distinct labels, wake-up schedule, exchange of information, halting states,
Byzantine budget); their rows below supersede the audit counts: Dieudonne2016 Lemma 3.1 (both cases)
and Theorem 3.1 only-if are now proved unconditionally, Dieudonne2014 Theorem 4.7 (f ≥ 2) and
Bouchard2016 Theorem 3.2 (2 ≤ k ≤ f) are proved.  On the same day the dispersion lower bounds were proved in the
faithful model `MobilityMatters/Papers/DispersionModel.lean` (anonymous port-labelled graph,
synchronous rounds, local communication through the multiset of co-located (state, entry port)
pairs, labels stored in the state, adversarial start): Augustine–Moses Theorem 2 (`⌈log₂ k⌉ ≤ M`
bits, by the sticky-robots argument), the `Ω(D)` bound of their §3.1, Kshemkalyani–Ali Theorem 2.1
(`T ≥ k − 1` on the path), and the anonymous impossibility; all non-vacuous, attained by the
walker algorithm on the path for every port labelling.  The rows of Augustine2018Tradeoffs,
Kshemkalyani2019Efficient, Kshemkalyani2019Fast and Das2021MemoryOptimal note this; the survey
obligations are not yet re-discharged through it.

| key | the paper | the file | the statements of the file |
|---|---|---|---|
| `Albers2000Exploring` | Albers and Henzinger, SIAM J. Comput. 29(4), 2000 | `MobilityMatters/Papers/Albers2000Exploring.lean` | 6 statements of the paper; 0 proved (1 auxiliary counting fact); model DEFINED, WRONG MODEL for the deficiency |
| `Aleliunas1979Random` | Aleliunas et al., FOCS 1979 | `MobilityMatters/Papers/Aleliunas1979Random.lean` | 6 statements of the paper; 0 proved; Lemma 2 and Theorem 4 only restate unfaithful structure fields (WRONG MODEL: `ExpectedTimes` not tied to the walk) |
| `Augustine2018Tradeoffs` | Augustine et al., ICDCN 2018, 2018 | `MobilityMatters/Papers/Augustine2018Tradeoffs.lean` | 7 statements of the paper; 0 proved in the file's own model; 2 CONDITIONAL (Theorem 1 on `hall`; a counting reading of Theorem 2 on `LabelInState`); Theorem 3 is a tautology; WRONG MODEL (non-anonymous nodes) and WRONG ALGORITHM (Algorithm 1 ignores the entry port). **22 Oct 2026:** Theorem 2 (`⌈log₂ k⌉ ≤ M` bits) and the `Ω(D)` bound of §3.1 are PROVED in the faithful model `MobilityMatters/Papers/DispersionModel.lean` (`theorem2`, `omegaD`), non-vacuous (`theorem2_tight`, `dist_path_end`); survey obligations not yet re-discharged |
| `Blin2010Exclusive` | Blin et al., DISC 2010, LNCS 6343, pp. 312–327, 2010 | `MobilityMatters/Papers/Blin2010Exclusive.lean` | 18 statements of the paper; 5 proved, 2 of them in part (Observation 1, n ≥ 2; Lemma 12, one robot; Corollary 1, odd n only; Theorem 1 for n = 3 (any start), n = 4 and n = 5 (one adversarial start each)); Theorem 1 for n = 6–9 and Corollary 1 for even n NOT STATED; Lemmas 1–11, 13, 14 NOT STATED (chains, protocols, k ≥ 4); model faithful for k ≤ 3 (exclusivity is now a property of the protocol, fair SSYNC/CORDA executions); the old file did not compile and listed 5 PROVED lemmas that did not exist; 3 unverified "paper errors" withdrawn |
| `Bouchard2016Byzantine` | Bouchard et al., Distributed Computing 29, 2016 | `MobilityMatters/Papers/Bouchard2016Byzantine.lean` | 8 statements of the paper; 1 proved (Theorem 3.2 for 2 ≤ k ≤ f, = the only-if of Theorem 3.1 for k ≥ 2), on the faithful model `GatheringModel` (22 Oct 2026); the rest NOT STATED |
| `Bouchard2022Polynomial` | Bouchard et al., Distributed Computing 35(3), 2022 | `MobilityMatters/Papers/Bouchard2022Polynomial.lean` | 1 statement of the paper; 0 proved; NOT STATED (placeholder removed); team size corrected to 5f²+6f+2 |
| `Bouchard2023Chatter` | Bouchard et al., SIAM J. Comput. 52(2), 2023 | `MobilityMatters/Papers/Bouchard2023Chatter.lean` | 4 statements of the paper; 0 proved; NOT STATED (placeholders removed); the silent perception is defined but unused |
| `Budach1978Labyrinths` | Budach, Math. Nachr. 86, 1978 (not read) | `MobilityMatters/Papers/Budach1978Labyrinths.lean` | 1 statement of the paper; 0 proved; NOT STATED; WRONG MODEL (edge direction, missing directions, no finiteness) |
| `Das2021MemoryOptimal` | Das et al., arXiv:2008.00701, 2020 | `MobilityMatters/Papers/Das2021MemoryOptimal.lean` | 7 statements of the paper; 0 of the paper's own statements proved; the "lower bound" is plain cardinality; WRONG MODEL (the coin is never flipped). **22 Oct 2026:** the cited Ω(log k) bits and Ω(D) time of Augustine–Moses and the anonymous impossibility of the abstract are PROVED in `MobilityMatters/Papers/DispersionModel.lean` (`theorem2`, `omegaD`, `anonymous_impossible`); the quoted Ω(log ∆) is not |
| `Devismes2026Homonymous` | Devismes et al., STOC 2026 | `MobilityMatters/Papers/Devismes2026Homonymous.lean` | 3 statements of the paper; 0 proved; NOT STATED (placeholders removed, including `Gatherable := True`); WRONG MODEL for homonyms (label leak) |
| `Dieudonne2014Mischief` | Dieudonné et al., ACM TALG 11(1), 2014 | `MobilityMatters/Papers/Dieudonne2014Mischief.lean` | 10 statements of the paper; 1 theorem proved (Theorem 4.7, for f ≥ 2: the f = 1 case is outside the paper's proof) plus the speed fact; on the faithful model `GatheringModel` (22 Oct 2026); the mis-stated statements removed; Theorems 3.6, 3.10, 3.11, 4.4-4.6 NOT STATED |
| `Dieudonne2016Anonymous` | Dieudonné et al., Algorithmica 74(2):908–946 (SODA 2013), 2016 | `MobilityMatters/Papers/Dieudonne2016Anonymous.lean` | 9 statements of the paper; 4 proved, unconditionally, on the faithful model `GatheringModel` (22 Oct 2026): Lemma 3.1 first case, Lemma 3.1 second case (the homolog induction, formerly the hypothesis `hhom`), Lemma 3.1, Theorem 3.1 only-if; Theorem 3.1 if-part and Theorem 4.1 NOT STATED |
| `Diks2004Tree` | Diks et al., SODA 2002, pp. 588–597, 2002 | `MobilityMatters/Papers/Diks2004Tree.lean` | 10 statements of the paper; 1 proved (Theorem 4.1); Proposition 2.2 partial (state count); Proposition 2.1 PROVED (VACUOUS), renamed `proposition2_1_vacuous` |
| `Disser2020General` | Disser et al., arXiv:1610.01753 | `MobilityMatters/Papers/Disser2020General.lean` | 7 statements of the paper; 0 proved; the survey's transfer is proved only in its pigeonhole step; the model is not the paper's |
| `Flocchini2008Deployment` | Flocchini et al., Theoretical Computer Science 402(1):67–80 (ALGOSENSORS 2006), 2008 | `MobilityMatters/Papers/Flocchini2008Deployment.lean` | 21 statements of the paper; 1 proved (Theorem 1, for oblivious sensors and every even n = 2m ≥ 2: `theorem1`, `theorem1_not_solves`, fair SSYNC executions with distinct starts); Claim 1 proved in the form the proof uses; Theorem 1 for sensors with persistent memory NOT STATED (gap: the paper's proof covers oblivious sensors only); Theorems 2–5, Lemmas 1–15 and the two protocols NOT STATED; model fixed (inactive sensors no longer move); the old file did not compile and most of its PROVED names did not exist; "Theorem 1 false for n = 2 / odd n" withdrawn; Lemma 6 typo (d·\|W_k\|+1 vs d·(\|W_k\|+1)) noted |
| `Flocchini2008Hypercubes` | Flocchini et al., Networks 52(3):167–178 (IPDPS 2005), 2008 | `MobilityMatters/Papers/Flocchini2008Hypercubes.lean` | 20 statements of the paper; 6 proved (Property 1, all three parts; Lemma 1; Property 2; Property 3; the §2 shape of the broadcast tree; Property 4 for i ≥ 3); Property 4 FALSE at i = 2 as stated (`property4_fails`: x = 0…011 ∈ C₂, its only small neighbour in C₂ is 0…010, whose only small neighbour is in C₀; checked against p. 173 twice; Property 4 is quoted from [13], effect on Theorem 7 not examined); 1 CONDITIONAL (Theorem 2, no re-contamination, on `VacatedSafe` = Lemma 2); Lemma 3 PARTIAL (the count); Theorem 1 and every Algorithm Clean result NOT STATED; contamination model rewritten as a dynamics (the old fixpoint `clean_rule` and the circular `theorem2` removed); the old file did not compile |
| `Fraigniaud2013Delays` | Fraigniaud et al., ACM Transactions on Algorithms 9(2), article 17 (DISC 2008), 2013 | `MobilityMatters/Papers/Fraigniaud2013Delays.lean` | 17 statements of the paper; 1 proved (Fact 1.1, only-if direction, any connected port-labelled graph, non-vacuity witnessed on the line); Lemma 4.4 (Parity Lemma) proved on the line only (the case Theorem 4.2 uses); 1 CONDITIONAL (Lemma 4.5 on `hsame`, equal idle counts, from the construction of Theorem 4.2); Theorems 3.1, 4.1, 4.2, 4.3, Fact 2.1, Claims 4.1–4.4, Lemmas 4.1–4.3, 4.6–4.8 NOT STATED; model fixed (π applied after the action, as in §2.1); delay θ not modelled; the old file did not compile and 11 cited names did not exist; remark kept: the Theorem 3.1 construction needs d even (easy repair noted), two other "errors" withdrawn |
| `Kshemkalyani2019Efficient` | Kshemkalyani and Ali, arXiv:1805.12242, 2018 | `MobilityMatters/Papers/Kshemkalyani2019Efficient.lean` | 4 statements of the paper; 1 proved (Theorem 2.1); **22 Oct 2026:** Theorem 2.1 also PROVED in the faithful model `MobilityMatters/Papers/DispersionModel.lean` (local communication, port labelling; `theorem2_1`, tight by `theorem2_1_tight`) |
| `Kshemkalyani2019Fast` | Kshemkalyani et al., arXiv:1812.05352, 2019 | `MobilityMatters/Papers/Kshemkalyani2019Fast.lean` | 6 statements of the paper; 1 proved (the Ω(k) time bound, cited from [Kshemkalyani2019Efficient]); the Ω(log k) memory row is a pigeonhole fact (CONDITIONAL: `IdInState`), not the paper's bound. **22 Oct 2026:** the cited Ω(log k) bits, Ω(k) and Ω(D) time are PROVED in the faithful model `MobilityMatters/Papers/DispersionModel.lean` (`theorem2`, `theorem2_1`, `omegaD`); the `log ∆` part of Ω(log(max(k, ∆))) is not |
| `Kshemkalyani2021NearOptimal` | Kshemkalyani et al., arXiv:2009.08560, 2021 | `MobilityMatters/Papers/Kshemkalyani2021NearOptimal.lean` | 3 statements of the paper; 0 proved; the memory "lower bound" is a cardinality fact |
| `Molla2023Fast` | Molla et al., IPDPS 2023 | `MobilityMatters/Papers/Molla2023Fast.lean` | 4 statements of the paper; 0 proved; NOT STATED (placeholders removed); model NOT FAITHFUL |
| `Ooshita2022Ring` | Ooshita et al., Information and Computation 285:104702 (SSS 2018, LNCS, pp. 301–316), 2022 | `MobilityMatters/Papers/Ooshita2022Ring.lean` | 16 statements of the paper; 6 proved: Lemma 4 (`lemma4`, the paper's territories, FSYNC hence SSYNC), Lemma 5 (`lemma5`, n ≥ 6), Lemma 6 (`lemma6`, n ≥ 6, well-defined algorithms = the model), Theorem 3 (`theorem3`, n ≥ 3), Theorem 8 (`theorem8`, any colours, initial pattern fixed on the line, all large n; non-vacuous by `theorem8_nonvacuous`), Theorem 12 (`theorem12`, SSYNC, n ≥ 6, every start, any colours; non-vacuous by `theorem12_nonvacuous`); 2 PARTIAL: Theorem 9 (`theorem9`, from GWW, n ≥ 4), Theorem 13 (`theorem13_ssync`, SSYNC only, from WWG, n ≥ 4); Theorem 7 FALSE AS STATED (`theorem7_fails`: the tower {G,W} is solvable, Algorithm 1 never moves there; arXiv v1 checked twice); Lemma 10, Theorems 11, 14, 15, 16, 18, Lemma 17 NOT STATED; ASYNC model not formalised; the vacuous `confinement_lemma_vacuous` removed |
| `Shintaku2020Knowledge` | Shintaku et al., arXiv:2008.09379, 2020 | `MobilityMatters/Papers/Shintaku2020Knowledge.lean` | 8 statements of the paper; 0 proved; Lemma 1 partial (the arithmetic step only) |
| `TaShma2014Deterministic` | Ta-Shma and Zwick, ACM TALG 10(3), 2014 | `MobilityMatters/Papers/TaShma2014Deterministic.lean` | 6 statements of the paper; 0 proved; NOT STATED (placeholders removed); UXS/UTS/SUXS not formalised |
| `Xin2007Faster` | Xin et al., ISAAC 2007, pp. 549–560, 2007 | `MobilityMatters/Papers/Xin2007Faster.lean` | 20 statements of the paper; 5 proved, none a numbered lemma or theorem (§3.1.1 backtracking `retrace_ends`; §3.1.1 0τ⁻¹ is a UES `inv_isUES`; p. 10 an SUES finds the treasure within p(n) steps of activation `sues_finds_treasure`; two proof steps of Theorems 2 and 3: `build_isUES`, `windows_are_SUES`); Theorems 1–4, Lemmas 1–5, Remarks 1–2 NOT STATED (the construction of S_n is ambiguous: its rule for r_i, the symmetry r_i = r_{n−i} and the prefix requirement conflict, checked by hand twice); model fixed (connected graphs, exact size in Definition 2, entry edges); 3 "paper errors" withdrawn (pdftotext artefacts / misreading); the old table cited 5 names that did not exist |

## How to keep this file up to date

When a paper file lands, or when a family is re-discharged, the row of the paper is
updated here and the row of the obligation in `verify/survey/<family>.md` is updated
there.  The two files agree by construction: the **status** of an obligation is the
one written in `verify/survey/<family>.md`, and the **proved** column of a paper is the
number of its obligations whose status is `PROVED` (or `PROVED (CONDITIONAL: ...)`).

