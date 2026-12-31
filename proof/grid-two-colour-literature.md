# Literature check: two robots, two colours, terminating grid exploration (FSYNC, φ = 1, chirality, fixed corner start)

Written 10 Nov 2026.
Reports checked: `proof/grid-two-colour-fixed-start.md`, `proof/grid-two-colour-chirality-lower.md`.

## 1. Our statement and model

**Statement (T).** Two robots, lights with two colours, FSYNC, visibility φ = 1, common chirality
(the robots agree on clockwise; no common North; self-inconsistent frames, i.e. the scheduler
picks the rotation when the view is rotationally symmetric), no knowledge of the size. A robot
sees its own colour, the multiset of colours on its own node and on each of its four neighbours,
and walls. Towers (two robots on one node) are allowed and are seen as multisets. On **every**
grid with `m ≥ 2` rows and `n ≥ 3` columns, or `m ≥ 3` and `n = 2`, the algorithm starts from
the **same** formation `S* = ⟨(0,0), colour 0; (0,1), colour 1⟩` (one robot on the north-west
corner, the other on its east neighbour, no tower), every execution visits every node and
reaches, after Θ(n(m+n)) rounds, a configuration in which no robot is enabled (terminating
exploration). Towers occur during the run (the epilogue meets in a tower). Proved on paper in
`proof/grid-two-colour-fixed-start.md` §4 and in Lean (commit 543e98dd, 10 Nov 2026); this
report checks only its novelty and its relation to the literature, not its proof.

Points that matter for comparing with the literature (checked in
`proof/grid-two-colour-fixed-start.md` §4.1):
* the rule of 26 views never moves a robot into a wall, and its "stay, keep the colour" entries
  are exactly the views with no rule; so "the configuration is eventually constant" of our Lean
  model coincides with "a suffix in which no robot is enabled" of [Nagahama2022Grid], Def. 1;
* the only rotationally symmetric views (alone, or in a tower, on an open node) have the action
  "stay", so the algorithm is *well-defined* in the sense of [Bramas2023Chirality] §2.5, and the
  scheduler's choice of frame never matters;
* the start is the formation of Algorithm 3 of [Nagahama2022Grid] (§4.2.5), with two colours
  instead of three. So (T) is stated **in the model of [Nagahama2022Grid] exactly**, on the grids
  of that paper (`m ≥ 2, n ≥ 3`) and more (`m ≥ 3, n = 2`).

## 2. Paper-by-paper entries

### 2.1 [Nagahama2022Grid] Nagahama, Ooshita, Inoue, *Terminating grid exploration with myopic luminous robots*, IJNC 12(1):73–102, January 2022 (preliminary version APDCM 2021, IPDPS workshops; arXiv 2102.06006). Local copy read in full for §1–§3, §4.1, §4.2.5, §4.2.7, §5.

* **Model.** Finite `m × n` grids; robots identical, luminous, myopic (φ ∈ {1, 2}), oblivious
  apart from the light; FSYNC, SSYNC or ASYNC; with or without common chirality; robots do not
  know `m` or `n` (§2.1). A configuration is `{(v_ij, M_ij)}` with `M_ij` the **multiset** of
  colours on `v_ij` (§2.2.1): **towers are allowed and visible**. The view for φ = 1 with
  chirality is one of four rotated 6-tuples `(c_r, M_N, M_W, M_self, M_E, M_S)`; "if several views
  of r match some guard … one combination … is selected by the scheduler" (§2.2.3).
  §2.3: "We simply say an algorithm A solves problem P if there exists an initial configuration
  C0 such that A solves P from C0." Definition 1: every node visited, and a suffix with no robot
  enabled.
* **Starts used.** §1.2: "Every proposed algorithm starts from a designated initial configuration
  such that all robots form a designated formation on one of four corners." Algorithm 3 (§4.2.5,
  FSYNC, φ = 1, ℓ = 3, chirality, k = 2): "Initial configuration {(v0,0, {G}), (v0,1, {W})}";
  it terminates in a tower ("the configuration becomes {(v_{m−1,n−1}, {G, W})}. At this
  configuration, no robots are enabled"). Algorithm 5 (§4.2.7, ℓ = 2, chirality, k = 3):
  "{(v0,0, {G}), (v0,1, {G}), (v1,0, {W})}". Grids `m ≥ 2, n ≥ 3`.
* **Results.** Table 1. For FSYNC, φ = 1, chirality: ℓ = 3 → lower bound 2 [5], upper bound
  2∗ (§4.2.5); ℓ = 2 → lower bound **3 [5]**, upper bound 3∗ (§4.2.7). (∗ = optimal *in the
  number of robots* for the given ℓ, caption of Table 1.) Theorem 1 (§3): two robots cannot do
  terminating exploration in SSYNC/ASYNC with φ = 1, any colours, with or without chirality.
* **Justification of the row ℓ = 2.** §1.2: "Other lower bounds in Table 1 are given by Bramas
  et al. [5]. They are originally given as impossibility results for the perpetual exploration,
  however they still hold for the terminating exploration. This is because Bramas et al. prove
  that, if the number of robots is smaller in each assumption, robots cannot visit some nodes."
  Reference [5] is the **ICDCN 2021** version (pp. 76–85). No proof is given in the paper.
* **Conclusion (§5)**: "it is interesting to close the gap between the lower and upper bounds of
  the number of required robots. Another interesting problem is to allow more general initial
  configurations".
* **Bearing on (T).** **Contradicted claim (not a contradicted theorem).** The entry "lower bound
  3 robots for ℓ = 2, FSYNC, φ = 1, chirality" asserts, in a model with towers and in the corner
  start setting, that two robots with two colours cannot explore and stop. (T) is an algorithm
  in exactly that model (same view, same start shape, same grids, same termination), so (T)
  refutes that entry. The entry has no proof of its own: it is a transfer of [5]'s perpetual,
  tower-free bound, and the transfer fails on two hypotheses (see 2.2). Theorem 1 (SSYNC) is not
  affected: (T) is FSYNC. The entry ℓ = 3, k = 2 (Algorithm 3) is an upper bound and is implied
  to be non-optimal in colours by (T); Table 1 itself does not claim colour-optimality — the
  colour-optimality reading "three colours for two robots" is the survey's, obtained by
  combining the two rows.

### 2.2 [Bramas2023Chirality] Bramas, Lafourcade, Devismes, *Optimal exclusive perpetual grid exploration by luminous myopic opaque robots with common chirality*, TCS 977:114162, 2023 (HAL hal-04206069; conference version ICDCN 2021, pp. 76–85). Local copy (HAL author version) read for §1–§3, §6, §7.

* **Model.** Finite grids with `L ≥ n` lines and `C ≥ n` columns for `n` robots (§2); FSYNC;
  φ ≥ 1; opaque robots; common chirality, no common North, self-inconsistent (the local view is
  an arbitrary rotation of the globally oriented view, chosen anew each round; §2.2).
  **§2: "We forbid any two robots to occupy the same node simultaneously."** A configuration is
  a *set* of pairs (node, colour) (§2.1). Exclusiveness proper (no swap along an edge) is assumed
  for the algorithms but "to be as general as possible, we do not make this additional
  assumption in our impossibility results" (§2). §1.2: "Notice that all these bounds hold even
  if exclusiveness is not required" — this refers to swaps only; **towers are forbidden by the
  model in every result of the paper.** `Init` maps each grid to a non-empty set of starts
  (§2.3, footnote 2); the paper's algorithms use locally defined sets (§2.7).
* **Problem.** Perpetual Finite Grid Exploration (PFGE, §2.4): every node visited infinitely
  often, from every start of `Init(G)`, on every grid with at least `n` lines and columns.
* **Theorem 3** (§3): "The PFGE problem is not solvable with two robots, two colors, and
  visibility range one." The proof uses Lemma 1 (any configuration reached by a PFGE algorithm
  may be added to `Init`; true *because* the exploration is perpetual, §2.4: "by definition, any
  configuration reached during an execution of a PFGE algorithm can be added as a possible
  initial configuration without compromising its correctness") and Lemma 3 to start the two
  robots adjacent in the centre of a ≥ 10 × 10 grid; it then argues that the pair travels in a
  straight line and, at a wall, either (1) stays in a subgrid of constant size `S`, (2) leaves
  the wall after a bounded time, or (3) follows the wall to a corner — and concludes that some
  far node is never visited. (Our earlier report, `proof/grid-two-colour-chirality-lower.md` §2,
  notes that the trichotomy omits the case where the two robots separate on the wall and meet
  again at a size-dependent place; that is what (T) does.)
* **§6.1** (terminating): Vone32 plus a corner counter in the follower's colour: two robots,
  **seven** colours (L, R and F0..F4), φ = 1, FSYNC, terminating. §6.2: oblivious, φ = 2,
  one robot more. No lower bound for terminating exploration is stated.
* **§7.3**: "The optimality for the terminating variants needs to be investigated."
* **Bearing on (T).** **Neither implies nor contradicts (T).** Theorem 3 differs from (T) in two
  hypotheses, each of which alone blocks an implication: (i) it is about **perpetual**
  exploration (its Lemma 1 is false for terminating exploration from a corner start: a reached
  configuration need not lead to a run that visits what was visited before), and (ii) its model
  **forbids towers**, while (T) uses a tower. So even if Theorem 3 were correct, (T) would not
  contradict it. (Separately, the statement of Theorem 3 itself is refuted in our perpetual
  model by `GeneratedGridPerpetualRefute.not_lb_colours_chirality`; whether that refutation is
  tower-free and exclusive is a matter for that report, not this one.) The paper's own
  terminating algorithm (§6.1) uses seven colours, not two.

### 2.3 [Rauch2021Chirality] Rauch, Bramas, Devismes, Lafourcade, Lamani, *Optimal exclusive perpetual grid exploration by luminous myopic robots without common chirality*, NETYS 2021 (LNCS). Local copy read (§1, §2, §3, §6).

* **Model.** FSYNC, finite grids, myopic luminous robots, **no** common chirality, exclusive
  ("We forbid any two robots to occupy the same node simultaneously", §2), perpetual (PFGE).
* **Results.** Theorem 1: PFGE not solvable with two robots, φ = 1, any finite number of colours
  (stated in §6: "if robots have only a visibility range one, then the problem is not solvable
  with two robots, regardless of the number of colors"). Vone33: three robots, three colours,
  φ = 1. Vtwo51: five oblivious robots, φ = 2. §1 recalls [Bramas2023Chirality]: "two robots
  with three colors and a common chirality are necessary and sufficient … under visibility range
  one".
* **Bearing on (T).** Irrelevant to the chirality setting (its adversary uses reflections, which
  common chirality removes), and perpetual and tower-free besides. It repeats the claim "two
  robots with three colours … are necessary" for chirality, citing [Bramas2023Chirality]; that is
  a perpetual, tower-free claim and does not contradict (T).

### 2.4 [Bramas2026AsyncGrid] Bramas, Devismes, Durand, Lafourcade, Lamani, *Optimal asynchronous perpetual grid exploration*, SSS 2024, pp. 89–105 (HAL hal-04620468). Local copy read (§1, Table 1, §3).

* **Model.** **ASYNC**, finite grids, exclusive (no two robots on a node, no swap), perpetual,
  with or without chirality.
* **Results.** Theorem 2: PGE not solvable in ASYNC with visibility one, whatever the number of
  robots and colours (with chirality). Theorem 3: three oblivious robots, φ = 2, impossible.
  Algorithms for φ = 2.
* **Relevant remark** (§1, on [Nagahama2022Grid]): "Asynchronous myopic robots have been
  considered in the context of the terminating exploration problem on finite grids [16] assuming
  robots can start from distinct positions but allowing them to occupy the same location
  simultaneously during the execution (i.e., they are not exclusive). Now, in such a setting,
  storing at a given instant several robots at the same location can be used to remember some
  past actions and so may help solve the problem using fewer colors, a smaller number of
  robots, and/or a smaller visibility range." This is the authors of Theorem 3 themselves saying
  that tower-free lower bounds need not transfer to the model of [Nagahama2022Grid].
* **Bearing on (T).** Irrelevant (ASYNC, perpetual, exclusive). It supports the point that the
  transfer in [Nagahama2022Grid] §1.2 is not automatic.

### 2.5 [Darwich2023Torus] Darwich, Ulucan, Bramas, Lamani, Durand, Lafourcade, *Perpetual torus exploration by myopic luminous robots*, SSS 2022 / TCS 2023. Local copy read (§1, §2, Theorems 1–2).

* **Model.** FSYNC, tori (no walls), exclusive, perpetual, no chirality / self-inconsistent.
* **Results.** Two robots impossible; three oblivious robots impossible; three robots, two
  colours (A1) and three colours (A2); four and five oblivious robots.
* **Bearing on (T).** Irrelevant: a torus has no walls, and (T) uses the walls essentially (the
  robots split on a wall and meet again at a size-dependent place).

### 2.6 Bramas, Devismes, Lafourcade: infinite-grid papers — [Bramas2021Infinite] *Infinite grid exploration by disoriented robots* (NETYS 2020, pp. 129–145), [Bramas2020Poleless] *Finding water on Poleless using melomaniac myopic chameleon robots* (FUN 2020). Local copies grepped (§1, §2, impossibility statements).

* **Model.** Infinite grid, FSYNC, exclusive, opaque, myopic luminous; "exploration" = every node
  eventually visited (neither terminating nor perpetual).
* **Results.** Two robots cannot explore the infinite grid, even with a common North (Theorem 1
  of [Bramas2021Infinite]); five (with chirality) / six (without) robots necessary and
  sufficient with φ = 1 and O(1) colours.
* **Bearing on (T).** Irrelevant: no walls. (Every finite-grid algorithm with two robots,
  including (T), relies on walls.)

### 2.7 [Bramas2022Beedroids] *Beedroids* (FUN 2022) and [Bramas2026Grey] *77 Shades of Grey* (FUN 2026), local copies read (abstracts, §1, model).

* Perpetual exploration of **3D grids** (cuboids), FSYNC, exclusive ("We forbid any two
  beedroids / Batdroids to occupy the same node simultaneously"); Beedroids with chirality,
  Batdroids without (three robots, 77 shades of grey at φ = 1, or four colours at φ = 2).
  Terminating exploration is mentioned only in related work. **Irrelevant.**

### 2.8 [Bramas2026AsyncGrid-TCS] Bramas, Devismes, Durand, Lafourcade, Lamani, *Optimal asynchronous perpetual finite grid exploration*, TCS 1082 (2026) 116072 (journal version of 2.4). Fetched from the authors' page (sancy.iut.uca.fr/~durand/docs/TCS26.pdf), text extracted and grepped.

* Same model as 2.4 (ASYNC, exclusive, perpetual). Its §1 repeats the remark on
  [Nagahama2022Grid] verbatim ("storing at a given instant several robots at the same location
  can be used to remember some past actions and so may help solve the problem using fewer
  colors, a smaller number of robots, and/or a smaller visibility range") and states for
  [Bramas2023Chirality] only that "two (resp. three) synchronous robots with three colors (resp.
  one color) are sufficient … when robots have visibility one and share a common chirality".
* **Bearing on (T).** Irrelevant (ASYNC, perpetual, exclusive); no correction of either paper.

### 2.9 [Dam2025] Bramas, Lafourcade, Devismes, *Infinite grid exploration with synchronous myopic robots without chirality*, Discrete Applied Mathematics 2025 (journal version of [Bramas2021Infinite]). Fetched from perso.limos.fr, text grepped.

* Infinite grid, FSYNC, exclusive, no chirality: impossible for oblivious robots with φ = 1;
  eight oblivious robots with φ = 2; six robots with two colours, five with twelve colours, φ = 1.
* **Bearing on (T).** Irrelevant (infinite grid, no walls, exclusive).

### 2.10 [Darwich2023Torus-TCS] journal version of 2.5 (fetched, text grepped).

* Conclusion: "three robots endowed with two colors are necessary and sufficient … visibility
  one" (torus, chirality, perpetual); "it would be interesting to see how the proposed solutions
  could be adapted to solve the terminating exploration problem." **Irrelevant** (no walls).

### 2.11 Das, Goswami, Mondal, Sau, *Rectangle enclosed triangular grid exploration with myopic luminous robots*, ICDCN 2025 (5 pages, DOI 10.1145/3700838.3700841). Fetched from an author's page, text grepped.

* Triangular grids enclosed in a rectangle (RETG), FSYNC, **perpetual**. Two robots, no
  chirality, φ = 1, three colours; two robots, chirality, φ = 2, two colours. Its §1 summarises
  the square grid as "With chirality agreement the best-known algorithm to explore a rectangular
  grid perpetually requires two luminous robots having two colors and visibility φ = 2".
* **Bearing on (T).** Irrelevant (other grid, perpetual).

### 2.12 Gilles, *Exploration of triangular grids by a swarm of synchronous luminous robots with common chirality*, master's report (ISIMA, supervisor A. Durand), 24 March 2026. Fetched from the author's page, text grepped.

* Exclusive perpetual exploration of triangle-shaped triangular grids: two robots, chirality, two
  colours, φ = 1. Its Table 1 (rectangular grids, chirality) lists "1 | 2 | 2 | Impossible [7]"
  with [7] = [Bramas2023Chirality], i.e. it restates Theorem 3 (perpetual, exclusive).
* **Bearing on (T).** No contradiction: the restated impossibility is perpetual and exclusive.
  It is the most recent (2026) statement that two robots with two colours and φ = 1 cannot
  explore a square grid with chirality; it does not mention terminating exploration with towers.

### 2.13 Other forward citations found (Semantic Scholar, 10 Nov 2026), checked by title/abstract

Citing [Nagahama2022Grid] (arXiv record, 5 entries): 2.8, 2.4, Altisen–Durand–Lafourcade–Nahnah
(ICDCS 2026, below), Sardar–Das–Mukhopadhyaya *Techniques to break symmetry and periodicity in
grids with asynchronous robots* (SN Computer Science 2025; ASYNC, other tasks), Kamei–Tixeuil
*An asynchronous maximum independent set algorithm by myopic luminous robots on grids* (venue
not verified; other task). Citing the ICDCN 2021 version of [Bramas2023Chirality] (14
entries): the above, Ooshita et al. (OPODIS 2024; CANDARW 2025, crash-tolerant **ring**
exploration), Feletti–Pattanayak–Sharma (JPDC 2026, uniform circle formation), Otaka–Frei–Wada
(TCS 2026, gathering), [Rauch2021Chirality], [Darwich2023Torus], [Bramas2022Beedroids],
[Bramas2026Grey], [Dam2025], Das et al. 2025. None is about terminating exploration of square
grids by two robots.

* **Altisen, Durand, Lafourcade, Nahnah, *Synthesizing algorithms to avoid an obstacle with a
  swarm of robots*, ICDCS 2026, pp. 556–566.** Fetched from the authors' page
  (sancy.iut.uca.fr/~durand/docs/ICDCS26.pdf), text extracted. Model: FSYNC, common chirality,
  myopic luminous, **perpetual** exploration of a finite grid **with an obstacle**, exclusive
  ("two robots cannot be collocated on the same node"). It extends Vone32 and Vtwo22 of
  [Bramas2023Chirality] and says (§III): "it is not solvable with two robots, two colors, and
  visibility range one. These impossibility results were first demonstrated in [9] with no
  obstacle; We extended them adding an obstacle, see our technical report [11]". Its related
  work cites [Nagahama2022Grid] only as "Several studies investigate the terminating exploration
  [12], [13]". **No contradiction**: the restated impossibility is perpetual and exclusive. (The
  technical report [11] was not accessed.)

### 2.14 ICDCN 2021 version of [Bramas2023Chirality]: *Optimal exclusive perpetual grid exploration by luminous myopic opaque robots with common chirality*, ICDCN 2021, pp. 76–85 (DOI 10.1145/3427796.3427834). Fetched from perso.limos.fr (BDL21.pdf), text extracted. This is the version cited as [5] in [Nagahama2022Grid].

* Same model: "We forbid any two robots to occupy the same node simultaneously"; PFGE.
* The theorem is numbered **Theorem 3.5** there: "The PFGE problem is not solvable with two
  robots, two colors and visibility range one." The proof is the same text as Theorem 3 of the
  TCS version (Lemmas 3.1 and 3.3 move the pair to the centre; the same trichotomy at the wall).
* The terminating paragraph ("From perpetual to terminating exploration") duplicates the
  follower's state four times: two robots, **six** colours (the TCS version, §6.1, uses five
  follower colours, i.e. seven in all). This is the "two robots with φ = 1 and six colors" of
  [Nagahama2022Grid] §1.1.
* **Bearing on (T).** As for 2.2: perpetual and tower-free, so no implication either way.

## 3. Summary table

| paper | model | result | bearing on (T) |
|---|---|---|---|
| [Nagahama2022Grid] IJNC 2022 (APDCM 2021, arXiv 2102.06006, one version only) | FSYNC/SSYNC/ASYNC, φ ∈ {1,2}, chirality or not, **towers allowed and seen as multisets**, designated corner start, **terminating**, size unknown, `m ≥ 2, n ≥ 3` | Table 1: FSYNC, φ = 1, chirality, ℓ = 2 → **lower bound 3 robots [5]**; ℓ = 3 → 2 robots (Alg. 3, corner start `{(v00,{G}),(v01,{W})}`). Theorem 1: 2 robots impossible in SSYNC/ASYNC, φ = 1 | **(T) contradicts the claimed lower bound of the row ℓ = 2**, which is stated in exactly our model. The bound is not proved in the paper; it is a one-sentence transfer of [5] (§1.2). No hypothesis of the row differs from (T). Theorem 1 not affected (SSYNC) |
| [Bramas2023Chirality] TCS 2023, Theorem 3 (= ICDCN 2021, Theorem 3.5) | FSYNC, φ = 1, chirality, self-inconsistent, opaque, **no two robots on a node** (§2), swaps allowed in lower bounds, `Init` any function of the grid, **perpetual** | Two robots, two colours: PFGE impossible. §6.1 / ICDCN: terminating with two robots and 7 / 6 colours. §7.3: "The optimality for the terminating variants needs to be investigated." | **No implication.** Differs in two hypotheses: perpetual (its Lemma 1 needs it) and no towers. Even a correct Theorem 3 says nothing about (T). (Its proof has a gap; see `proof/grid-two-colour-chirality-lower.md` §2 and `proof/grid-perpetual-chirality-theorem3-plan.md`.) |
| [Rauch2021Chirality] NETYS 2021 | FSYNC, **no** chirality, exclusive, perpetual | 2 robots impossible for any colours (φ = 1); 3 robots / 3 colours | irrelevant (no chirality; perpetual, exclusive) |
| [Bramas2026AsyncGrid] SSS 2024; TCS 1082 (2026) | **ASYNC**, exclusive, perpetual | φ = 1 impossible for any team | irrelevant; its §1 notes that towers "may help solve the problem using fewer colors" in the model of [Nagahama2022Grid] |
| [Darwich2023Torus] SSS 2022 / TCS | torus, FSYNC, exclusive, perpetual | 3 robots 2 colours (chirality) | irrelevant (no walls) |
| [Bramas2021Infinite], [Bramas2020Poleless], [Dam2025] DAM 2025 | infinite grid, FSYNC, exclusive | 5–8 robots | irrelevant (no walls) |
| [Bramas2022Beedroids], [Bramas2026Grey] | 3D grids, FSYNC, exclusive, perpetual | 3 robots | irrelevant |
| Das, Goswami, Mondal, Sau, ICDCN 2025 | triangular grids in a rectangle, FSYNC, perpetual | 2 robots: 3 colours φ = 1 (no chirality); 2 colours φ = 2 (chirality) | irrelevant |
| Gilles, master's report, March 2026 | triangle-shaped triangular grids, FSYNC, exclusive, perpetual, chirality | 2 robots, 2 colours, φ = 1; restates "1, 2, 2: Impossible" for square grids | no contradiction (perpetual, exclusive) |
| Altisen, Durand, Lafourcade, Nahnah, ICDCS 2026 | finite grid with an obstacle, FSYNC, chirality, exclusive, perpetual | synthesis of extensions of Vone32/Vtwo22; restates and extends Theorem 3 to obstacles (tech. report) | no contradiction (perpetual, exclusive) |
| Sardar–Das–Mukhopadhyaya (SN CS 2025); Kamei–Tixeuil (MIS on grids); Ooshita et al. (OPODIS 2024, CANDARW 2025, rings); Feletti–Pattanayak–Sharma (JPDC 2026); Otaka–Frei–Wada (TCS 2026) | other tasks or rings | — | irrelevant (checked by title/abstract only) |

## 4. Verdict

**(T) is new, and it contradicts a published claim, but no published theorem.** Confidence:
about **90%** that no paper up to November 2026 gives a two-robot, two-colour terminating grid
exploration algorithm in this setting (or any FSYNC, φ = 1, chirality setting with two robots
and fewer than three colours); about **95%** that no proved theorem in the literature
contradicts (T).

* **Not known.** The only published two-robot terminating algorithms for FSYNC, φ = 1, chirality
  use three colours ([Nagahama2022Grid] Algorithm 3), six colours ([Bramas2023Chirality],
  ICDCN version) or seven colours (TCS version, §6.1). No forward citation of either paper
  (Semantic Scholar lists, web searches, the authors' own pages through 2026) gives fewer.
* **Does not follow easily.** No derivation from the known algorithms is available: with two
  colours and chirality, a travelling pair has only one formation up to rotation, and a half
  turn of the formation that turns right at the east wall turns left at the west wall; this is
  exactly why Algorithm 3 of [Nagahama2022Grid] spends a third colour on "proceeding west"
  (§4.1: "robots distinguish the east and west directions by their form"). (T) gets around this
  by splitting the pair on the wall and meeting again at a place that depends on the width, and
  by a tower in the epilogue — a mechanism that does not appear in any of the papers above.
* **Contradicts the entry of Table 1 of [Nagahama2022Grid]** (FSYNC, φ = 1, ℓ = 2, chirality:
  "lower bound 3 [5]"), and hence the survey's derived claim "three colours for two robots,
  optimal". The model of that entry *is* the model of (T): towers allowed (§2.2.1 multisets), a
  designated corner formation (§1.2), the same `m ≥ 2, n ≥ 3` grids, size unknown, the same view,
  terminating in the sense of Definition 1. **No hypothesis differs.** But the entry is not a
  theorem of that paper: it is justified only by the sentence of §1.2 ("They are originally given
  as impossibility results for the perpetual exploration, however they still hold for the
  terminating exploration …"). That transfer is unsound on two counts, each sufficient:
  1. the source result is for **tower-free** robots ([Bramas2023Chirality] §2: "We forbid any
     two robots to occupy the same node simultaneously"); the "even if exclusiveness is not
     required" of its §1.2 lifts only the no-swap condition (§2); and its own authors later
     wrote that in the model of [Nagahama2022Grid] towers "may help solve the problem using
     fewer colors" ([Bramas2026AsyncGrid] §1, repeated in the TCS 2026 version);
  2. the source proof starts from a configuration with a robot at the centre, via Lemma 1,
     which holds only because the exploration is **perpetual** (§2.4). From a corner start a
     terminating algorithm need not ever reach such a configuration with the rest of the grid
     still to visit.
  So the contradiction is with an unproved transfer, not with a proof.
* **Does not contradict Theorem 3 of [Bramas2023Chirality]** (perpetual, tower-free), nor its
  restatements (Rauch 2021, Gilles 2026, Altisen et al. 2026), nor Theorem 1 of
  [Nagahama2022Grid] (SSYNC/ASYNC). Implications in the other direction also fail: (T) is
  terminating and uses a tower, so it is not a counterexample to Theorem 3 either. (Our separate
  perpetual work, `proof/grid-perpetual-chirality-theorem3-plan.md`, gives an exclusive,
  tower-free two-colour perpetual run on the 11 × 11 grid, which shows that the proof of
  Theorem 3 is incomplete; the statement of Theorem 3 is open there.)
* **No erratum** to Table 1 of [Nagahama2022Grid] or to Theorem 3 / 3.5 of [Bramas2023Chirality]
  was found: the arXiv record of [Nagahama2022Grid] has one version (11 Feb 2021), with no
  comment; the 2024–2026 papers of the same groups restate the bounds unchanged.

## 5. What could not be accessed

* Google Scholar "cited by" lists (not queried; the web searches and Semantic Scholar replace
  them). DBLP's search API returned a bot-protection page. Semantic Scholar's citation list for
  the TCS DOI of [Bramas2023Chirality] returned 404; the lists for the ICDCN version, the arXiv
  record of [Nagahama2022Grid] and [Rauch2021Chirality] were obtained.
* Publishers' pages (ScienceDirect, J-STAGE, IEEE Xplore) were not checked for errata notices
  attached to the articles; an unindexed erratum cannot be excluded.
* The technical report [11] of Altisen et al. (extension of the impossibilities to obstacles);
  the complementary simulation files of [Bramas2023Chirality]; the APDCM 2021 workshop version
  of [Nagahama2022Grid] (its arXiv twin was used).
* The papers listed only by title in §2.13 (Sardar et al. 2025, Kamei–Tixeuil, Feletti et al.,
  Otaka et al.) were not read; their titles and venues place them on other tasks.
* Theses of the authors' students (e.g. Nagahama's, NAIST) were not found online.

## 6. Closest prior statements, quoted

1. [Nagahama2022Grid], Table 1, row "FSYNC, φ = 1, ℓ = 2, common chirality yes": lower bound
   "3 [5]", upper bound "3∗ § 4.2.7"; row ℓ = 3: lower bound "2 [5]", upper bound "2∗ § 4.2.5".
2. [Nagahama2022Grid], §1.2: "Other lower bounds in Table 1 are given by Bramas et al. [5]. They
   are originally given as impossibility results for the perpetual exploration, however they
   still hold for the terminating exploration. This is because Bramas et al. prove that, if the
   number of robots is smaller in each assumption, robots cannot visit some nodes."
3. [Nagahama2022Grid], §1.1: "this gives three algorithms to achieve the terminating
   exploration of a grid in case of a common chirality: algorithms for two robots with φ = 1 and
   six colors in the FSYNC model, … However algorithms with a fewer number of colors or no
   common chirality are not known yet."
4. [Nagahama2022Grid], §4.2.5, Algorithm 3: "Initial configuration {(v0,0, {G}), (v0,1, {W})}"
   (three colours G, W, B; it stops in the tower `{(v_{m−1,n−1}, {G, W})}`).
5. [Bramas2023Chirality], §3, Theorem 3 (ICDCN 2021: Theorem 3.5): "The PFGE problem is not
   solvable with two robots, two colors, and visibility range one."
6. [Bramas2023Chirality], §1.2: "Notice that all these bounds hold even if exclusiveness is not
   required." — with §2: "We forbid any two robots to occupy the same node simultaneously. …
   Algorithms verifying this property [no swap] are said to be exclusive. However, to be as
   general as possible, we do not make this additional assumption in our impossibility results."
7. [Bramas2023Chirality], §6.1: "we first change the color set Cl by replacing color F by five
   colors F0, F1, F2, F3, and F4" (two robots, terminating, φ = 1); §7.3: "The optimality for the
   terminating variants needs to be investigated."
8. [Bramas2026AsyncGrid] (SSS 2024, §1; TCS 2026, §1): "in such a setting [the one of
   [Nagahama2022Grid]], storing at a given instant several robots at the same location can be
   used to remember some past actions and so may help solve the problem using fewer colors, a
   smaller number of robots, and/or a smaller visibility range."
9. The survey (`MobilityMatters/data/problems/exploration/exploration-luminous.json`, variant
   `grid-fsync-stop-chirality`): colour lower bound "3", ref [Bramas2023Chirality], precondition
   "two robots with two colours and φ = 1 cannot explore perpetually; the proof shows some node is
   never visited (Theorem 3, applied to terminating exploration in [Nagahama2022Grid])"; best
   result "agents 2, colours 3", with "towers allowed (not exclusive)".
