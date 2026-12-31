# Four oblivious robots with visibility 2 explore a torus without chirality

**Question** (survey `exploration-luminous.json`, variant `torus-fsync-perpetual-phi2`):
*"Can four oblivious robots with $\varphi = 2$ explore a torus perpetually without chirality?"*
Darwich et al. (TCS 2023) give five robots (Algorithm $A_4$) and conjecture that five are necessary.

**Answer: yes.** Algorithm **Q4** below, with four oblivious robots and 12 rules, explores every
$C \times R$ torus with $C, R \ge 9$ perpetually, in the model of Darwich et al. (FSYNC,
$\varphi = 2$, opaque robots, no common chirality, self-inconsistent frames, exclusive). The
conjecture is false. With Theorem 2 of the same paper (three oblivious robots cannot do it), **four
robots is optimal** for oblivious robots with $\varphi = 2$, with or without chirality.

Status: a proof for all tori with $C, R \ge 9$. It combines four small local lemmas, each checked
by exhaustive enumeration of every choice of the scheduler on $\mathbb Z^2$, with a hand-written
sweep argument. Independently, an exhaustive model check of the complete rule table on **all 1024
tori with $9 \le C, R \le 40$** finds no failure. Confidence: about 95% (Section 6).

**Corrections applied** (from the referee report `proof/torus-four-oblivious-phi2-review.md`, verdict "correct, with minor fixes"; none affects the theorem):
- **F1.** `lapcover.py` now fails if a lap after an A-type meeting misses a node; before, an
  `or True` made it always print success. Its docstring now says the approach distance is 4. It
  was re-run, and the new output is in `lemma_lapcover.txt` (Section 5).
- **F2.** Lemma 3 now says the coordinates differ by at most 4 along the track and 5 across it.
  The exit-to-approach claim now keeps its two frames apart.
- **F3.** Section 6 now gives the referee's results under other readings of opacity.
- **F4.** Lemma 3.3 now explains why the landmark is never seen across the wrap at right angles to
  the travel direction.
- **F5.** Section 6 now says that, for sides above 40, the proof rests on the Python enumeration of
  the meetings.
- The referee's independent checks are added to Section 5.

---

## 1. The model

The model is Darwich, Ulucan, Bramas, Lamani, Durand and Lafourcade, *Perpetual torus exploration
by myopic luminous robots*, TCS 2023, Section 3 (local copy `Darwich2023Torus.pdf`).

* **Torus.** A torus has nodes $(i, j)$, $0 \le i < C$, $0 \le j < R$, with edges to $(i \pm 1, j)$
  and $(i, j \pm 1)$ modulo the sides. The paper assumes $C, R \ge n\varphi + 1$, which is $9$ for
  $n = 4$ and $\varphi = 2$.
* **Rounds.** FSYNC: every robot performs Look, Compute and Move in every round.
* **View, $\varphi = 2$.** A robot sees the subgraph induced by the nodes at graph distance at most
  2. Besides its own node, these are 12 nodes:
  * the 4 neighbours;
  * the 4 nodes at distance 2 in a straight line;
  * the 4 diagonal nodes $(\pm1, \pm1)$.

  Robots are **opaque**: if three robots are aligned, the two at the ends do not see each other. So
  the node at distance 2 in direction $d$ is hidden when the neighbour in direction $d$ is occupied.
  A diagonal node is never hidden, because no node lies strictly between it and the robot on a
  line. Oblivious robots have one colour, so the view is the occupancy of these nodes.
* **No chirality, self-inconsistent robots.** In every round and for every robot, the scheduler
  applies an arbitrary element $f$ of the dihedral group $D_4$ to the view: one of the 4 rotations,
  possibly combined with a reflection. The robot computes $d = T(f(V))$ and moves $f^{-1}(d)$. So a
  robot whose view has a nontrivial symmetry may be moved, at the scheduler's choice, along any
  image of $d$ under that symmetry ("ambiguous move"). Without loss of generality $T$ is
  $D_4$-equivariant and is given on one representative view per orbit.
* **Exclusivity.** Two robots never occupy one node, and never swap along an edge. An algorithm
  for which some choice of the scheduler produces a collision or a swap is incorrect.
* **Algorithm.** An algorithm is a triple $(Cl, Init, T)$. Here $|Cl| = 1$, and $Init$ gives one
  initial configuration per torus (always the same shape).
* **Perpetual exploration (PTE, Definition 1).** In every execution, every node is occupied at
  infinitely many times. On a finite torus with a finite set of reachable configurations, this is
  equivalent to the following: for every node $v$, the graph of reachable configurations
  restricted to the configurations that do not occupy $v$ is acyclic. The checkers use this test.

## 2. The literature

| paper | model | result | answers or implies the question? |
|---|---|---|---|
| Darwich et al., SSS 2022 (LNCS 13751) and TCS 2023 (journal version) | torus, FSYNC, opaque, exclusive, self-inconsistent, myopic, luminous | 2 robots impossible (Th. 1); 3 oblivious impossible, with chirality, any finite $\varphi$ (Th. 2); $\varphi = 1$: $A_1$ (3 robots, 2 colours, chirality) and $A_2$ (3 robots, 3 colours, no chirality); $\varphi = 2$: $A_3$ (4 oblivious, chirality) and $A_4$ (5 oblivious, no chirality). **Conjecture** (Sec. 8): five robots are necessary for oblivious robots with $\varphi = 2$ without chirality. | This is the source of the question. The conjecture is refuted here. Theorem 2 gives the matching lower bound of 4, since impossibility with chirality implies impossibility without it. |
| Rauch, Bramas, Devismes, Lafourcade, Lamani, SSS 2021 ("…without common chirality"; reference [18] of Darwich et al.) | **finite grid**, FSYNC, no chirality | $\varphi = 2$: 5 oblivious robots; $\varphi = 1$: 3 robots and 3 colours; 2 robots impossible | No: a different graph, where the walls help. Five robots is an upper bound there, not a lower bound. |
| Bramas, Lafourcade, Devismes, TCS 2023 ("…with common chirality", local `Bramas2023Chirality.pdf`) | finite grid, chirality | 3 oblivious robots with $\varphi = 2$, among other results | No (grid, chirality). |
| Bramas, Lafourcade, Devismes, DAM 375 (2025), "Infinite grid exploration with synchronous myopic robots without chirality" | infinite grid, FSYNC, no chirality | oblivious robots with $\varphi = 1$: impossible; $\varphi = 2$: 8 oblivious robots suffice | No. Exploring the infinite grid needs unbounded spiralling, so this is a different problem; its bound is an upper bound. |
| Bramas, Devismes, Durand, Lafourcade, Lamani, TCS 1082 (2026), "Optimal asynchronous perpetual finite grid exploration" (local `Bramas2026AsyncGrid.pdf`) | finite grid, **ASYNC** | 3 oblivious robots with $\varphi = 2$ impossible; 4 oblivious robots with chirality suffice | No (grid, ASYNC). |
| Devismes, Lamani, Petit, Tixeuil, *Computing* 101 (2019), "Optimal torus exploration by oblivious robots" | torus, **terminating** exploration, asynchronous oblivious robots | number of robots for terminating exploration | No: a different task and a different visibility model. Full text not re-read. |
| Das, Goswami, Sau, brief announcement (SSS 2024) | **triangular** grid, oblivious, no chirality, two-hop visibility | 3 robots | No (different graph). |
| Zenodo 7682048 | animations of Darwich et al. | — | — |

**Searches.** Web searches in extended mode, on 21 October 2026, for:
* the paper's title;
* "torus" with "oblivious", "no chirality" and "visibility two";
* forward citations of the SSS 2022 and TCS 2023 versions;
* a Darwich thesis.

Six local copies in `MobilityMatters/papers` were grepped for "torus". No paper after 2023 that
I found treats perpetual torus exploration by oblivious robots with $\varphi = 2$. The three
2024–2026 papers that cite the torus paper treat grids: finite, infinite or triangular. The
survey's own data still record the question as open.

**Verdict.** The question is open in the literature, and the result here is new. Confidence that
no published paper already settles it: about 85%.

**Not accessed:**
* Semantic Scholar's citation API (HTTP 429);
* the DAM 2025 full text (HTTP 403; only its highlights were read);
* the Springer pages (redirects to sign-in).

Google Scholar's "cited by" list was not queried directly.

## 3. The method

1. **Search harness.** `search/torus-phi2/t4.c` adapts the lazy exhaustive synthesis of
   `search/torus/tsearch.c` to $n$ oblivious robots with the 12-node opaque $\varphi = 2$ view. It
   runs a depth-first search over rule tables. A rule is fixed only when a reachable configuration
   needs it, and all scheduler choices are expanded, including the $D_4$ frames and the ambiguous
   moves of symmetric views. A branch is pruned when it allows a possible collision or swap, or
   when it closes a cycle that misses a node. A final acyclicity test per node checks PTE. Several
   tori are searched jointly with one rule table and the same initial shape.
2. **The unconstrained search was too slow.** A sanity run with chirality from $A_3$'s initial
   shape did not finish in 120 CPU-seconds. So the search was steered by the structure that any
   correct algorithm on all tori must have. Lemma 1 of the paper, generalised, says that on a
   suitable torus the robots split into far-apart groups. Pairs and lone robots cannot travel: a
   lone robot is idle or controlled by the scheduler, and a visible pair has a fixed midpoint. So
   the only useful split is a travelling **triple** plus a frozen **landmark**, as in $A_3$.
   `triples.py` enumerates the triples that can travel rigidly East without chirality, that is,
   every robot's move is East in every frame the scheduler may choose. There are four:
   * `>` $\{(0,0),(0,2),(1,1)\}$;
   * `<` $\{(0,1),(1,0),(1,2)\}$;
   * two line shapes, $\{(0,0),(1,0),(3,0)\}$ and its mirror.
3. **Synthesis of the meeting rules** (`meet.py`). The travel rules and "empty view: Idle" were
   fixed. A landmark was put in each row offset, and t4 synthesised the remaining rules jointly on
   the $9\times9$, $10\times10$ and $11\times13$ tori. **13 rule tables were found**, covering all
   four travelling shapes (`sol_*.txt`). Every one of them passed the exhaustive check on all tori
   with $9 \le C, R \le 16$.
4. **The chosen algorithm, Q4.** This is the 12-rule table `algA_sol.txt` (`algA.preset`), with
   the `>` triple. Three checks were run on it:
   * an exhaustive check on all tori with $9 \le C, R \le 40$;
   * an independent re-check in Python (`pyverify.py`), which re-implements the group action, the
     views on the torus, the scheduler and the PTE test;
   * a structural analysis on $\mathbb Z^2$ (`macro*.py`, `lapcover.py`, `window.py`), which is
     the basis of the proof for all tori.

## 4. The result

### 4.1 Algorithm Q4

Each rule is written as: the view, given as the positions of the visible robots relative to the
robot in some frame, and the move in that same frame. By equivariance it applies to every rotation
and reflection of the view. Any view not listed is never reached.

| view (visible robots) | move | | view | move |
|---|---|---|---|---|
| none (alone) | Idle | | $(1,0),(1,1)$ | Idle |
| $(1,0)$ | W | | $(-1,0),(0,-1),(1,1)$ | E (ambiguous: E or N) |
| $(2,0)$ | E | | $(2,0),(1,1)$ | N |
| $(1,1)$ | Idle | | $(0,-1),(2,0),(1,1)$ | E |
| $(1,1),(-1,1)$ | S | | $(2,0),(0,2),(1,1)$ | Idle |
| $(1,1),(-1,1),(-1,-1)$ | Idle | | $(2,0),(-2,0),(1,1)$ | Idle |

**Initial configuration:** the triple $\{(0,0),(0,2),(1,1)\}$ and the landmark $(-4,2)$.

**Travel.** The `>` triple moves rigidly toward its tip, whatever the frames:
* the tip $(1,1)$ sees $(-1,\pm1)$; its view is symmetric under the North–South mirror, which fixes
  East, and the rule "$(1,1),(-1,1) \mapsto$ S" gives East after rotation;
* each wing sees the other wing at distance 2 in a straight line, and the tip on a diagonal; the
  rule "$(2,0),(1,1) \mapsto$ N" gives East after the reflection across the diagonal.

### 4.2 The four kinds of meeting

Use the canonical frame: the triple is $\{(0,0),(0,2),(1,1)\}$ travelling East, and the landmark
is at $(4, dy)$, out of sight. Because the `>` shape is symmetric under the North–South mirror,
$dy$ and $2 - dy$ are equivalent. The reachable values are:

* **A** ($dy \in \{0, 2\}$): the landmark lies in a row of the band, the top or bottom row.
* **B** ($dy \in \{-2, 4\}$): the landmark lies two rows outside the band.

The pictures (`search/torus-phi2/pictures.txt`) are drawn in the frame $dy = 2$ / $dy = 4$; `o` is
a robot and `L` the new landmark.

```
A (dy = 2), branch "turn":      6 rounds, the triple leaves South, a robot stays as landmark
o...o.   .o..o.   ..o.o.   ..o...   ..oo..   .o....   .L....
.o....   ..o...   ...o..   ...oo.   ....o.   ...o.o   ......
o.....   .o....   ..o...   ...o..   ...o..   ....o.   ...o.o
......   ......   ......   ......   ......   ......   ....o.
A (dy = 2), branch "straight":  6 rounds, the triple continues East one row lower
B (dy = 4):                      7 rounds, the triple turns South (away from the landmark)
```

In A, the scheduler chooses between the two branches by the frame of the robot whose view is
$(-1,0),(0,-1),(1,1)$, the only ambiguous rule. The landmark role passes to another robot.

### 4.3 The lemmas

The local lemmas are proved by exhaustive enumeration of every scheduler choice on $\mathbb Z^2$.
Each is a finite statement.

**Lemma 1 (travel).** A `>` triple whose robots see no other robot translates rigidly by one node
per round toward its tip, under every frame choice. (This is checked by inspecting the three views,
§4.1.)

**Lemma 2 (meetings; `lemma_meetings.txt`, `macro6.py`).** From each approach state A or B, every
scheduler branch is finite (6–7 rounds) and has no collision or swap. Each branch ends in an
**exit**:
* a `>` triple travelling *away* from a single robot (the new landmark), at distance at least 4
  from it;
* the triple's direction is the original one or turned by $90°$.

The induced *macro automaton* has exactly four reachable states. In the start's absolute frame,
they are $A$ (East laps), $A'$ (South laps), $B$ and $B'$. Write $L = (a, b)$ for the landmark's
position in lifted coordinates. The transitions are:

| from | to | landmark moves | lap after the meeting |
|---|---|---|---|
| $A(a,b)$ | $B'$ | $(-3,0)$ | S, columns $a-1..a+1$ (full) |
| $A(a,b)$ | $B$ | $(-2,+1)$ | E, rows $b-3..b-1$ (full) |
| $A'(a,b)$ | $B$ | $(0,+3)$ | E, rows $b-1..b+1$ (full) |
| $A'(a,b)$ | $B'$ | $(-1,+2)$ | S, columns $a+1..a+3$ (full) |
| $B(a,b)$ | $A'$ | $0$ | S, columns $a..a+2$ |
| $B'(a,b)$ | $A$ | $0$ | E, rows $b-2..b$ |

So every macro step alternates between an A-type state ($A$ or $A'$) and a B-type state, and
every two meetings contain one horizontal and one vertical lap.

**Lemma 3 (the plane is exact on every torus with $C, R \ge 9$; `lemma_window.txt`).**
1. From the approach (landmark at distance 4 ahead) to the exit, the robots' coordinates differ
   by at most 4 along the direction of travel and at most 5 across it (that is, they span 5 and 6
   nodes). Two robots, or a robot and a node in its view, therefore differ by at most $4 + 2 = 6$
   (or $5 + 2 = 7$) $< 9$ in each coordinate. So views, collisions and swaps on the torus are
   exactly those on $\mathbb Z^2$.
2. At an exit, each robot of the triple is at most 5 ahead of the landmark along the track. The
   wrapped copy of the landmark is therefore at distance $\ge C - 5 \ge 4 > 2$, and the landmark is
   invisible on both sides.
3. During a lap, the triple keeps its rows (columns). The only robot near its band is the landmark,
   which it sees again only when it comes back to it from behind.
   * **Across the travel direction** (F4): the landmark is in an edge row of the band (A) or two
     rows outside it (B). With $R \ge 9$, its wrapped copy in that direction is at least 5 rows
     from the band, so the triple never sees it there.
   * **Along the travel direction:** the next sighting is exactly an approach of the same kind A or
     B, shifted in time.

   The travel from the exit to the next approach has nonnegative length. Work in the frame of the
   next approach (F2): the landmark is at $x = 4$, the approach robots are at $x = app \in \{0, 1\}$,
   and each exit robot is at $x = ex \le 9$ in the same unrolled frame. The robot reaches its
   approach position after $app + C - ex \ge 0$ rounds, that is, $ex \le app + C$, which holds
   for $C \ge 9$. The $9$-torus is the tight case.

**Lemma 4 (full laps; `lemma_lapcover.txt`).** Every lap that follows a meeting of an **A-type**
state covers each of its three lines **completely**. The proof joins three sets of visited nodes:
* the nodes of the travel segment;
* the nodes visited by the meeting before the lap, on that branch;
* the nodes visited by the meeting after the lap, on every branch.

For the laps after B-type meetings, a few nodes next to the landmark may be missed. Those laps are
not used.

**Theorem.** Q4 solves PTE on every $C \times R$ torus with $C, R \ge 9$.

*Proof.* By Lemmas 1–3, every execution consists of an initial lap and then alternating meetings
and laps, following the macro automaton of Lemma 2 with any sequence of the scheduler's choices.

Consider the A-type states (every other meeting) at landmark $(a, b)$, in lifted coordinates.
* *Drift.* All four cycles A-type → B-type → A-type move the landmark by $(-3,0)$, $(-2,1)$,
  $(0,3)$ or $(-1,2)$. So $b$ never decreases, $a$ never increases, and $b - a$ grows by exactly 3
  per cycle. Hence $b \to \infty$ or $a \to -\infty$.
* *Row sweep.* Put $\rho = b$ in state $A$ and $\rho = b + 1$ in $A'$. The cycles change $\rho$ as
  follows:

  | cycle | $\rho$ | full horizontal lap, rows |
  |---|---|---|
  | $A \to A'$ | $+2$ | $[\rho-3, \rho-1]$ |
  | $A \to A$ | $0$ | none |
  | $A' \to A'$ | $+3$ | $[\rho-2, \rho]$ |
  | $A' \to A$ | $+1$ | none |

  This preserves the invariant "every row in $[\rho_0, \rho - 4]$ (state $A$), resp.
  $[\rho_0, \rho - 3]$ (state $A'$), has had a full horizontal lap since time $t_0$". Each case is
  one line: for example, $A'(\rho) \to A(\rho+1)$ needs $[\rho_0, \rho-3]$, which is unchanged.
* *Column sweep.* Symmetrically, with $\kappa = a$, the cycles change $\kappa$ as follows:

  | cycle | $\kappa$ | full vertical lap, columns |
  |---|---|---|
  | $A \to A$ | $-3$ | $[a-1, a+1]$ |
  | $A \to A'$ | $-2$ | none |
  | $A' \to A'$ | $0$ | none |
  | $A' \to A$ | $-1$ | $[a+1, a+3]$ |

  This preserves "every column in $[\kappa + 2, \kappa_0]$ (state $A$), resp.
  $[\kappa + 4, \kappa_0]$ (state $A'$), has had a full vertical lap since $t_0$".
* *Conclusion.* Fix any time $t_0$ and node $v$. If $b \to \infty$, then eventually
  $\rho - \rho_0 \ge R + 4$, so every row has had a full horizontal lap after $t_0$, and $v$ is
  visited after $t_0$. If $a \to -\infty$, the same holds for columns. So every node is visited
  infinitely often. Exclusivity holds by Lemma 2. ∎

**Optimality.** Theorem 2 of Darwich et al. says that three oblivious robots cannot explore, even
with chirality. So $4$ is the exact number of oblivious robots for $\varphi = 2$, with or without
chirality.

## 5. Computer checks

All the code and outputs are in `search/torus-phi2/`. The total CPU time is about 9 minutes on one
core, mostly the 1024-torus check.

| check | file | result |
|---|---|---|
| exhaustive PTE check of Q4, every scheduler choice, all $9 \le C, R \le 40$ (1024 tori) | `verify_range.sh`, `algA_verify_9_40.txt` | 0 failures (318 s) |
| **referee's independent checker**, written from the rule table alone | `review/rcheck.c` | all 1024 tori ($9 \le C,R \le 40$) OK from the report's start and from two other starts (landmark at $(-4,4)$, $(-4,0)$); a third start ($(-4,-2)$) OK on $9 \le C,R \le 20$; 12376 reachable configurations on $17\times13$, matching `pyverify.py`; mutations of the ambiguous rule are detected (`review/rcheck_mut.c`) |
| referee, sides below the paper's assumption | `review/small_sides.txt` | Q4 passes for $C \in \{7, 8\}$, $7 \le R \le 20$; it fails for sides 5 or 6 (a view outside the table appears) |
| independent Python re-implementation | `pyverify.py`, `pyverify_algA.txt` | OK on $9\times9$, $11\times10$, $17\times13$ (up to 12376 reachable configurations); the same table from start $dy = 4$ is also OK on $10\times11$, $12\times9$, $13\times14$ |
| the 13 synthesised tables | `sol_*.txt`, `verify.sh` | each passes all $9 \le C, R \le 16$ |
| Lemma 2 (meetings, macro automaton) | `macro2.py`, `macro3.py`, `macro6.py`, `lemma_meetings.txt`, `lemma_macro.txt` | 4 states, all branches finite, no collision |
| Lemma 3 (window) | `window.py`, `lemma_window.txt` | spread $\le 4 \times 5$; exit $\le 5$ ahead of the landmark |
| Lemma 4 (full laps) | `lapcover.py`, `lemma_lapcover.txt` | after F1, re-run: `PASS: laps after A-type meetings (dy in {0,2}) are all full`; six missed nodes are listed after B-type meetings (dy in {-2,4}), as expected and not used |

Run the scripts with `XAPP=4`. The approach distance 4 is the smallest at which the landmark is
invisible, and it is the one used in Lemma 3.

## 6. Caveats

* **Computer-checked local lemmas** (F5). Lemmas 2–4 rest on small enumerations in Python on
  $\mathbb Z^2$: four meetings of 6–7 rounds, with all branches (`macro*.py`, `lapcover.py`).
  They are not hand-proved, though §4.2 draws them. The global argument (the drift and the two
  sweeps) is by hand, and the referee re-derived it.
  * For $C, R \le 40$: two independent exhaustive torus checks (ours and the referee's) confirm
    the whole statement.
  * For sides above 40: the proof rests on the Python enumeration of the meetings, which the
    referee did not re-implement. A wrong macro transition would very likely show up on some
    torus up to 40, so the enumeration is consistent with the torus checks, but it is not
    independently proven.
* **Shared assumptions.** `pyverify.py` shares only the slot list with `t4.c`. The view
  convention, though, is the same in both:
  * a diagonal node is never hidden;
  * a hidden node reads as empty, and the robot knows that it is hidden because it sees the
    neighbour.

  This follows the paper's text ("removes the state of a node $u$ if there is another robot
  between $u$ and $r$"; "if three robots are aligned"). The referee (F3) checked Q4 under two
  stricter readings, on all tori with $9 \le C, R \le 20$:
  * **(R1)** a diagonal node is hidden only when **both** of its orthogonal neighbours are occupied.
    Q4 is correct.
  * **(R2)** a diagonal node is hidden when **either** of its orthogonal neighbours is occupied. Q4
    fails: a cycle avoids a node.

  R2 contradicts the paper's definition, because the three robots involved are not aligned. Q4
  does, however, depend on a robot seeing a diagonal node past one occupied neighbour.
* **The model of the paper.** Init is chosen by the algorithm. One shape is used on every torus,
  so Q4 is also correct in the stricter reading where one algorithm must work on all tori.
* **Sides below 9** are outside the paper's assumption ($C, R \ge n\varphi + 1$). The referee
  found that Q4 also passes for $C \in \{7, 8\}$, $7 \le R \le 20$, and fails for sides 5 and 6.
  Other pairs with a side of 7 or 8 were not tested.
* **The sanity check of the harness** (rediscovering $A_3$ with chirality) did not finish within
  its budget. The harness is validated instead by the independent Python checker.

## 7. What remains open

* **Colours with three robots.** Without chirality and with $\varphi = 2$, can three robots with
  two colours explore? The survey lists $A_2$ with 3 colours. This question was not attacked here,
  but `t4.c` extends to colours easily.
* **Small tori.** Does Q4 work for every torus with a side of 7 or 8? The referee tested only
  $C \in \{7,8\}$ with $7 \le R \le 20$. Does a variant work for sides 5 and 6?
* **A hand proof of Lemmas 2 and 4.** It would replace the enumeration with a figure-by-figure
  case analysis of the four meetings, along the lines of Fig. 17 and 21 of the paper.
* **The other 12 tables.** They use the `<` triple and the two line triples. Proving them would
  give alternative algorithms; the line triples sweep one row per lap.
