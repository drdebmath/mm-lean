# Referee report: four oblivious robots with visibility 2 explore a torus without chirality

Report refereed: `proof/torus-four-oblivious-phi2.md`. Code: `search/torus-phi2/`.
Referee scripts: `search/torus-phi2/review/` (`rcheck.c`, `rcheck_mut.c`, `range_9_40.txt`,
`range_extra.txt`, `small_sides.txt`). Date: 21 October 2026.

## Verdict

**Correct, with minor fixes** (none of them affects the theorem). Q4 is a valid four-robot
oblivious algorithm for perpetual exploration of the torus in the model of Darwich et al.
(TCS 2023), with $\varphi = 2$, FSYNC, opaque robots, no common chirality, self-inconsistent
frames and exclusivity. My independent simulator, written only from the rule table in §4.1,
finds no collision, no swap, no undefined view and no node avoided by a reachable cycle on any
torus with $9 \le C, R \le 40$. The global argument (§4.3), checked by hand, is sound. The
conjecture of Darwich et al. (§8: "five robots are necessary with oblivious robots when the
visibility range is two") is therefore refuted. With their Theorem 2, four is the optimal number
of robots.

My confidence that the theorem holds for all tori with $C, R \ge 9$ is about 95%. For
$9 \le C, R \le 40$ it is about 99%, because two independent exhaustive checks agree.

## 1. The model, against the paper (§3 of Darwich et al.)

| point | paper | report | verdict |
|---|---|---|---|
| view | "subgraph induced by the nodes within distance Φ"; with $\varphi = 2$ that is 12 nodes besides the robot's own | the same | correct |
| opacity | "if three robots are aligned, the two extremities cannot see each other"; "removes the state of a node $u$ if there is another robot between $u$ and $r$" | a straight node at distance 2 is hidden when the neighbour between is occupied; a diagonal node is never hidden | correct. $(0,0)$, $(1,0)$, $(1,1)$ are not aligned, so no robot lies "between" a robot and its diagonal node. |
| hidden node | its state is removed | reads as empty | equivalent. The robot sees the blocker, so it knows which node is hidden, and no information is lost or gained. |
| frames | the set IT of transformations: 4 rotations, plus a reflection and its compositions when there is no chirality; the adversary picks one per robot per round (self-inconsistent) | all 8 elements of $D_4$, per robot per round | correct |
| moves | the robot moves $f^{-1}(T(f(V_C)))$ | equivariant $T$; the scheduler resolves ambiguous moves | correct. For a view $V$, the set of possible moves is $\{g^{-1}m : gV = \text{rule view}\}$. This is what I implemented. |
| exclusivity | no shared node, and no two robots traverse one edge simultaneously (no swap) | the same | correct |
| sides | $C, R \ge n\Phi + 1$, that is 9 for $n = 4$ | the same | correct. Q4 also works for the $n = 5$ condition, $C, R \ge 11$, which is a subset. |
| Init | "a mapping from any considered torus to a non-empty set of initial configurations" (a designated start, chosen by the algorithm) | one fixed start shape | correct. Exploration from *every* start is not required by the paper; its own algorithms also use designated starts. |
| PTE | Definition 1: in every execution, every node is occupied after every time $t$ | every node is visited infinitely often in every execution | correct. On a fixed torus this is equivalent to: for every node $v$, the reachable configuration graph restricted to the configurations not containing $v$ is acyclic. |
| conjecture | §8: "five robots are necessary with oblivious robots when the visibility range is two", in the no-chirality setting | refuted | stated for exactly this model. "Oblivious" in the paper means $\lvert Cl\rvert = 1$. |
| lower bound | Theorem 2: three anonymous oblivious myopic robots with chirality, any $\Phi$ | used to show that 4 is optimal | correct. Impossibility with chirality implies impossibility without it, and Q4 is uniform over all tori, as Lemma 1 of the paper requires. |

**The other reading of opacity.** As the brief asked, I re-checked Q4 under two stricter
readings:
* **(R1)** a diagonal node $(dx, dy)$ is hidden when both $(dx, 0)$ and $(0, dy)$ are occupied.
  Q4 is **correct**: OK on all 144 tori with $9 \le C, R \le 20$.
* **(R2)** a diagonal node is hidden when either $(dx, 0)$ or $(0, dy)$ is occupied. Q4
  **fails**: a cycle avoids node $(2,0)$ on every torus with $9 \le C, R \le 20$.

R2 contradicts the paper's own definition ("three robots aligned"), so it is not the paper's
model. The report should still say that Q4 depends on seeing a diagonal node past one occupied
neighbour (see fix F3).

## 2. Independent check (written before I read the authors' code)

`review/rcheck.c` is a C program that I wrote from the rule table text alone:
* It closes the 12 rules under $D_4$, and checks that no two rules overlap with different moves.
* It computes each robot's view on the torus, with occlusion.
* It aborts on any view not in the table.
* It enumerates **every** combination of possible moves of the four robots in every reachable
  configuration (each robot's set of moves comes from all 8 frames).
* It reports a failure on any collision or any swap along an edge.
* It tests PTE as follows: for every node $v$, it runs Kahn's algorithm on the reachable graph
  restricted to the configurations that avoid $v$. If any configuration remains, a reachable
  cycle avoids $v$.

**Results.** Start 0 is the report's start. Starts 1–3 move the landmark to $(-4, 4)$,
$(-4, 0)$ and $(-4, -2)$.

| check | tori | result |
|---|---|---|
| paper's opacity, start 0 (the report's start) | all 1024, $9 \le C, R \le 40$ | **1024 OK, 0 failures** |
| paper's opacity, start 1 | all 1024, 9..40 | 1024 OK |
| paper's opacity, start 2 | all 1024, 9..40 | 1024 OK |
| paper's opacity, start 3 | 144, 9..20 | 144 OK |
| opacity R1 (diagonal hidden by both neighbours), start 0 | 144, 9..20 | 144 OK |
| opacity R2 (diagonal hidden by either neighbour), start 0 | 144, 9..20 | 144 FAIL (a cycle avoids a node) |
| reachable configurations | $9\times9$: 288; $17\times13$: 12376; $40\times40$: 249600 | 12376 agrees exactly with the report's `pyverify.py` count |

**Sanity check of the checker** (`rcheck_mut.c`). Replacing the move of the only ambiguous rule
$(-1,0),(0,-1),(1,1)$ gives:

| new move | result | expected? |
|---|---|---|
| Idle | PTE failure | yes, detected |
| W | collision | yes, detected |
| S | collision | yes, detected |
| N | OK | yes: N is the image of E under the view's diagonal symmetry, so it is the same rule |

**Small sides** (outside the paper's assumption; this concerns the report's open item "small
tori"). For $C \in \{7, 8\}$ and $7 \le R \le 20$, Q4 passes. For sides 5 or 6 it fails: a view
appears that is not in the table. So Q4 seems to work down to sides 7, but I tested $C \in \{7,8\}$
only, not every pair with a side of 7 or 8.

**CPU time.** About 11 CPU-minutes on one core in total. That is slightly over the budget of
about 10 minutes, because a first sweep was larger than planned; I stopped it after 3 of its 12
range runs.

## 3. The start configuration

The start is the triple $\{(0,0),(0,2),(1,1)\}$ and the landmark $(-4,2)$:
* it is legal (four distinct nodes, with no robot inside another's view across the gap);
* the triple travels East, away from the landmark;
* the landmark is at Manhattan distance $\ge 4$ from every robot of the triple, so it is
  isolated and idle.

## 4. The global argument and the window lemma

I re-derived the following by hand from the transition table of Lemma 2 (which matches
`lemma_macro.txt`):
* the four A-type to A-type cycle displacements: $(-3,0)$, $(-2,1)$, $(0,3)$ and $(-1,2)$;
* the drift ($b - a$ grows by 3 per cycle; $b$ is monotone non-decreasing and $a$ is monotone
  non-increasing);
* both sweep invariants (rows with $\rho$, columns with $\kappa$), case by case, including the
  base case where the intervals are empty.

All of them check out. The conclusion is correct: $b \to \infty$ or $a \to -\infty$, and
$R + 4$ (or $C + 4$) lifted lines cover the torus.

Lemma 3, on whether the plane analysis is exact, is correct:
* With spreads of at most 4 along the direction of travel and 5 across it, a second, wrapped
  copy of a robot is at torus offset $\ge 9 - 5 = 4 > 2$. So views, collisions and swaps
  coincide with those on $\mathbb Z^2$.
* An exit is at most 5 ahead of the landmark, and the next approach is $C - 4$ ahead. So the
  travel segment is non-empty-or-zero exactly when $C \ge 9$, and the 9-torus is the tight case.
* My 9..40 sweep confirms this edge case.
* In the cross direction, the wrapped copy of a B-type landmark ($dy = 4$ or $-2$) is at least 5
  rows from the band when $R \ge 9$, so it is never seen.

Lemma 4, on full laps, is correct in substance. The window $[app + 1, ex - 1]$ is exactly the
part of the row that the travel segment does not cover. The meeting after the lap is counted as
the intersection over its branches, which is right.

### Fixes

* **F1 (code, cosmetic).** In `lapcover.py`, the final `print` uses the condition
  `if ok or True`. So it always prints "all full", even though `ok` is False because of the
  B-type misses.
  * The claim for A-type laps is still right, because no `MISSING` line is printed for an
    approach with $dy \in \{0, 2\}$.
  * The script should compute `ok` over the A-type approaches only, and print according to it.
  * The docstring says the landmark is at $(6, nd)$, but the code uses `XAPP = 4`.
* **F2 (wording, Lemma 3.1).** "Spans at most 4 columns … and 5 across" should read "the
  coordinates differ by at most 4 along the direction of travel and 5 across it" (5 and 6
  nodes). The arithmetic $4 + 2$, $5 + 2 < 9$ is the right one for differences.

  Also, "the exit lies at most 9 ≤ C ahead of the approach point" mixes frames:
  * 9 is the exit's coordinate in the next approach's frame, where the landmark is at $x = 4$
    and the approach robots are at $x \in \{0, 1\}$;
  * the claim needed is $ex \le app + C$, which holds for $C \ge 9$.

  Say this explicitly.
* **F3 (caveat §6).** Replace "Q4 was not re-checked under such a reading" with the referee's
  results:
  * correct when a diagonal is hidden only if both of its orthogonal neighbours are occupied;
  * incorrect if one occupied neighbour hides it (reading R2), which contradicts the paper's
    "aligned" definition.
* **F4 (minor, §4.3).** Lemma 3.3 says the triple "sees again only when it comes back to it from
  behind". Add the cross-direction check: the wrapped copy of the landmark in the cross direction
  is $\ge 5$ rows from the band when $R \ge 9$.
* **F5 (status).** The proof for $C, R > 40$ still rests on the Python enumerations
  (`macro*.py`, `lapcover.py`) on $\mathbb Z^2$, which I did not re-implement. They are consistent
  with my independent torus checks; for example, a wrong macro transition would show up on some
  torus up to 40. They are not independently proven. This is correctly stated in caveat §6.

## 5. Literature

**Searches** (21 October 2026):
* web searches, standard and extended, for perpetual torus exploration by oblivious or myopic
  robots without chirality with visibility 2;
* OpenAlex forward citations of both versions: TCS 2023 (W4386170081), cited by 3, and SSS 2022
  (W4312567474), cited by 1.

**Citing works:**
* Crash-tolerant perpetual exploration of myopic luminous robots with fewer colors on rings
  (CANDARW 2025): about rings.
* Gathering semi-synchronously scheduled two-state robots (TCS 2026): about gathering.
* Circle formation by asynchronous opaque fat robots on an infinite grid (2024): about pattern
  formation.

None of them concerns the torus with $\varphi = 2$.

**Related grid papers.** These are the papers the report cites:
* Rauch et al. 2021: finite grid, 5 oblivious robots;
* Bramas et al., DAM 2025: infinite grid, 8 oblivious robots;
* Bramas et al., TCS 2026: asynchronous grid;
* Das et al., SSS 2024: triangular grid.

None of them answers the question.

**Literature verdict.** The question is open in the literature, and the result is new. I agree
with the report's confidence of about 85%; the remaining risk is an uncited thesis or preprint.

**Not accessed:**
* Google Scholar "cited by";
* the full texts behind Springer and Elsevier;
* Omar Darwich's thesis, if one exists (not found).
