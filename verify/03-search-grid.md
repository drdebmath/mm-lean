# Verification of `search/grid/` and `search/grid2/` — 03

Read-only review plus small runs. **No file in the repository was created, modified, moved or
deleted except this report.** The only scratch output was
`(temporary folder)`
(the `pdftotext` dump of the paper). No `git` command other than `git status --porcelain`
(read-only) was used; the `http.server` on port 8770 was not touched; no process was stopped.

Interpreter: `.venv/bin/python` (the project venv, Python 3.13.16).
Budget used: **≈ 2.4 core-minutes** in total, single core. Every run was wrapped in
`perl -e 'alarm N; exec @ARGV'`; the two runs that hit the cap (`gait.py`, `gadget2.py`) are
reported as **NOT RUN** and were reviewed statically instead.

Reports in scope: `proof/grid-three-robots.md`, `proof/grid-two-robots.md` (Lemmas 1–3 are
"machine-checked", §5 computer checks, the 3-robot 2-colour algorithm (W, K) of §4.2),
`proof/grid-one-colour.md` and `proof/grid-one-colour-closure.md` (they cite
`search/grid2/model.py` only). Referee notes read for context:
`proof/grid-three-robots-review.md`, `proof/grid-two-robots-review.md`, and the referee scripts
in `search/grid/review/` and `search/grid2/review/`.

Model reference: `Nagahama2022Grid.pdf` (Nagahama, Ooshita, Inoue, *IJNC* 12(1):73–102, 2022),
read with `pdftotext`; §§2.1–2.4 and the Table 1 row FSYNC / φ = 1 / no chirality.

---

## Summary table

| file | purpose | report it supports | ran? | verdict |
|---|---|---|---|---|
| `search/grid/core.py` | the model: FSYNC, φ=1, no chirality; view = (own colour, M(self), M(N), M(E), M(S), M(W)); canonical form = min over the 8 D4 symmetries; walls = `None` | `grid-three-robots.md` §1, §4.3 | yes (used by every run) | **OK** |
| `search/grid/sim.py` | the simulator: runs a rule table on an m×n grid, flags `AMBIGUOUS` moves, off-grid moves, loops and early stops | `grid-three-robots.md` §4.3; `grid-two-robots.md` §5 | yes | **MINOR ISSUE** (§2.1) |
| `search/grid/alg3c.py` | the 3-robot **3-colour** algorithm (rules 1–8 of §4.1) | `grid-three-robots.md` §4.1–§4.4 | yes (`3 30`) | **OK** |
| `search/grid/alg3.py` | the earlier 3-robot **8-colour** variant | `grid-three-robots.md` §4.4, §6 | yes (`2 12`, `2 2`) | **MINOR ISSUE** (§2.2) |
| `search/grid/geogait.py` | generic-colour geometric gait search: no translating interior gait for 3 robots | `grid-three-robots.md` §3 | yes (`3 7`, `3 4`, `4 7`) | **OK** |
| `search/grid/gait.py` | interior gait search with an explicit rule table | only the file list of `grid-three-robots.md` §7 | **no** (exponential; 40 s alarm) | **NOT RUN** (static review OK, §2.3) |
| `search/grid/merge.py` | colour merging of `alg3` | `grid-three-robots.md` §4.4 ("reduced that variant to 4 colours") | yes (`4`) | **OK** |
| `search/grid/merge2.py` | colour merging of `alg3c` | `grid-three-robots.md` §4.4 ("merging A, B, M down to 2 colours breaks the rule table") | yes (`2 alg3c A,B,M`, `3 …`) | **OK** |
| `search/grid/review/indep_sim.py` | referee's independent simulator (branches over every scheduler choice) | `grid-three-robots-review.md` §2 | yes (via the driver) | **OK** |
| `search/grid/review/run_review.py` | driver for the above | `grid-three-robots-review.md` §2 | yes (`3 12`) | **OK** |
| `search/grid/review/trace.py` | prints the grid each round | `grid-three-robots-review.md` §2 | yes (`4 4`) | **OK** |
| `search/grid2/model.py` | the general simulator (independent re-implementation of the model): canonical views, deterministic actions = those fixed by the view's stabiliser | `grid-two-robots.md` §5 ("an independent re-implementation"); `grid-one-colour.md` §1 (model: the `actions`/`actions_amb` convention) and `grid-one-colour-closure.md` (§1 and §… the same convention) | yes (used by every run) | **MINOR ISSUE** (§2.4) |
| `search/grid2/main2.py` | the main phase of the 3-robot 2-colour algorithm (rules 1–7 of the report) | `grid-two-robots.md` §4.2, §5 | yes | **OK** |
| `search/grid2/alg32.py` | the complete 3-robot **2-colour** algorithm (main phase + 7 hand-over views) | `grid-two-robots.md` §4.2, §5 | yes (`30`) | **OK** (one docstring slip, §2.5) |
| `search/grid2/lemmas.py` | machine checks of Lemmas 1 (view symmetry), 2 (freeze), 3 (lone robot) | `grid-two-robots.md` §4.1, §5 | yes | **OK** |
| `search/grid2/gadget.py` | DFS for the column-0 hand-over | `grid-two-robots.md` §4.2, §5 | yes (`4`) | **OK** |
| `search/grid2/gadget2.py` | the same, but the gadget must work on a 12×12 **and** a 12×2 grid | `grid-two-robots.md` §5 (named next to `gadget.py`) | **no** (60 s alarm at depth 4; 0 solutions at depth 3) | **NOT RUN** / **MINOR ISSUE** in the report's attribution (§2.6) |
| `search/grid2/col0.py` | lazy SAT completion of the 2-colour algorithm with the main-phase views fixed | `grid-two-robots.md` §3, §5 ("ineffective … kept for the record") | **no** (long by design; supports no claim) | **NOT RUN** (static review, §2.7) |
| `search/grid2/cegar.py` | general lazy-SAT (CEGAR) search for a deterministic terminating algorithm | `grid-two-robots.md` §3, §5 | yes (`--maxit 300` on 3×3) | **OK** (partial; §2.8) |
| `search/grid2/verify2.py` | assembles main phase + gadget solutions + candidate starts and re-simulates | not cited by any report | yes (`4`) | **OK** but **not a check of the shipped algorithm** (§2.9) |
| `search/grid2/review/indep_alg32.py` | referee's independent simulator for the 2-colour algorithm (rules written from the report's prose) | `grid-two-robots-review.md` §3.1 | yes (`16`, plus a 24×24 sweep) | **OK** |
| `search/grid2/review/lemma_check.py` | referee's colour-free re-check of Lemmas 1–3 | `grid-two-robots-review.md` §2.1 | yes | **OK** |
| `search/grid2/review/run_large.py` | large-grid runs of the referee's simulator | `grid-two-robots-review.md` §3.1 | yes | **OK** |

**Overall.** I found **no bug** that changes any claim of `proof/grid-three-robots.md` or
`proof/grid-two-robots.md`. Every number the two reports quote in their "computer checks"
sections that I could re-run **reproduced exactly**:

| report claim | re-run |
|---|---|
| `grid-three-robots.md` §3: "4802 shapes, 25 non-trivial SCCs, none translating" (spread ≤ 7) | `geogait.py 3 7` → `states 4802 nontrivial SCCs 25 translating SCCs 0` ✔ |
| `grid-three-robots.md` §3: "the same search finds translating gaits for 4 robots, such as the 2×2 square" | `geogait.py 4 7` → 13 translating SCCs, one of them the 2×2/staircase square ✔ |
| `grid-three-robots.md` §4.3: "812 grids … using 37 distinct views" (3 ≤ m ≤ 30, 2 ≤ n ≤ 30) | `alg3c.py 3 30` → `bad 0 views 37` (16 s) ✔ |
| `grid-three-robots.md` §4.4: "the 8-colour variant also works on all grids from 2×2 up" | `alg3.py 2 12` → `bad 0`; `alg3.py 2 2` → `bad 0` ✔ |
| `grid-three-robots.md` §4.4: "`merge.py` reduced that variant to 4 colours" | `merge.py 4` → `FOUND 4 colours` ✔ |
| `grid-three-robots.md` §4.4: "merging A, B, M down to 2 colours breaks the rule table" | `merge2.py 2 alg3c A,B,M` → `consistent maps tried 0` (no 2-colour merge exists) ✔; `merge2.py 3 …` → `FOUND 3 colours` (sanity) ✔ |
| `grid-two-robots.md` §5: L1 = 11 860 / 26 685 robot views, 0 mismatches | `lemmas.py` → identical ✔ |
| `grid-two-robots.md` §5: L2 = 66 272 pairs, 256 exceptions, 0 others | `lemmas.py` → identical ✔ |
| `grid-two-robots.md` §5: L3 = 900 starts, 0 failures | `lemmas.py` → identical ✔ |
| `grid-two-robots.md` §5: `main2.py` … "This uses 31 views" | 31 distinct views, 0 failures on 3 ≤ m ≤ 12, 2 ≤ n ≤ 12 ✔ |
| `grid-two-robots.md` §5: `alg32.py 30` → 756 grids OK, 27 failures, all with n = 2 | `alg32.py 30` → `bad 27 views 39`; every failure is `STOP` with n = 2 ✔ |
| `grid-two-robots.md` (result B): "23 enabled views" | 23 enabled views on the valid grids (39 used views in total) ✔ |
| `grid-two-robots.md` §5: "`gadget.py` … 4 solutions at depth 4" | `gadget.py 4` → `solutions 4` ✔ |
| `grid-two-robots-review.md` §3.1: 23 enabled view classes, terminal round = 2mn − 4 | `indep_alg32.py` → 23 classes on the valid grids; `run_large.py` → 60×60 terminal round 7196 = 2·3600 − 4 ✔ |

What I could **not** re-run: the "116 000 iterations" figure for `cegar.py` on the 3×3 grid
with 3 colours (a long run; I ran 300 iterations, which is consistent with the claim), the
`gadget2.py` depth-4 search (60 s cap), the `gait.py` search (exponential), and the 40×40
sweep of the referee's simulators (I ran 16×16 and 24×24 instead, plus the large grids).

---

## 1. The model, checked against Nagahama–Ooshita–Inoue (IJNC 2022)

The paper's definitions (`Nagahama2022Grid.pdf`, §§2.1–2.4) and what the code does:

| point | the paper | the code | OK? |
|---|---|---|---|
| grid | `V = {v_{i,j} \| i ∈ {0..m−1}, j ∈ {0..n−1}}`, i = row (north→south), j = column (west→east) | `core.py`/`model.py` use `(r, c)` with `0 ≤ r < m`, `0 ≤ c < n`; `m` = rows, `n` = columns | yes |
| scheduler | FSYNC: at every instant the scheduler activates **all** robots | every robot moves every round in `sim.py` / `model.py` | yes |
| φ = 1 view | `V₁,ν = (c_r, M_{i−1,j}, M_{i,j−1}, M_{i,j}, M_{i,j+1}, M_{i+1,j})`, `M` = multiset of colours on the node, `⊥` for a node that does not exist | `core.py`: `(own colour, M(self), M(N), M(E), M(S), M(W))` — the same data in a different slot order, used consistently; `⊥` = `None` (`core.py:29`), `NONE_KEY = (99,)` (`model.py:15`) | yes |
| no common chirality | the robot obtains the 4 rotations **and** the 4 mirror images and cannot tell which is true | `core.py:6–17` (4 rotations × 2 reflections) and `model.py:13–14` (the same 8 elements as permutations of the four neighbour slots) | yes |
| rules and the adversary | "If several views of r match some guard or some view of r matches several guards, one combination of a view and a rule is selected by the scheduler"; the action is executed in the frame of the matched view | the rule is a function of the **class** of the view under D4; the frames realising the canonical view are exactly the legal scheduler choices, and `sim.py:20–21` reports `AMBIGUOUS` unless all of them give the same physical move. `model.py:50–60` computes the same thing as "the directions fixed by the stabiliser of the view" | yes |
| towers | allowed (their own Algorithm 4 uses the towers {W,B} and {W,W,B}, and its terminal configuration is a 3-robot tower) | `M(self)` is the multiset on the robot's own node, so towers are visible; `alg3c.py` and `alg32.py` build towers deliberately | yes |
| robots on one node act by their own colour | "Each robot sees its own colour c_r" | `core.py:26` / `model.py:43` put the robot's own colour in the view, and the rules branch on it (`alg3c.py` rules 4/6/7, `main2.py` rule 6) | yes |
| "enabled" | "If some view of robot r matches a guard in some rule, we say r is enabled" | the code treats a *null* action ("stay, keep colour") as **no rule**, i.e. not enabled (`sim.py:25`, `model.py:98`) | see §3.1 |
| terminating exploration | "1) every node is visited … 2) there exists a suffix of E such that no robots are enabled" | `sim.py:29` (`OK` iff all nodes visited and nothing enabled) and `model.py:124` (same) | yes |
| initial configuration | "A solves P if there exists an initial configuration C₀ …"; all their algorithms start from a designated formation at a corner | `alg3c.INIT = M(0,0), A(1,0), B(2,0)`; `alg32.INIT = K(0,0), W(2,0), K(3,0)`; both are corner formations | yes |
| robot memory | only the light; no other memory, no identifiers | the rule tables are functions of the view alone; no state is carried between rounds | yes |

Two points where the code is *stronger* than the paper's literal wording, in the direction the
reports need:

1. **Null actions.** The paper's execution definition (`C_j ≠ C_{j−1}`) makes a rule set that
   contains a null-action rule ill-defined: the robot is "enabled" but the configuration cannot
   change. The code therefore reads every "stay, keep colour" entry as *no rule*, which is the
   convention `grid-three-robots.md` §1 states explicitly ("A robot is enabled if a rule changes
   its colour or position") and the one the referee demands for `grid-two-robots.md`
   (`grid-two-robots-review.md` §3.2, edit E7). Under this convention the two terminating claims
   are well-formed; under the literal reading they are not. This is a **documented modelling
   decision, not a bug**, but it must be stated once, in the model section of
   `grid-two-robots.md`, which currently does not do it (§3.1 below).

2. **Rule tables as functions of view classes.** A table keyed by the canonical representative is
   equivalent to the paper's guard/action set *provided* the null-action convention above is used
   (the views that match a guard are then exactly the frames realising the representative). The
   two referee simulators check this in two different ways. `search/grid/review/indep_sim.py`
   keeps the same "class representative" semantics but canonicalises differently (the
   lexicographic **maximum** of the `repr`, against `core.py`'s minimum key) and adds an
   explicit equivariance test (`rule(g·v) = g·rule(v)` for every view and every `g ∈ D4`); it
   reports 0 views where the two rule tables differ and 0 equivariance violations.
   `search/grid2/review/indep_alg32.py` uses the paper's **literal** semantics instead: all 8
   frames of a robot are matched against **all** rules, conflicts are reported, and the
   physical outcomes of the 8 frames are collected; it reports 0 conflicts and 0 branchings.
   Both therefore confirm the authors' reading of the model.

---

## 2. Issues, file by file

### 2.1 `search/grid/sim.py` — MINOR ISSUE

* `sim.py:11` initialises `seen=set()` and the initial configuration is **never** put into it.
  A cycle that returns to the start is therefore detected one round late (`sim.py:32`); the
  verdict is still `LOOP`, so no claim changes, but the round number in the message is off by
  one for that case.
* `sim.py:32` `if conf in seen or t>maxsteps: return ('LOOP',t)` conflates "the run exceeded
  `20mn+100` rounds" with "the run is cyclic". For the algorithms in scope the cap is never
  reached (the longest run is `2mn−4` rounds), so this never fires; but a future run that is
  merely slow would be reported as a loop.
* `sim.py:21` is the important check and it is correct: the physical move is computed under
  **every** frame that realises the canonical view, and the run is rejected unless they all
  agree. This is the precise implementation of "the scheduler picks the frame".

### 2.2 `search/grid/alg3.py` — MINOR ISSUE

* `alg3.py:23` and `alg3.py:58` choose a direction by taking the **first** candidate of a
  filtered list (`[... ][0]`) instead of asserting that the candidate is unique. If two
  candidates existed the rule would silently pick one in the canonical frame; `sim.py` would then
  report `AMBIGUOUS` (the frames would disagree), so the failure mode is loud, not silent.
  On every grid up to 12×12 no such ambiguity occurs (`bad 0`).
* `alg3.py:19–20`: `others=list(me); others.remove(own); o=others[0]` — `o` is dead code
  (`remove` deletes only the first occurrence, which is correct for the 2-robot towers this
  variant uses).
* This file is only used for the statement "the 8-colour variant also works on all grids from
  2×2 up" (`grid-three-robots.md` §4.4), which I confirmed.

### 2.3 `search/grid/gait.py` — NOT RUN (static review only)

The DFS is exponential: `gait.py 3 3 4` produced no output in 40 s. It is named only in the
file list of `grid-three-robots.md` §7 and carries no claim. Static review:

* `step_options` builds the rule table lazily, keyed by the canonical view, and only ever
  assigns an action to a direction that `core.allowed_dirs` certifies is frame-independent
  (`core.py:42–47`), so the gaits it finds are genuinely deterministic.
* `dfs` detects a translation by re-normalising the configuration and comparing offsets
  (`gait.py:36–45`); the offset bookkeeping is right.
* `symmetric` (`gait.py:29–33`) prunes configurations fixed by a non-identity D4 element, which
  is the "the side of the sweep is lost" argument.
* The DFS is sound but impractical; it is superseded by `geogait.py`, which the report does cite.

### 2.4 `search/grid2/model.py` — MINOR ISSUE

* `model.py:96–97` computes the target node of a move **without checking that it is inside the
  grid**. The safety net is `actions()` (`model.py:46–60`), which filters wall directions, and
  both `main2.py:82` and `alg32.py:36` assert that every action actually used lies in
  `actions(view, 2)`. So an illegal move cannot occur in the shipped algorithms; but if one
  ever did, the simulator would report it as `STOP` with an off-grid node in the visited set
  (`model.py:124`) rather than as an error. A one-line bounds check in `step` would make the
  failure mode explicit.
* `model.py:43` returns the canonical view as `(own, M(self), best)` with `best` the minimum over
  the 8 symmetries of the four neighbour keys. The comparison `v < best` is between tuples of
  count-tuples and `NONE_KEY = (99,)`; for `C = 1` the count-tuples are 1-tuples and so is
  `NONE_KEY`, so the order is still total; for `C ≥ 2` walls sort last. Correct.
* `view_of` returns the realising frames and `actions` recomputes the stabiliser from the
  canonical view; the two agree (the frames realising `best` are exactly the `g` with
  `nb[g[i]] = nb[i]`).
* `actions_amb` (`model.py:63–78`) returns, for each direction, the whole orbit
  `{ g(d) : g ∈ Stab(λ) }`. This is exactly the adversary's choice set that
  `proof/grid-one-colour.md` §1 (lines 71–73) and `proof/grid-one-colour-closure.md` §1 (line 91)
  say they take from this file, so the convention those two reports rely on is implemented as
  advertised.
* **But one citation is imprecise.** `proof/grid-one-colour-closure.md` §1 (lines 88–91) writes
  "we adopt the convention that a rule never points into a wall and that a robot whose prescribed
  direction is a wall simply stays. (This is the convention of `search/grid2/model.py`.)"
  `model.py` does not implement the second half of that sentence: `actions`/`actions_amb`
  (`model.py:56–57`, `model.py:70–72`) merely *exclude* wall directions from the enumeration of
  legal actions, and `step` (`model.py:96–97`) has no bounds check, so a rule that *did* point
  into a wall would move the robot off the grid rather than make it stay. The two one-colour
  reports use this convention analytically (they enumerate the scheduler's choices with
  `actions`/`actions_amb`, where the exclusion is exactly right), so no claim of theirs is
  affected; but the parenthetical citation should be reworded (or `model.py` given the bounds
  check of §2.4, which would then implement the convention literally).

### 2.5 `search/grid2/alg32.py` — OK, one docstring slip

* `alg32.py:3` says "the 5 extra views below (found by gadget.py)"; `EXTRA` (`alg32.py:13–21`)
  has **7** entries, of which `g6 = (W, w, E, E, E, E) → (W, 0)` is a null action, so **6 are
  effective**. The report says "6 extra views" (`grid-two-robots.md` §4.2), which is the right
  number; the referee's edit E8 asks for exactly this fix in the code. The 7 entries are
  literally gadget solution #1 from `gadget.py` (I compared them view by view: identical, same
  actions), so the claim "found by `gadget.py`" is correct.
* The algorithm is deterministic: `alg32.py:36` asserts `Alg().get(v) in actions(v, 2)` for every
  view used, i.e. every direction is fixed by the stabiliser of the view. The assertion holds on
  all 756 valid grids.
* I checked the hand-over table of `grid-two-robots.md` §4.2 against a trace of the real
  algorithm (4×4 grid, `alg32.INIT`):

  | report row | configuration before | trace (my run) | match |
  |---|---|---|---|
  | t | K(0,0), K(1,0), W(2,0) | t=2 | ✔ |
  | t | leader turns W, steps east to (1,1); follower moves up to (1,0) | t=3: K(0,0), W(1,0), W(1,1) | ✔ |
  | t+1 | K(0,0), W(1,0), W(1,1) → K(0,0), K(1,0), K(1,1) | t=3 → t=4 | ✔ (the report's "the corner K and the robot at (1,0) swap" is realised by the code as *no move at all* plus a recolour; the resulting configuration is identical because both robots are K) |
  | t+2 | the robot at (1,0) turns W and steps south; the robot at (1,1) turns W | t=4 → t=5: K(0,0), W(1,1), W(2,0) | ✔ |
  | t+3 | the robot at (2,0) turns K and steps east | t=5 → t=6: K(0,0), W(1,1), K(2,1) | ✔ |
  | t+4 | a normal descent of column 1, marker K at (0,0) | t=6 → t=7: K(0,0), W(2,1), K(3,1) | ✔ |

  The table is accurate as a table of configurations; only the word "swap" describes the code
  differently (and harmlessly).

### 2.6 `search/grid2/gadget2.py` — NOT RUN; MINOR ISSUE in the report's attribution

`gadget2.py 4` did not finish within 60 s; `gadget2.py 3` returned `solutions 0`. The report
writes "`gadget.py` / `gadget2.py`. DFS for the column-0 hand-over: 4 solutions at depth 4,
found in 2 s" (`grid-two-robots.md` §5). The "4 solutions at depth 4" is **`gadget.py`'s**
output (`gadget.py 4` → `solutions 4`, in 0.3 s here); `gadget2.py` is a *different* question
(a gadget that must work simultaneously on a 12×12 and a 12×2 grid) and I found no solution at
depth ≤ 3. The sentence should attribute the number to `gadget.py` only, and should say that
`gadget2.py` found nothing (which is consistent with the report's own caveat that the 2-colour
algorithm does not cover m×2 grids).

`gadget.py` itself is OK: the search is done on a 12×12 grid (`gadget.py:15`) while the robots
are confined to a 6×4 box (`gadget.py:53`). I checked that this restriction is harmless for the
result that is used: the hand-over views only involve rows 0–2 and columns 0–1, so they are the
same on every grid with m ≥ 4 and n ≥ 3 — and they are *not* the same when n = 2, which is
exactly why `alg32.py` fails on the m×2 grids (the robot at (1,1) then sees the east wall).

### 2.7 `search/grid2/col0.py` — NOT RUN (static review); one dead condition

* `col0.py:64`: `if res[0] != 'UNSAT' or True:` — the condition is always true; the `or True`
  is a leftover. It only makes the script noisier.
* The SAT encoding is right: one action per view (`add_clause(ids)` plus pairwise
  at-most-one, `col0.py:28–29`), the main-phase views pinned by a unit clause
  (`col0.py:30`), and the counterexample clause "not all the used views keep their action"
  (`col0.py:44`) is a sound generalisation because the run is determined by the actions on the
  views it used.
* A blocking clause that contradicts a pinned main-phase view makes the instance UNSAT, which
  is the correct outcome.
* The script is a long search by design and supports no claim (`grid-two-robots.md` §5 says so
  explicitly), so I did not run it to completion.

### 2.8 `search/grid2/cegar.py` — OK (partial)

The CEGAR loop is correct: lazily created views, exactly-one-action constraints, a
counterexample clause over the views used in the failing run, and the failing grid moved to the
front of the list. I ran `cegar.py 3 '0,0,0;1,0,1;2,0,2' 3x3 --maxit 300`, which returned
`MAXIT (300, 128, 172, 0.04)` — i.e. after 300 iterations it has 128 views and 172 clauses and
still no solution for the 3×3 grid with 3 colours, consistent with the report's "it did not even
finish the 3 × 3 grid with 3 colours". I did **not** reproduce the report's "116 000 iterations"
figure (that needs a long run and supports no claim).

### 2.9 `search/grid2/verify2.py` — OK, but it does not check the shipped algorithm

`verify2.py` combines `main_views()` with the *solutions found by `gadget.py`* and simulates them
with two candidate starts. Its output shows that only 2 of the 4 gadget solutions work with the
shipped start, and that the other candidate start fails with `NEW` (a view outside the table):

```
0 ((0, 0, 0), (1, 0, 0), (2, 0, 1)) [(4, 4, 'NEW', (0, (1, 0), (0, 0), (0, 1), (99,), (1, 0)))]
0 ((0, 0, 1), (2, 0, 0), (3, 0, 1)) ALL OK
1 ((0, 0, 1), (2, 0, 0), (3, 0, 1)) [(4, 4, 'STOP', 25)]
```

This is not a bug: `alg32.py` carries its own hard-coded `EXTRA` table (which is gadget solution
#1) and that table is verified on all 756 valid grids. But `verify2.py` is not cited by any
report, so it is easy to misread as a check of the published algorithm. If it is kept, its
docstring should say that it explores *candidate* gadgets, not the shipped one.

### 2.10 `search/grid/review/indep_sim.py`, `run_review.py`, `trace.py` — OK

`run_review.py 3 12` output:

```
text-rules: 120 grids, failures=0, branching states=0, distinct view classes=37, 0.4s
alg3c-table: 120 grids, failures=0, branching states=0, distinct view classes=37, 0.4s
views where text rules and alg3c differ: 0
equivariance violations text: 0  alg3c: 0
rounds (3, 3) 14 ... (12, 12) 284
```

which confirms the referee's report: the rule table re-implemented from the *prose* of
`grid-three-robots.md` §4.1 and `alg3c.py` agree on every view class, every move is
frame-independent (0 branching states), and the round count is `2mn − 4`
(3×3 → 14, 12×12 → 284). `trace.py 4 4` prints the expected descent/swap/ascent of the 3-colour
algorithm.

### 2.11 `search/grid2/review/indep_alg32.py`, `lemma_check.py`, `run_large.py` — OK

* `indep_alg32.py 16` → 221 grids, 26 failures, **all** of them the excluded 2×n and m×2 grids
  (13 + 13); 0 branching, 0 rule conflicts. Restricted to the valid grids (m ≥ 4, n ≥ 3, and
  3×n with n ≥ 4) up to 24×24: 483 grids, 0 failures, **23 enabled view classes** — exactly the
  number `grid-two-robots.md` claims.
* `run_large.py` → 60×60 OK with terminal round 7196 = 2·60·60 − 4, and 100×5, 5×100, 3×100,
  100×3, 41×77, 77×41, 4×3, 3×4, 4×100, 100×4 all OK with 0 branching.
* `lemma_check.py` → L1: 29 358 placements, 0 mismatches; L2: 195 450 pairs, 400 exceptions,
  0 others; L3: 5 184 starts, 0 failures — matching the referee's report.

### 2.12 `search/grid2/lemmas.py` — OK

The three checks implement exactly the statements of Lemmas 1–3:

* L1 (`lemmas.py:26–66`): the deterministic world directions are computed from the stabiliser of
  the view (`model.actions`), and compared with the closed-form prediction of Lemma 1
  (`lemmas.py:37–50`): interior + adjacent → {stay, u, −u}; side + adjacent along the wall →
  all directions; side otherwise → {stay, −w}; corner + adjacent → all directions; otherwise
  {stay}. The expected function also matches the *shape* of Lemma 1 in `grid-two-robots.md`
  §4.1 line by line. The check is colour-sensitive (it loops over colour pairs) but, as the
  referee notes, the stabiliser only depends on the wall/empty/occupied pattern, so 2 and 3
  colours cover every k.
* L2 (`lemmas.py:68–93`): off-boundary pairs with s ≥ 2 on 5 ≤ m, n ≤ 12; the only failures are
  the stated exception (one robot on an inner corner, the other diagonal to it): 4 per grid,
  256 in total. ✔
* L3 (`lemmas.py:95–129`): the greatest fixed point inside the ball of radius 3, with the move
  orbits of a lone robot (all four neighbours / the inward step + the along-wall orbit / the two
  corner neighbours). 900 starts, 0 failures. ✔

### 2.13 `search/grid/geogait.py` — OK

`geogait.py 3 7` → `states 4802 nontrivial SCCs 25 translating SCCs 0`, exactly the report's
numbers. The reasoning behind the code is the right one and I checked it:

* `allowed` (`geogait.py:14–19`) returns, for a robot with occupied neighbours only on one
  axis, the moves along that axis plus "stay", and for a robot with occupied neighbours on both
  axes, all moves. That is exactly the set of directions fixed by the stabiliser of the view
  **in the most permissive case** (all colours distinct, so that no symmetry of the pattern
  extends to a symmetry of the coloured view). Since the generic-colour case gives the *largest*
  set of deterministic moves, a negative result in this model transfers to every colour count —
  which is what `grid-three-robots.md` §3 claims ("with any number of colours").
* A robot with no occupied neighbour can only stay (`geogait.py:17`) ✔ (the report says so).
* Collinear configurations are excluded (`geogait.py:21–22`), which is the report's "a collinear
  trio is mirror-symmetric about its line".
* The bound "spread at most 7" comes from `D`: the successor is rejected when its normalised
  shape has a coordinate > D (`geogait.py:28`). The report states this limit (Section 6).
* The SCC analysis detects a net translation as an inconsistent potential; the sign convention
  for the displacement is the opposite of the world's, but only "zero vs non-zero" is used, so
  the test is correct.
* `geogait.py 4 7` → 13 translating SCCs, one of them the 2×2/staircase square, confirming the
  report's "the same search finds translating gaits for 4 robots".

---

## 3. Issues in the reports that the code exposes (not code bugs)

### 3.1 The "null action = no rule" convention must be stated in the model section

Both reports rely on it, and `grid-two-robots.md` §1 does not say it (it says only "Eventually
no robot is enabled", which is the paper's wording and, read literally, would make the
2-colour algorithm non-terminating because its final {W,W,K} tower matches a guard with a null
action — `main2.py:33–34`, `sum(me) == 3 → (own, 0)`). The referee already asks for this
(`grid-two-robots-review.md` §3.2, edit E7: "State all 'stay' items as 'no rule'"). It should be
stated once, explicitly, in the model section of both reports.

### 3.2 `grid-two-robots.md` says the 23 enabled views are "listed" in §4.2 — they are not

Result bullet (B) says "The algorithm has 2 colours and 23 enabled views (Section 4.2, where
they are listed; code `search/grid2/alg32.py`)". The count is right (I measured 23), but §4.2
does not list them and `alg32.py` prints only `bad 27 views 39` (39 = all used views, including
no-ops). This is the referee's edit E6. The table can be produced with the two-line snippet in
§2.5 above.

### 3.3 `grid-two-robots.md` §5 attributes "4 solutions at depth 4" to `gadget2.py` as well

See §2.6: the number belongs to `gadget.py`; `gadget2.py` finds no solution at depth ≤ 3 and was
not run at depth 4.

### 3.4 `grid-two-robots.md` §5: "Total compute was about 3 CPU-hours"

The referee's edit E13 already flags this against the standing 10-CPU-minute rule of
`AGENTS.md`; the main session should confirm whether the round-2 budget covered it. (Not a
code issue, but it belongs in the report's caveats.)

### 3.5 `grid-one-colour-closure.md` §1 attributes to `model.py` a convention it does not implement

See §2.4: the report writes "a robot whose prescribed direction is a wall simply stays. (This is
the convention of `search/grid2/model.py`.)", but `model.py` only *excludes* wall directions
from the enumeration of legal actions and has no bounds check in `step`. The one-colour reports
use the convention analytically, so no claim of theirs changes; the parenthetical should be
reworded, or `model.py` should be given the bounds check so that it implements the convention
literally.

---

## 4. What I did not do

* I did not run `gait.py` to completion (exponential; 40 s alarm) — reviewed statically.
* I did not run `gadget2.py` at depth 4 (60 s alarm) or `col0.py` to completion (long by
  design) — reviewed statically.
* I did not reproduce `cegar.py`'s "116 000 iterations" figure, nor the 40×40 sweeps of the two
  referee simulators (I ran 16×16 and 24×24, plus the large grids).
* I did not attempt to verify the *mathematical* claims of `grid-two-robots.md` Theorem 1
  (Lemmas 4–6 and the assembly): they are hand proofs and the reports say so; only the
  machine-checked local lemmas were re-run.
* I changed nothing in the repository. `git status --porcelain` shows the same pre-existing
  modifications that were there before this review.

---

## 5. Verdict

**No bug found.** The two independent simulators (`search/grid/core.py`+`sim.py` and
`search/grid2/model.py`) implement the Nagahama–Ooshita–Inoue model of terminating grid
exploration faithfully: FSYNC, φ = 1 (own colour + multiset of the own node + multisets of the
4 neighbours, `⊥` for a wall), no common chirality (8 D4 frames, scheduler picks one per robot
per round), towers allowed, a designated corner start, and "terminating" = every node visited
and no robot enabled afterwards. Every number quoted in the computer-check sections of
`proof/grid-three-robots.md` and `proof/grid-two-robots.md` that I could re-run reproduced
exactly, and the two referee simulators agree with the authors' code on every view class.

The code issues found are five minor ones (a one-round-late cycle detection and a conflated
`LOOP`/timeout verdict in `sim.py`; two non-unique direction picks in `alg3.py`; a missing
bounds check in `model.py`'s `step`; a dead `or True` in `col0.py`) plus one docstring slip
(`alg32.py` says "5 extra views" where there are 7 entries / 6 effective). None of them can
change a stated result; all of them would be caught by the existing assertions except the
bounds check, which is defence in depth. Four points in the *reports* should be fixed (§3):
the null-action convention in `grid-two-robots.md` §1, the missing list of the 23 enabled
views, the attribution of the gadget's "4 solutions at depth 4", and the `model.py` convention
cited by `grid-one-colour-closure.md`.
