# Referee report: `ring-exclusive-multiple-3.md`

Report refereed: `proof/ring-exclusive-multiple-3.md`, with its code in `search/ring-exclusive/`.
The referee's own scripts are in `search/ring-exclusive/review/`; `README.txt` there lists them.
The referee used about 2.5 CPU-minutes on one core.

## Verdict

**The mathematics is correct. The novelty claim needs a fix.**

- **Lower bounds (Lemmas A and B).** Correct, in the model of Blin et al. (BMPT10).
- **Crawl-5.** I re-implemented it from the report's text alone and model-checked it under
  ASYNC. It is correct for every $n$ I checked: $11 \le n \le 39$ with $\gcd(n, 5) = 1$.
- **Compression lemma.** It is sound, and the C code computes what the lemma needs.
- **Literature.** The report says the upper bound "appears to be new". That claim must be
  weakened. Two published results together very probably already imply that 5 robots suffice
  from every aperiodic tower-free start:
  - D'Angelo, Navarra and Nisse, *Distrib. Comput.* 30 (2017) (DNN17), Theorem 3;
  - Ring Clear of D'Angelo et al., *Algorithmica* 2015 (DDNNS15), Theorem 6.

  The report dismissed DNN17 for the wrong reason, and had not read it (see E1).
- **What remains.** The theorem "minimum = 5 for $3 \mid n$, $n \ge 12$, $5 \nmid n$" stands. It
  is best presented as follows:
  - the first explicit statement of the answer;
  - with a self-contained algorithm;
  - with a machine-checked proof for all $n$;
  - one that closes the survey's question;
  - not as the first algorithm of its kind.

## 1. Model (task 1)

These points were checked against the 2010 report of Blin et al. and against the survey file
(`oblivious-exploration.json`, variant `ring-exclusive-perpetual`).

- **Scheduler.** CORDA with instantaneous moves; the scheduler is fair. A robot may move on an
  outdated snapshot. The adversary chooses the orientation, and may change it between
  activations. The report states all of this correctly (§1).
- **Goal.** "Each robot visits infinitely many times each node", together with exclusivity on
  nodes and edges. The survey has the same goal, and so does DDNNS15 (p. 3). This per-robot
  reading matters: Lemma B for even $n$ would fail under the weaker goal "every node is visited
  by some robot".
- **Starts.** "From every tower-free configuration" includes symmetric and periodic starts, as
  the survey statement says. The report reads it correctly.
- **SSYNC and FSYNC.** These executions are ASYNC executions, so the direction of the
  implications in §1 is right.

## 2. Lower bounds (task 2)

### Lemma A (evenly spaced robots, $k \mid n$, $k < n$)

The lemma is correct.

- The robots are evenly spaced, so the spacing $n/k \ge 2$ and every gap is at least 1.
- All views are equal and symmetric, so the scheduler picks every direction.
- All robots move clockwise, then all counterclockwise. Every target is empty, and the
  configuration stays evenly spaced.
- So each robot sees only 2 nodes.

This schedule is a valid FSYNC schedule, hence a valid ASYNC one. In the interleaved
(instantaneous-move) reading, the order of the moves within a round does not matter, because
every target is empty when the robot reaches it.

### Lemma B (even $k$)

The lemma is correct.

- **Twins always move together.** No robot lies on the axis, so every robot has a distinct
  twin. Twins have mirrored views, so the algorithm makes them both move or both stay. When a
  view is itself symmetric, the scheduler mirrors the chosen direction. Under FSYNC both twins
  are activated. So the configuration stays $\sigma$-symmetric for as long as exclusivity
  holds.
  - The brief asked whether the adversary can keep the symmetry when the algorithm moves "one
    robot only". It never has to: from a $\sigma$-symmetric configuration with nobody on the
    axis, the algorithm cannot single out one robot.
- **The axis node.** Entering the axis node $w$ means both twins enter it, which is a
  collision. In the interleaved ASYNC reading, the second robot to move moves onto an occupied
  node.
- **The axis edges.** Crossing an axis edge means the twins swap.
- **Even $n$.** The argument needs the per-robot goal, which is the model's (see §1).

The report says Lemma B is its own proof of a claim that Ilcinkas attributes to the DISC version
of BMPT10. The same argument also appears, for searching, in DNN17 §5 ("if $k$ is even and
there exists an axis of symmetry passing through an empty node … a synchronous execution …
either causes a multiplicity … or does not allow to search the edges incident to such a node").
Cite it.

### Other parts of the lower bound

- **Small rings.**
  - The cases $n = 3$ and $n = 6$ are correct.
  - $n = 9$ is correctly flagged as conditional on BMPT10.
  - Minor: for $n = 3$, $k = 1$ also follows from Lemma A.
- **Item 3 of the theorem.** "At least the smallest odd $k \ge 5$ with $k \nmid n$" is
  correct.

## 3. Independent re-implementation and ASYNC model check (task 3)

### How it was built

`review/rule.py` implements Rules 1–5 from §4.2 of the report, on nodes. I wrote it before
opening `algo5.py` or `word5.*`.

- I read Rule 3 as follows. From some robot $X$, read in some direction, the gaps are
  $(1, a_1, a_2, a_3, 0)$ with $a_1 = a_3 - 1$. The robot across the 0-gap then moves away from
  $X$.
- The checker flags the following anomalies:
  - several axis robots;
  - two different Rule 3 matches;
  - a palindromic chain in a configuration that is not symmetric;
  - a failure of S4;
  - a tie, or no candidate, in Rule 5.

`review/mc.py` is the ASYNC model checker.

- **State.** A state is the set of occupied nodes plus the set of pending moves $(u, v)$.
- **Look.** A robot without a pending move snapshots the current configuration and records a
  prescribed move. There is one branch per allowed direction.
- **Move.** Any pending move may execute.
- **What it checks.**
  - Collision: the target is occupied at the moment of the move. This also covers swaps and
    simultaneous moves, conservatively.
  - Deadlock.
  - Stale pending moves.
  - No cycle among states whose configuration is outside $\mathcal L$.
  - In $\mathcal L$: the rule fires as the crawl, and $\mathcal L$ is closed.
  - The crawl makes every robot visit all $n$ nodes.

### Results

The search starts from all $\binom{n}{5}$ configurations.

| $n$ | result |
|---|---|
| 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 38, 39 | **pass**: no collision, no deadlock, no stale pending move, no cycle outside $\mathcal L$, $\mathcal L$ closed, the crawl explores |
| 15, 20 | the only failures are the 3 (resp. 4) evenly spaced configurations. Rule 1 meets five axis robots there, as Lemma A predicts. Every other start converges safely |
| 7, 8, 9 | collisions (at $n = 9$, $\mathcal L$ is also not closed) |
| 10 | $\mathcal L$ is not closed |

At $n = 33$ my state count is **479,127**, exactly the number the report gives. My checker was
written independently, so this is strong evidence that both checkers explore the same ASYNC
semantics.

## 4. The compression lemma and the C code (task 4)

### The lemma

- **The tests.** Every test in the rule is one of:
  - an equality or order between gaps (symmetry, maximum, uniqueness of the maximum,
    lexicographic views, Rule 3's $a_1 = a_3 - 1$);
  - a comparison of one gap with $0$, $1$ or $2$.

  No test uses $n$, sums of gaps, or arithmetic beyond $\pm 1$. I checked each rule.
- **The offsets.** Along a progress path of at most 6 moves, the rule is evaluated after
  $t \le 5$ moves. Rule 3's un-move adds 1, so an offset is at most 6. At step 6 only
  membership in $\mathcal L$ and "$M > M(C)$" are tested, also with offsets at most 6.
- **The constants.** The facts that matter are therefore the signs of $g_i - g_j - c$ with
  $|c| \le 12$ and of $g_i - c$ with $c \le 8$. These are the report's constants.
- **The map preserves them.** The map sends the smallest value $v_1$ to $\min(v_1, 9)$ and caps
  each difference at 13.
  - A value $\le 8$ is unchanged.
  - A value $\ge 9$ stays $\ge 9$.
  - A difference of absolute value at most 12 is unchanged.
  - A difference of at least 13 stays at least 13.
- **Sums.** A word with $N \ge 7$ compresses either to itself or to a word of sum at least 13.
  So the family's restriction "sum $\ge 7$" loses nothing.
- **Constant words.** A constant word is the only periodic word with 5 robots, so
  $\gcd(n, 5) = 1$ is used only to exclude it. The family's "not constant" restriction is
  therefore right.

The lemma is sound.

### The C code (`word5.c`)

**What it checks.**
- The enumeration matches the family.
- `moves()` agrees with my independent `rule.py`:
  - on all **575,745** words of sum $2 \dots 34$ (`cmp_c.py`);
  - on **200,000** random words of the compressed family, with values up to 61 (`cmp_rand.py`);
  - with **0** differences.
- Completion (S2) is checked for both T-twins.
- Closure of $\mathcal L$ and the crawl move are checked.
- Progress is checked on the path through $I$. Skipping $I$ (SSYNC) gives the same
  configurations without $I$, and the axis robot's two choices are congruent.

**A blemish (E2).** The progress loop runs to `s <= 7`, but the compression is justified only
for 6 moves. A word that needed exactly 7 moves would be accepted unsoundly. No such word
exists: the reported maximum is 6.

**Runs.**
- I re-ran the code with `SMAX = 6`: it passes, with maximum 6, on 39,802,940 words.
- I re-ran it with larger caps, $v_1 \le 11$ and differences $\le 16$: it passes on
  106,634,420 words, again with maximum 6 (at the block $(7, 0, 0, 0, 0)$). This is
  `review/word5_caps.c`.

## 5. Safety under ASYNC (task 5)

The invariant in §4.3 is right: every pending move is one the rule prescribes in the current
configuration. It needs (S1) and (S2), and both are checked.

- (S1): the enabled set is a single robot, the axis robot, or a T-pair.
- (S2): after one twin's move, the only prescribed move is the other twin's same move. This
  holds for the block as well, through $h = (0,0,0,1)$.

Configurations with a single mover cannot carry stale moves. The explicit model check found
**zero** stale pending moves for every $n$ tested, which is the invariant itself, observed.

The convergence argument (§4.4) is also correct:
- the configuration with the largest $M$ that occurs infinitely often;
- the observation that $M(I) = M(T)$;
- determinism up to congruence.

## 6. Errors, gaps and fixes

**E1 (literature; significant).** Location: §2, the row for "D'Angelo, Navarra, Nisse, Distrib.
Comput. 2016", and the verdict "appears to be new".

- **What the report says.** It dismisses DNN17 because "clearing does not ask every robot to
  visit every node". That argues from the problem's definition, not from the algorithm.
- **What DNN17 actually does.** I read the HAL version (hal-01326473).
  - Its Search-Ring handles every aperiodic exclusive configuration with $4 < k < n - 2$,
    $n > 9$ and $(n, k) \ne (10, 5)$, symmetric ones included (Table 2, Theorem 3).
  - For odd $k$ it runs Break-Symmetry to reach an asymmetric configuration. It then applies
    "the algorithm of [14]", that is, of DDNNS15 (Search-Ring, lines 4–8).
- **What DDNNS15 proves.** The rigid-start algorithm of DDNNS15 is Ring Clear. Its Theorem 6
  says that Ring Clear "solves both the exclusive perpetual clearing and exploration problems"
  for $4 < k < n - 3$, $n > 9$, $(n, k) \ne (10, 5)$.
- **The consequence.** The composition, Break-Symmetry followed by Ring Clear, very probably
  already gives exclusive perpetual exploration with $k = 5$ from every aperiodic tower-free
  start for $n \ge 11$. That covers all starts when $\gcd(n, 5) = 1$, which is the report's
  upper bound. It is implicit, though: DNN17 never states exploration.
- **A doubt.** DNN17 has an inconsistency. Its pseudo-code header for Search-Ring says
  "$k \ge 6$", while its Table 2 and its text say $5 \le k$, that is, $4 < k$.
- **Fix.**
  1. Add DNN17 and DDNNS15 Theorem 6 to the table with this reading.
  2. Change the verdict to: "the answer 5 follows, implicitly, from DNN17 Theorem 3 combined
     with DDNNS15 Theorem 6, and from Ilc19 Lemma 1 with the even-$k$ argument. It is not
     stated anywhere. Our contribution is the explicit answer to the survey's question, an
     independent short algorithm, and a machine-checked proof for all $n$."
  3. Lower the "appears to be new" confidence accordingly.
  4. Also add DNN17's even-$k$ axis argument to the remark on Lemma B.

**E2 (code; harmless).** Location: `word5.c`, the progress loop `for (s = 1; s <= 7; s++)`.

- **Problem.** The loop accepts 7-step paths, but §4.5 justifies only 6.
- **Fix.** Use 6. It passes, and so does a run with larger caps (see §4). Mention both runs in
  §5 of the report.

**E3 (wording; minor).** Location: §4.5, "The un-move in rule 3 adds one more step, which is
still within the 6 counted".

- **Fix.** Say precisely why: the rule is evaluated only after $t \le 5$ moves, and the step-6
  configuration is tested only for membership in $\mathcal L$ and for $M$.

**E4 (wording; minor).** Location: §4.4, "the largest gap is $N - H \ge 4$".

- **Problem.** This needs $N \ge 7$, that is $n \ge 12$. §0 claims $n \ge 11$.
- **Fix.** Say that $n = 11$ ($N - H \ge 3 > 2$) is covered by the explicit check.

**E5 (minor).** Location: §0, "an independent explicit ASYNC model check".

- **Problem.** It was written by the same author.
- **Fix.** Say "a separate". The present review supplies a truly independent check, with the
  same state counts.

**E6 (minor).** Location: §4.1, small rings, $n = 3$.

- **Fix.** $k = 1$ also follows from Lemma A.

## 7. Literature verdict (task 6)

**How I searched.**
- I re-ran web searches for 2016–2026 work.
- I listed the Semantic Scholar forward citations of BMPT10 (57 works).
- Nothing after 2019 addresses exclusive perpetual ring exploration from symmetric starts with
  oblivious robots. The later works are about:
  - grids (Optimal asynchronous perpetual grid exploration, SSS 2024 and TCS 2026);
  - myopic or luminous robots (SN Computer Science 2025, and others);
  - formal verification;
  - pinwheel scheduling.

**What answers the question.** The only works that bear on the answer are DNN17 and DDNNS15, as
explained in E1. Neither states the answer for $3 \mid n$, and the survey's question is open in
the survey's own sense, which is "explicitly settled".

**Verdict.**
- The explicit result is **not published**: confidence about 80%.
- The 5-robot upper bound is **essentially implied** by DNN17 combined with DDNNS15: confidence
  about 70%. The doubts are the $k \ge 6$ header and the fact that I did not check DNN17's
  Phase-1 proofs.
- The lower bound is folklore: Ilc19 Lemma 1, plus the even-$k$ symmetric argument (BMPT10 DISC
  as quoted by Ilc19, and DNN17 §5).

**Could not access:** the DISC 2010 LNCS text of BMPT10; the ICDCN 2014 version of DNN.

## Summary

- **Correct with fixes.** The theorem (minimum 5 for $3 \mid n$, $n \ge 12$, $5 \nmid n$; at
  least 7 when $15 \mid n$) is right, and its proof is sound.
- **Independent check.** I re-implemented Crawl-5 from the text, and checked it under ASYNC
  model for every $n$ in 11–39 with $5 \nmid n$. My state counts match theirs.
- **C code.** The C rule matches mine on about 776,000 words. The compressed check passes with
  the step bound tightened to 6 and with larger caps.
- **The main fix is to the literature.** D'Angelo–Navarra–Nisse 2017 (Search-Ring) combined with
  DDNNS15 Theorem 6 (Ring Clear explores) very probably already implies the upper bound
  implicitly. The report must cite this and recast its contribution as an explicit, independent
  and machine-checked answer.
