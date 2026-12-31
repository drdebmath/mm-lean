# Crash-tolerant terminating ring exploration with two crashes: five robots and three colours

**Question.** With $f+3 = 5$ robots, FSYNC, visibility $\varphi = 1$, no chirality, and at most
$f = 2$ crashes, how many colours does *terminating* exploration need? The lower bound is
$\lfloor (f+2)/2\rfloor + 1 = 3$ (`proof/crash-terminating-colours.md`, Theorem C).

## 0. Status

**Refereed** (`proof/crash-terminating-f2-review.md`, 22 October 2026; scripts in
`search/crash-f2/review/`). Corrections E1–E6 applied (§8).

| Item | Statement | Status / confidence |
|---|---|---|
| **Algorithm CAT3** | 5 robots, 3 colours, 30 rules (§4). From a fixed 5-node start it explores and terminates on every ring with $n\ge 6$, under every schedule of at most 2 crashes. Crashes may happen at any round, in either phase (before Look, or between Compute and Move). "Terminates" means that eventually no **correct** robot is enabled and every node has been visited. The worst case is $4n-14$ rounds (measured by the referee for $6\le n\le140$). | **Exhaustively machine-verified for $6\le n\le 42$** (ours, §5.1) **and for $6\le n\le 140$** (the referee's independent C simulator `review/refring.c`). For $n=5$ it fails with two crashes, though it tolerates one. |
| **All $n\ge 6$** | Same statement for every $n$. | **Computer-assisted proof for $n\ge 22$, plus the exhaustive runs below that** (§5.2–5.3). Our size-independent certificate `allsizes.py` covers the start phase, the independent phase, liveness, and 4237 of the 4678 meeting cases. The referee's `lap_check.py` closes the other 441 (turn-back) cases: in each, an intact pair walks once around an empty, already-visited arc and then stops at its 23 possible arrival configurations. **Remaining doubt:** phases 1–3 of `allsizes.py` were read by the referee but not re-implemented independently. Confidence ≈93%. |
| **Consequence** | $c_T(2)=3$: three colours are necessary and sufficient for $f+3$ robots and $f=2$. | ≈93%, as the previous row. Necessity is Theorem C. |
| **Strict reading** | "No robot at all, crashed robots included, is enabled." | **Fails** for CAT3. In some final configurations a *crashed* robot's view matches a rule. We did not try to repair this (compare R4 for $f=1$). |
| **General $f$** | A two-team reduction (§4.6) shows what would give $c_T(f)\le\kappa$ in general. | Open. Only $f\le 2$ is instantiated. |

So the extra colour of [Ooshita2024Crash] §5 is again **not** needed at $f=2$. The answer matches the lower bound of Theorem C exactly.

---

## 1. The model

The model is that of `proof/crash-terminating-f1-two-colours.md` §1 ([Ooshita2024Crash] §2 on top
of [Ooshita2022Ring] §2).

- **Ring and robots.** Anonymous unoriented ring of $n$ nodes; no chirality; $n$ unknown.
  $k=5$ robots with lights of 3 colours $\{0,1,2\}$; the light is the only memory.
- **View** ($\varphi=1$, strong multiplicity detection). A robot sees three things: its own colour,
  the multiset of the other colours on its node, and the multisets on its two neighbouring nodes,
  up to reflection.
- **Guards.** A guard $(L,(X)S,R)$ matches when the own colour is $X$, the other robots on the node
  are exactly $S$, and the neighbouring nodes hold exactly $L$ and $R$, in either orientation.
  "←" moves towards the side that holds $L$, and "→" towards $R$.
- **Symmetric views.** No rule of CAT3 moves a robot whose view is symmetric, so no adversarial
  direction choices arise.
- **Towers.** Towers are allowed, as in Algorithm 2 of [Ooshita2022Ring].
- **FSYNC.**
- **Crashes.** At most $f=2$ robots crash, at any time. A robot can crash before Look, which means
  no action from that round on. It can also crash between Compute and Move: it takes its new colour
  but does not move. A crash between Look and Compute is the same as the first kind, and a crash
  after Move is the first kind at the next round. Crashed robots stay visible and look like correct
  ones.
- **Start.** The algorithm chooses the start, as in all three papers.
- **Goal.** Every node is visited, and from some time on no correct robot is enabled. This is the
  reading of the f1 report and of the brief. The strict reading of Def. 2 of [Ooshita2022Ring] is
  discussed in §6.

## 2. The literature

| Paper | Model | Result | Answers our question? |
|---|---|---|---|
| Ooshita, Tixeuil, Inf. Comput. 2022 (arXiv 1805.03965) | ring, $\varphi=1$, no faults | terminating: 3 robots, 2 colours (FSYNC) | No: no crashes. |
| Ooshita et al., OPODIS 2024, LIPIcs 12 | ring, FSYNC, $f$ crashes, perpetual | $f+2$ robots, $3f+2$ colours. §5 poses the terminating question ("one extra robot and colour suffice", no proof). | No: poses it. |
| Ooshita et al., CANDAR-W 2025 (IEEE 11318901) | same, perpetual | $(6f+3,1)$, $(4f+2,2)$, $(2f+2,O(\log f))$ | No: perpetual only. |
| Ooshita, Inf. Comput. 2023 | $\varphi\ge2$, no faults | – | No. |
| ours: `crash-terminating.md` | same, terminating | $f+2$ robots impossible; one colour impossible | gives the frame |
| ours: `crash-terminating-colours.md` | same | $c_T(f)\ge\lfloor (f+2)/2\rfloor+1$, so $c_T(2)\ge3$ | the lower bound matched here |
| ours: `crash-terminating-f1-two-colours.md` | same, $f=1$ | $c_T(1)=2$ (PAIRS) | $f=1$; notes that PAIRS fails for $f=2$ |

**Search, 22 October 2026.** One extended web search ("crash faults terminating ring exploration
luminous robots minimum colors f+3 robots"). It returned only the papers above:
[OPODIS 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.OPODIS.2024.12),
[CANDAR-W 2025](https://ieeexplore.ieee.org/document/11318901/),
[arXiv 1805.03965](https://arxiv.org/pdf/1805.03965) and
[Inf. Comput. 2023](https://www.sciencedirect.com/science/article/abs/pii/S0890540123000378).
The earlier, more thorough checks (OpenAlex forward citations, arXiv API) in the reports listed
above found nothing either.

**Verdict.** No published answer is known to us (confidence ≈85%). We could not access DBLP (bot
check), the Semantic Scholar API (rate limited), Google Scholar, or late-2026 proceedings.

## 3. Method

### 3.1 Why the design must be "two teams, 2 + 3"

This section is design motivation only, not a theorem.

The adversary of Theorem C looks at a time of the **fault-free** line execution with a gap of
at least 12. It keeps one robot on one side and two robots **of the same colour** on the other
side, and crashes the rest at that single instant, before Look.

1. The proof of Theorem C works at any such time, not only the first. So with $\kappa=3$, in the
   fault-free execution each side of every long gap must have pairwise distinct colours. Each side
   then has at most 3 robots, and the split is 2 + 3.
2. Crash one robot on each side. Heuristically, the single survivor of the 2-side cannot travel:
   Lemma C confines it only if nobody comes near, so this is a motivation, not a consequence. So
   the 3-robot team should keep travelling after losing any one member. Tolerating a crash at any
   time and in either phase is required by the problem itself, not by Theorem C.
3. Crash two robots of the 3-side. Then the 2-side must travel.

The gait enumeration (`gaits.py`) and the mirror filter (`mirror.py`) below are design aids
under ad hoc criteria. They are not used for correctness.

This suggests the following design. Team A is a G–W-style **pair** walking one way. Team B is a
**3-robot team** walking the other way, and it must survive any single crash. Whichever team is
still mobile sweeps the far arc and stops at the other team's remnant. This is the idea of PAIRS,
but with one team made crash-tolerant.

### 3.2 The 3-robot team: a caterpillar with a colour heartbeat

`search/crash-f2/gaits.py` enumerates the periodic position gaits of 3 labelled robots, up to
period 5, with moves in $\{0,+1\}$. It requires that the robots that move have asymmetric views,
and that the failure of any one mover to move leaves the two others in contact. The only such
gaits are the **caterpillar**: one mover per round, with period 3.

- P0: tower {back, mid}, then front. The mid joins the front.
- P1: back, then tower {mid, front}. The front steps out.
- P2: back, mid, front on three nodes. The back joins the mid.

In this gait, if the mover crashes nothing moves. Every round therefore also changes colours (a
**heartbeat**), so that a stalled step can be detected. The colours of (back, mid, front) in the
three phases form a schedule; up to renaming colours there are 36 schedules.

`mirror.py` rejects every schedule that has one of two defects:
- the rule table it induces is inconsistent; or
- two first-abnormal configurations (one per crash case) are mirror images of each other, crash
  marks included. Robots act mirror-equivariantly, so in that case the survivors cannot go
  forward in both.

The schedule P0 $=(0,1,2)$, P1 $=(1,2,0)$, P2 $=(0,2,1)$ passes with only one undetected crash
case, and that case is caught one round later. Its survivor pair is (follower 0, leader 2). The
crash recovery rules were then designed by hand, case by case (§4.3), and checked by
`design.py`. The other team, A, is the same pair (follower 0, leader 2).

### 3.3 Searches that failed, kept for the record

A blind lazy DFS over rule tables did not find a solution within its node limits (`team_search.py`, `team2.py`, `team3.py`; logs `team3_*.log`). For the first,
naive heartbeat (rotation $c\mapsto c+1$ with P0 $=(1,2,0)$) the failure is inherent. Two crash
cases are mirror images: the front crashes in P1, and the mid crashes in P2. For the $+1$
rotation, avoiding that coincidence makes the gait table inconsistent. This is what led to the
mirror filter of §3.2.

## 4. The algorithm CAT3

### 4.1 Start and rules

**Start** (5 consecutive nodes):

$$[-2:\ 2]\quad[-1:\ 0]\quad[0:\ 0]\quad[1:\ 2]\quad[2:\ 1].$$

- Team A is the leader 2 at $-2$ and the follower 0 at $-1$. It walks in the − direction.
- Team B is the caterpillar in phase P2: back 0, mid 2, front 1. It walks in the + direction.

**Rules.** Guards are $(L,(X)S,R)$; "·" means stay. A view that matches no guard does nothing.
The file `search/crash-f2/rules.py` is the reference.

| # | guard | colour, move | role |
|---|---|---|---|
| 1 | (∅,(0){1},{2}) | 1, · | P0 back |
| 2 | (∅,(1){0},{2}) | 2, → | P0 mid joins front |
| 3 | (∅,(2),{0,1}) | 0, · | P0 front |
| 4 | (∅,(1),{0,2}) | 0, · | P1 back |
| 5 | (∅,(0){2},{1}) | 1, ← | P1 front steps out |
| 6 | (∅,(0),{2}) | 0, → | P2 back joins mid **=** pair follower |
| 7 | ({0},(2),{1}) | 1, · | P2 mid |
| 8 | (∅,(1),{2}) | 2, · | P2 front |
| 9 | (∅,(2),{0}) | 2, ← | pair leader (moves away from 0) |
| 10 | (∅,(0),{0,2}) | 0, → | s1/s7 |
| 11 | (∅,(2){0},{0}) | 2, ← | s1/s7: tower 2 steps out as leader |
| 12 | (∅,(0){0},{2}) | 0, → | s7 |
| 13 | ({0},(0),{2}) | 0, → | follower passes a crashed 0 |
| 14 | (∅,(1){1},{0}) | 0, → | s2 |
| 15 | (∅,(0),{1,1}) | 2, ← | s2 |
| 16 | ({1},(0),{2}) | 0, → | follower passes a crashed 1 |
| 17 | (∅,(1){2},{0}) | 0, · | s3 |
| 18 | (∅,(0),{1,2}) | 2, · | s3/s8 |
| 19 | (∅,(2){2},{1}) | 0, ← | s4 |
| 20 | (∅,(1),{2,2}) | 1, → | s4 |
| 21 | ({1},(2),{1}) | 0, · | s5 (symmetric view, colour only) |
| 22 | (∅,(0){2},{2}) | 1, → | s11 |
| 23 | (∅,(2),{0,2}) | 1, ← | s11 |
| 24 | ({1},(1),{2}) | 0, ← | passing a crashed 2: follower (moves towards the other 1) |
| 25 | (∅,(1),{1}) | 2, ← | passing a crashed 2: leader |
| 26 | (∅,(2){1},{0}) | 0, ← | s8 |
| 27 | (∅,(2),{1}) | 1, → | s8/s9 |
| 28 | ({0},(1),{2}) | 0, · | s9 |
| 29 | (∅,(1){0},{0}) | 2, ← | s9 |
| 30 | (∅,(1){0},{1}) | 2, → | s12 |

Rule 6 serves twice: it is the P2 back rule of the caterpillar and the follower rule of the pair.
The start needs no rule of its own. In round 0, A's follower sees $(\{2\},(0),\{0\})$ and B's back
sees $(\{0\},(0),\{2\})$. Both match rule 13 and move towards the 2, which is the right move in
both cases.

### 4.2 Fault-free behaviour

- Team A is a G–W pair (rules 6 and 9) and moves one node per round in the − direction.
- Team B cycles P2 → P0 → P1 → P2 and advances one node per 3 rounds in the + direction.
- The teams separate after round 0. The unvisited set is the single far arc between A's leader and
  B's front, and the meeting closes it.

### 4.3 One crash in team B: the eleven first-abnormal configurations

The following notation is used for the cases below.
- Configurations are listed from back to front, in B's direction.
- `x*` marks a crashed robot.
- "ff" means the survivors reach the pair (follower 0, leader 2) moving + with the crashed robot
  out of sight.

| case | first abnormal configuration | recovery (rules) |
|---|---|---|
| s1 | P0 back crashes: [0*][2,0] | 11 (2 steps out as leader), then 13 (follower passes the crashed 0) → ff |
| s2 | P0 mid crashes, phase a: [1,1*][0] | 14 and 15 → [1*][0][2], then 16 → ff |
| s3 | P0 mid crashes, phase b: [1,2*][0] | 17 and 18 → [0,2*][2] = s11 |
| s4 | P0 front crashes: [1][2,2*] | 19 and 20 → s3 |
| s5 | P1 back crashes: [1*][2][1] | 21 (the symmetric middle turns 0), then the pair leaves, 16 → ff |
| s6 | P1 mid crashes: looks like P2 | rule 6 → [0,2*][2] = s11 one round later |
| s7 | P1 front crashes, phase a: [0][2,0*] | 10, 11, 12 → [0*][0,2] → 11, 13 → ff |
| s8 | P1 front crashes, phase b: [0][2,1*] | 18, 26 → [2][1*][0]; 27 → [1,1*][0] = s2 |
| s9 | P2 back crashes (either phase; the phase-b case would be "s10", identical): [0*][1][2] | 28, 27 → [0*][0,1]; 29 → [0*][0][2]; 13 → ff |
| s11 | P2 mid crashes: [0,2*][2] | 22, 23 → [2*][1][1]; 24, 25 → ff |
| s12 | P2 front crashes: [0,1][1*] | 30 → [0][2,1*] = s8 |

A non-mover that crashes in phase b is the same as a phase-a crash in the next round. All cases
were checked mechanically for the team alone on the line: `design.py`, 18 crash choices, all
reaching ff.

### 4.4 Crashes in team A and the second crash

- **A's leader crashes.** The follower merges into it. The tower (crashed 2, live 0) is frozen.
- **A's follower crashes.** The leader takes one more step and is then a lone, frozen 2. This is
  as in PAIRS.
- **Two crashes in one team.** That team's survivor freezes, and the other team, which is intact,
  sweeps the far arc and stops at the remnant.
- **One crash in each team.** B's two survivors re-form a pair (§4.3) and sweep the far arc up to
  A's frozen survivor.

The two teams never both lose their mobility, because that would take $(2-1)+(3-1)=3>f$ crashes.

### 4.5 What is not proved by hand

We do not have a hand proof that every meeting between a moving unit and the other team
terminates. The rules make that a large finite case analysis, which §5 does by machine
(§5.2 and the referee's lap check, §5.3).

### 4.6 Generalisation to every $f$ (a reduction, nearly tautological)

Split $f+3$ robots into teams of sizes $a+b=f+3$.
- Suppose $x$ crashes hit the $a$-team and $y$ hit the $b$-team, with $x+y\le f$.
- If both teams had at most one survivor, then $x\ge a-1$ and $y\ge b-1$, so
  $x+y\ge f+1$. That is impossible, so one team always keeps at least two robots.

So CAT3's scheme generalises as follows. Suppose that, for $s\in\{a,b\}$, there is an $s$-robot team
with $\kappa$ colours that keeps travelling in its direction after losing up to $s-2$ members and
freezes after losing $s-1$. Suppose also that the meetings terminate. Then $c_T(f)\le\kappa$.

The referee's comment applies: this reduction is close to a tautology, because "the meetings
terminate" contains essentially all the difficulty. For $f=2$ that is exactly where the 441 hard
cases were.

Theorem C forces $a,b\le\kappa$, so the best one can hope for is
$\kappa=\lceil (f+3)/2\rceil=\lfloor (f+2)/2\rfloor+1$, which is exactly the lower bound.

- **$f=3$ needs no new team.** The lower bound is 3 and $a=b=3$. Each team needs to tolerate only
  $s-2=1$ crash, and the caterpillar of CAT3 is such a team. The **next open case is $f=3$ with two
  caterpillars (6 robots, 3 colours)**. It needs new meeting rules (caterpillar against
  caterpillar, and against degraded remnants), not a new team.
- **The first case that needs a new team** is $f\in\{4,5\}$: a team of $s=4$ robots with 4
  colours tolerating 2 crashes.

**Conjecture:** $c_T(f)=\lfloor (f+2)/2\rfloor+1$ for every $f$. Status: unsupported beyond
$f=2$.

## 5. Computer checks

All code is in `search/crash-f2/`. It is pure Python on one core.
The whole session used about 11–12 CPU-minutes, **over the 10-minute guideline of `AGENTS.md`**
(noted by the referee, E6). About 9 of those minutes went to the failed blind searches of §3.3;
the final checks below take about 20 s.

### 5.1 Exhaustive ring check (`ring.py`)

`ring.py F lo hi` runs a depth-first search on the ring over every crash schedule with at most F
crashes.
- Each choice is any subset of the live robots within the remaining budget, each in phase a or b,
  at every round.
- The state is (positions, colours, alive, budget left, visited set), with memoisation.
- **Failures** are a terminal configuration (no correct robot enabled) with an unvisited node, or
  a repeated state on the current path with a correct robot enabled.

| F | $n$ | result |
|---|---|---|
| 0 | 5–30 | all pass, strict termination (no robot enabled) |
| 1 | 5–30 | all pass |
| 2 | 6–42 | **all pass** (e.g. $n=42$: 206 209 good states) |
| 2 | 5 | fails (a cycle), so $n_0=6$ |

**The checker detects failures.** Deleting rule 28 makes $F=2$ fail for every $6\le n\le 20$.
The referee found that deleting **any one** of the 30 rules makes $F=2$ fail already at some
$n\in\{6,7,8\}$, so every rule is needed.

**Independent re-check (referee).** `review/refring.c`, a C simulator written from the table of
§4.1, gives identical state counts and strict-reading counts for $n\le 42$. It passes $F=2$ for
every $6\le n\le 140$, $F=0$ and $F=1$ for $5\le n\le 63$. The longest run is $4n-14$ rounds.

In every $n$, a few hundred terminal states leave a *crashed* robot whose view matches a rule. The
strict reading therefore fails (§6).

### 5.2 Size-independent certificate (`allsizes.py`), partial

The checker splits a run on a large ring ($n\ge 22$) into four parts:
1. **Start phase.** Rounds 0–5 run jointly on the line, over all crash schedules (453 outcomes).
   Every outcome passes the near-separation test. Live robots stay behind backstops chosen so
   that the two teams never interact through the near arc.
2. **Independent phase.** Each team is explored alone on the line, in its own frame, normalised to
   its extent (121 team explorations). Robots more than 6 nodes behind the extent are dropped:
   only crashed or frozen ones, which is checked.
3. **Liveness.** No budget-compatible pair of team states lets both teams stop. So the far arc
   always closes. **Passed.**
4. **Meeting.** Every budget-compatible pair of reachable team states is placed at distance
   $d\in\{2,3\}$, which is sound because distance decreases by at most 2 per round. Each such
   configuration is explored jointly with the remaining budget: 4678 configurations.
   - **4237 pass.**
   - **441 fail the window test** ("wander").

**What happens in the 441 wander cases** (corrected after refereeing, E1). The referee
re-ran all 4678 meeting configurations with its own stepper (`review/meet_escape.py`) and found
the same 4237/441 split, with no cycles and no unvisited gaps.
- **Who wanders.** The escaping robots are **always an intact (follower 0, leader 2) pair**,
  moving back along A's trail with rules 6 and 9. It is never A's surviving 0 alone.
- **How the remnant arises.** The B remnant is often created by crashes **during the meeting
  itself**, with both teams intact when they come within distance 3. Example
  (`review/wander_trace.py`):
  1. B is intact in P0 and the A pair arrives.
  2. B's back and mid crash in two consecutive rounds.
  3. B's front, now 0, faces the A pair, which has collapsed into a tower {2,0}.
  4. This is the s1/s7 pattern, so rule 11 sends the 2 back out as a leader, and the A pair walks
     back over its own trail.
- **The escape states.** There are 885. In each, every other robot is disabled and at distance
  $\ge2$, no robot was dropped earlier, and the far gap is already visited.
  - In 833 the remaining budget is 0.
  - **In 52 one crash is still left in the budget.**
- **Why it happens.** It is inherent to this colour schedule. The pair cannot tell "B survivors
  next to their crashed member", which must move on, from "a pair that has reached the other
  team", which must stop.

### 5.3 The lap check (referee, `review/lap_check.py`)

The referee checked that every one of the 885 escape states has the shape just described. On a
ring, the escaping pair then translates rigidly (period 1) through empty, visited nodes. A crash
of a pair robot during the lap freezes the survivor far from everybody, and exploration is already
complete. A crash of a disabled robot can be deferred to the arrival.

The run therefore reaches one of **23 arrival configurations**, independently of $n$: the pair
arrives at the other side of the static window robots.
- All 23 were explored under every crash schedule within the remaining budget.
- **All stop without a second escape.**

This closes the 441 cases for every $n$ large enough for the lap to exist (about $n\ge25$).
Smaller $n$ are covered by the exhaustive runs.

The referee also read phases 1–3 of `allsizes.py` and found them sound. It confirmed with
`review/table_equiv.py` that `rules.py` and §4.1 agree on all 2145 views with at most 5 robots.

**Together** these give a computer-assisted proof for every $n\ge22$, with exhaustive runs for
$6\le n\le 140$. **The remaining doubt** is that phases 1–3 of `allsizes.py` have been read
but not independently re-implemented.

## 6. Caveats

- **Strict termination.** CAT3 leaves crashed robots whose views would fire. Under the literal
  Def. 2 of [Ooshita2022Ring] ("no robot is enabled") it is not a solution. For $f=1$ one extra
  rule fixed this (R4). Here we did not try.
- **Range of $n$.** Exhaustive runs cover $6\le n\le 42$ (ours, §5.1) and $6\le n\le 140$ (the
  referee's). Larger $n$ rest on the computer-assisted argument of §5.2–5.3 (≈93%). Some runs make
  one extra, harmless lap over visited nodes.
- **Model specifics.** The algorithm uses:
  - strong multiplicity detection (towers such as $\{0,0\}$ versus $\{0\}$, and $\{1,1\}$);
  - towers;
  - a start chosen by the algorithm;
  - the guard convention that the own-node multiset must match exactly.
- **Scheduler.** FSYNC only. The caterpillar relies on lock-step heartbeats.
- **Novelty.** As in §2, about 85%.

## 7. What remains open

1. An independent re-implementation of phases 1–3 of `allsizes.py`, which would raise the all-$n$
   claim from ≈93% to near certainty.
2. A strict-termination variant with 3 colours.
3. $f=3$ with two caterpillars (6 robots, 3 colours): new meeting rules only. Then $f\ge4$, which
   needs a team of 4 robots tolerating 2 crashes with 4 colours.

## 8. Corrections applied (after refereeing)

- **E1.** §5.2 now describes the 441 wander cases correctly:
  - the B remnant is often created by crashes during the meeting;
  - the wanderer is always a full (0,2) pair;
  - 52 escape states keep one crash in the budget.
- **E2.** The all-$n$ status is raised from "not proved, ≈80%" to a computer-assisted proof for
  $n\ge22$ plus exhaustive runs below, at ≈93%. It cites the referee's `refring.c` ($n\le140$) and
  `lap_check.py` (new §5.3), and states the remaining doubt (§0, §5.3, §6, §7).
- **E3.** §3.1 is toned down. Theorem C concerns fault-free prefixes, crashes at a single instant
  and phase a. Crash tolerance at any time and in either phase comes from the problem itself.
  Item 2 is a motivation, not a consequence. The gait and mirror filters are design aids only.
- **E4.** §4.6 now says that the reduction is nearly tautological, that $f=3$ needs only teams of
  3 (two caterpillars, 6 robots, 3 colours) and is the next open case, and that a new team is
  first needed for $f\in\{4,5\}$.
- **E5.** Deleting rule 28 fails for every $6\le n\le20$. §4.3 lists eleven configurations, and the
  missing s10 is explained. §6 cites §5.1 for the exhaustive range. The worst-case running time,
  $4n-14$ rounds, is added.
- **E6.** The overrun of the CPU guideline is stated explicitly in §5.
