# Crash-tolerant terminating ring exploration with three crashes: six robots, three colours?

**Question.** With $f+3 = 6$ robots, FSYNC, visibility $\varphi = 1$, no chirality, strong
multiplicity, towers, a start chosen by the algorithm, $n$ unknown, and at most $f = 3$ crashes
(crashed robots stay visible and look like correct ones), is there a *terminating* exploration
algorithm with **three** colours? The lower bound is $\lfloor (f+2)/2\rfloor + 1 = 3$
(`proof/crash-terminating-colours.md`, Theorem C). The referee of the $f = 2$ report suggested two
caterpillars of CAT3 (`proof/crash-terminating-f2.md`) that walk in opposite directions, with new
meeting rules.

## 0. Status

**Not solved.** This is a negative and diagnostic report. Nothing here has been refereed.

| Item | Statement | Status / confidence |
|---|---|---|
| **N1** | Two copies of CAT3 (its 30 rules unchanged), started back to back (`1 2 0 \| 0 2 1`, both caterpillars in P2). | Exhaustive check ($7\le n\le 40$): passes $F = 0, 1$. Fails $F = 2$ for **every even** $n$. Fails $F = 3$ for **every** $n$. Certain for the range checked (each failure has a printed trace). |
| **N2** | The same 30 rules, with the second caterpillar one phase ahead and one empty node between the teams (start `1 2 0 · {0,1} 2`). | Passes $F\le 2$ for every $7\le n\le 60$. Fails $F = 3$ for **every** $8\le n\le 40$. Certain for the range checked. As a result it is of no interest: CAT3 already handles $f = 2$ with 5 robots. |
| **N3** | Adding the rule $(\{0\},(2),\{0\})\to 0,\cdot$ (a blocked leader stops) to N1 or N2. | Still fails $F = 3$ for every $n$ checked ($7\le n\le 30$). |
| **Lemma O** (trap) | Take any rule table that contains the G–W leader rule $(\varnothing,(2),\{0\})\to 2$, moving away from the 0. A correct lone 2 between two **lone crashed 0s at distance 3**, with no other robot ever entering those four nodes, oscillates forever. With at most 2 crashed robots and one correct robot, these are the **only** local traps of CAT3's table (`lone_traps.py`). | Proved (§4.1). It is reachable in N2+N3 with 3 crashes (trace in §5). |
| **Fake heartbeat** | In N2 a lone correct robot between a crashed 2 and a crashed 0 cycles forever through CAT3's rules 28, 13 and 5. This uses 3 crashes. | Trace in §5. |
| **Synthesis** | A lazy search with conflict-directed backjumping keeps the caterpillar gait fixed, prefers CAT3's recovery rules, and lets every other view take any of its 9 actions. | **Inconclusive.** It neither found a table nor proved that none exists, even for one ring ($n = 10$ or $n = 11$), within the CPU budget. This is *not* evidence of impossibility. |
| **3-colour answer for $f = 3$** | Is $c_T(3) = 3$? | **Open.** Neither a 6-robot, 3-colour algorithm nor an impossibility is known. |
| **Strict reading** | – | Not applicable, because no algorithm was found. All the N1/N2 runs that pass already end with crashed robots enabled, as CAT3 does. |

What this report gives:
- a validated, generic C checker;
- the precise failure mechanisms;
- a design constraint (Lemma O);
- a proposal for a larger experiment (§7), which was **not** run, following the rule in
  `AGENTS.md`.

---

## 1. The model

The model is that of `proof/crash-terminating-f2.md` §1, with $k = 6$ and $f = 3$.

- **Ring.** An anonymous, unoriented ring of $n$ nodes. There is no chirality and $n$ is unknown.
- **Robots.** Lights with 3 colours $\{0,1,2\}$.
- **View.** A robot sees its own colour, the multiset of the other colours on its node, and the
  multisets on its two neighbouring nodes, up to reflection.
- **Guards.** A guard $(L,(X)S,R)$ requires the own-node multiset $S$ to match exactly. A robot
  whose view is the mirror image of a guard obeys the mirrored move. If a robot's view is symmetric
  and a rule moves it, the adversary picks the direction (the checker branches on both; no such
  view occurs in any table here).
- **Crashes.** A robot can crash at any round, before Look (phase a), or between Compute and Move
  (phase b: it takes its new colour but does not move).
- **Goal.** Every node is visited, and from some time on no **correct** robot is enabled. The
  strict reading ("no robot at all is enabled") is noted where relevant.

## 2. The literature

| Paper | Model | Result | Answers the question? |
|---|---|---|---|
| Ooshita, Tixeuil, Inf. Comput. 2022 ([arXiv 1805.03965](https://arxiv.org/pdf/1805.03965)) | ring, $\varphi = 1$, no faults | terminating exploration: 3 robots, FSYNC | No: no crashes. |
| Ooshita et al., [OPODIS 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.OPODIS.2024.12) | ring, $f$ crashes, perpetual | $f+2$ robots (FSYNC); §5 asks about the terminating case | No: it poses the question. |
| Ooshita et al., CANDAR-W 2025 | same, perpetual | robot/colour trade-offs | No: perpetual only. |
| ours: `crash-terminating.md`, `crash-terminating-colours.md` | same, terminating | $f+2$ robots impossible; $c_T(f)\ge\lfloor (f+2)/2\rfloor+1$, so $c_T(3)\ge 3$ | the lower bound targeted here |
| ours: `crash-terminating-f1-two-colours.md`, `crash-terminating-f2.md` | same, $f = 1, 2$ | $c_T(1) = 2$, $c_T(2) = 3$ | only $f\le 2$ |

**Search.** On 22 October 2026 I ran one web search ("crash-tolerant terminating exploration ring
luminous robots three crashes colors 2026"). It returned only the papers above. The earlier, more
thorough checks in the $f = 1$ and $f = 2$ reports also found nothing on crash-tolerant
*terminating* exploration.

**Verdict.** No published answer is known to us (≈85%). I did not access DBLP, Semantic Scholar,
Google Scholar or late-2026 proceedings.

## 3. Method

All code is in `search/crash-f3/`.

- **`ring6.c`** is a generic exhaustive checker. It takes any number of robots up to 8, a rule file
  and a start.
  - It considers every subset of correct robots within the budget, at every round, in phase a or
    b.
  - It branches on symmetric moving views and counts rule conflicts.
  - It detects cycles by grey/black DFS, with memoisation on (positions, colours, alive set, budget,
    visited arc). The visited set is always one arc, which is checked.
  - **Validation.** On CAT3 (`cat3.rules`, the table of the $f = 2$ report) with the 5-robot start,
    its numbers of states, terminal states and strict-bad terminal states equal those of the
    referee's `refring.c` log for every $13\le n\le 32$.
- **`summ.sh`, `try.sh`** list the failing $n$ for a rule file (start N1 or N2 respectively), and
  print the first failure trace.
- **`search.c`** is a lazy rule-table synthesis with conflict-directed backjumping.
  - The base rules are fixed (`gait.rules`, CAT3's rules 1–9).
  - Preferred actions (`PREFS=cat3rec.rules`, CAT3's rules 10–30) are tried first.
  - Every other view is free. The first time a correct robot meets a free view, the search
    branches over its action, trying no-op first.
  - A failure yields a conflict set: the decision levels of all views of correct robots on the
    failing DFS path.
- **`lone_traps.py`** is a local check. It places one correct robot among at most $M$ crashed
  robots on the line (window $[-3,3]$), and reports every placement in which the correct robot
  cycles forever.

Logs are in `search/crash-f3/logs/`.

## 4. Results

### 4.1 Lemma O (oscillation trap)

**Lemma O.** Suppose a rule table contains the G–W leader rule
$(\varnothing,(2),\{0\})\to 2$, moving away from the 0. Suppose some configuration has, on nodes
$u, u+1, u+2, u+3$, exactly $\{0^*\},\{2\},\varnothing,\{0^*\}$:
- two lone crashed 0s;
- a correct lone 2 at $u+1$;
- and no robot enters $u,\dots,u+3$ afterwards.

Then the 2 is enabled forever, so the run does not terminate.

*Proof.*
1. At $u+1$ the 2 sees $\{0\}$ on one side and $\varnothing$ on the other, so it moves to $u+2$.
2. At $u+2$ its view is the mirror image, so it moves back to $u+1$.
3. Its colour never changes. Robots outside $[u,u+3]$ see at most the crashed 0s at $u$ and
   $u+3$, never the 2, so their views do not depend on it. $\square$

**How the adversary reaches it.**
1. A pair (follower 0, leader 2) walks towards a lone crashed 0, and the leader is at distance 2
   from it.
2. In the round in which the leader steps next to the crashed 0, the follower crashes in phase a.

This needs one spare crash, beyond whatever made the pair and the lone crashed 0.

- **For $f\le 2$ in CAT3**, the configuration is not reachable. `ring6` confirms that CAT3 passes.
- **With $f = 3$ it is reachable.** In the doubled designs the pair gets there through CAT3's
  "wander" (a pair walking back along its trail, `crash-terminating-f2.md` §5.2). On the ring, the
  wander now meets debris: the crashed robots of its own team, or of the other team.

`lone_traps.py cat3.rules 2 3` finds exactly 2 traps among the 819 local placements with at most
2 crashed robots: Lemma O and its mirror image. With 3 crashed robots there are 36 traps, among
them the fake heartbeat of §4.3.

**Design constraint.** Any 2-robot unit has a leader that moves away from its follower. So a
similar trap exists for every pair gait, with crashed robots of suitable colours at the two ends.
A design for $f = 3$ therefore has to guarantee one of two things:
- **No wander:** no unit ever reverses onto visited ground while a crash is still left.
- **No arrival at a lone crashed robot of the "end" colour with a crash still left in the budget.**

CAT3's recovery rules (rule 11, "the tower 2 steps out away from the 0") do not meet the first
condition: the tower $\{2,0\}$ next to a lone 0 is the same view in recovery case s1 and when a
pair arrives at the other team.

### 4.2 N1 and N2: the doubled CAT3 table

| design | $F$ | $n$ | result |
|---|---|---|---|
| N1 (back to back, same phase) | 0, 1 | 7–40 | pass |
| N1 | 2 | 7–40 | fails for every even $n$ (17 of 34) |
| N1 | 3 | 7–40 | fails for every $n$ |
| N2 (offset by one phase, one empty node between) | 0, 1 | 7–60 | pass |
| N2 | 2 | 7–60 | pass ($n = 60$: 1 667 573 states, worst case 272 rounds) |
| N2 | 3 | 8–40 | fails for every $n$ |
| N1/N2 + $(\{0\},(2),\{0\})\to 0$ | 3 | 7–30 | fails for every $n$ |

Why N1 fails at $F = 2$ for even $n$: the fault-free front-to-front meeting puts two P2 fronts
(both 1) next to each other.
- Each front then sees $(\{1\},(1),\{2\})$, which is CAT3's rule 24 ("passing a crashed 2"), and
  moves onto the other team.
- One crash then produces a wander. The wandering pair bounces between the two sides of the
  cluster forever, through rule 11 (`logs/cat3x2_F2_n20_trace.txt`).
- The phase offset of N2 removes this meeting, and $F\le 2$ then passes.

### 4.3 The $F = 3$ failure mechanisms (N2 and N2+N3)

1. **Bounce between debris** (`logs/cat3x2_F3_n11_trace.txt`).
   - One team loses its back (case s1) and recovers into a pair.
   - The other team loses two robots.
   - The pair walks into the other team's lone crashed 0, collapses into a tower $\{2,0\}$, and is
     sent back by rule 11. It then hits its own crashed 0 and is sent back again: a period-4
     cycle.
   - The rule of N3 removes this bounce, but not the next two mechanisms.
2. **Wander into Lemma O** (`logs/v1_offset_F3_n16_lemmaO.txt`, $n = 16$).
   - Two survivors meet a crashed 2 on their *forward* side, because the other team's crash puts
     it there. Rules 24 and 25 then send them away from it, which is backwards.
   - They lap the ring and arrive at a lone crashed 0. The third crash hits the follower.
3. **Fake heartbeat** (`logs/offset_F3_n17_fake_heartbeat.txt`, $n = 17$). A correct robot sits
   between a crashed 2 and a crashed 0 and cycles for ever:
   - rule 28, $(\{0\},(1),\{2\})\to 0$;
   - then rule 13, it moves onto the crashed 2;
   - then rule 5, it steps out of the tower $\{0,2^*\}$ as a 1, back to its node.

   The three crashed robots imitate the caterpillar's heartbeat.

All three mechanisms rest on **CAT3's recovery rules** (5, 11, 13, 24, 25, 28), not on missing
rules. Adding rules for views that are not yet used cannot remove them. A 3-colour solution along
these lines needs a **redesign of the one-crash recovery** of the caterpillar, not only new
meeting rules. This corrects the expectation in the $f = 2$ referee report (E4).

### 4.4 Synthesis attempts (inconclusive)

| run | oracle | result |
|---|---|---|
| base = all of CAT3, free = other views | $F = 3$, $n\in\{10,11\}$ | gave up after 20 000 steps, depth ≈190 |
| base = gait, CAT3 recovery preferred | $F = 3$, $n = 11$ | gave up after 100 000 steps (112 s), depth ≈473 |
| same | $F = 2$, $n = 10$ | gave up after 10 000 steps |

Each step re-runs the whole exhaustive check. With 6 robots, a single ring meets hundreds of free
views, and chronological backjumping thrashes. **These runs say nothing about whether a table
exists.**

## 5. Computer checks (reproduction)

```
cd search/crash-f3
cc -O2 -o ring6 ring6.c ; cc -O2 -o search search.c
./ring6 cat3.rules 2 13 32 "-2:2 -1:0 0:0 1:2 2:1"      # = referee's CAT3 counts (validation)
./summ.sh cat3.rules 3 7 40                              # N1
./try.sh cat3.rules 8 30 ; ./try.sh v1.rules 8 30        # N2, N2+N3 (first failure trace)
./ring6 cat3.rules 2 7 60 "-3:1 -2:2 -1:0 1:0 1:1 2:2"   # N2, F = 2
.venv/bin/python lone_traps.py cat3.rules 2 3            # Lemma O is the only <=2-crash trap
```

**CPU.** The whole session used about 4 CPU-minutes on one core. Most of it went to the synthesis
runs of §4.4; every check in §4.2 takes under 2 s.

## 6. Caveats

- **Checked ranges.** The pass results for N1 and N2 cover only the $n$ checked. No argument for
  all $n$ was attempted, because $F = 3$ fails anyway.
- **Scope of the negative results.** The failures concern these designs, which reuse CAT3's
  recovery rules. They say nothing about 3 colours in general.
- **Lemma O.** It is exact, but it is a trap only if the configuration is reachable and no other
  robot interferes. It is a design constraint, not an impossibility theorem.
- **The search.** `search.c` is sound when it reports a failure, since the conflict sets are
  over-approximations. It is complete only if it is run to the end, which did not happen.

## 7. What remains open, and the larger experiment proposed (not run)

1. **$c_T(3) = 3$?** Open. The smallest open case of the conjecture
   $c_T(f) = \lfloor (f+2)/2\rfloor + 1$.
2. **Proposed experiment: SAT-based counterexample-guided synthesis.**
   - **What.** Variables $x_{v,a}$ for each view $v$ seen so far and each action $a$, with the 9
     actions as an exactly-one constraint, using `python-sat` (CaDiCaL).
     - Loop: solve, then run `ring6` on a set of rings ($n\in\{9,\dots,16\}$, $F = 3$).
     - Each failing DFS path adds the clause "not all of the (view, action) pairs used on this
       path".
     - Hard constraints: the caterpillar gait (rules 1–9), so that the fault-free run is the
       CAT3 one, and no local trap of `lone_traps.py` with at most 3 crashed robots.
   - **Two variants.**
     - (a) Recovery rules free (the redesign of §4.3).
     - (b) A different post-crash unit, for example a pair with a colour alternation. Lemma O
       then needs crashed robots of two different colours at the two ends.
   - **Size.** Probably $10^4$–$10^5$ checker calls of about 5–50 ms each.
   - **Estimated time.** 1–3 CPU-hours per variant, on 1–2 cores.
   - **Outcome.** Either a candidate table, which would then need the all-$n$ abstraction
     (`allsizes.py` and a lap check, rebuilt for 6 robots), or UNSAT for the fixed gait. UNSAT
     would show that "two CAT3 caterpillars" cannot work with 3 colours.
   - **Approval.** This exceeds the 10-CPU-minute rule and needs the user's approval.
3. **Strict reading.** To be checked on any algorithm found. Note that CAT3's tables already fail
   the strict reading for $f = 2$.
