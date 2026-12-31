# Referee report: `proof/crash-terminating-f2.md` (CAT3, five robots, three colours, two crashes)

Referee: independent agent, 22 October 2026. Scripts: `search/crash-f2/review/`
(`refring.c`, `refline.py`, `table_equiv.py`, `collect_meetings.py`, `meet_escape.py`,
`lap_check.py`, `wander_trace.py`, `strict_example.py`; logs `f2_ring*.log`, `allsizes_out.txt`).
Total CPU used: about 2 minutes, on one core.

## 0. Verdict

| Claim | Verdict | Confidence |
|---|---|---|
| **CAT3 works for $6\le n\le 42$**: from `2 0 \| 0 2 1`, every schedule of at most 2 crashes (any round, phase a or b) ends with no correct robot enabled and every node visited. | **Correct.** My own simulator, written from the report's table (§4.1) and not from `rules.py`/`ring.py`, confirms it, and **extends it to every $6\le n\le 140$.** My state counts and strict-reading counts equal those of `ring_f2.log` for every $n\le 42$. | high (≈99% for the checked range) |
| **$n=5$ fails with two crashes, passes with one; $F=0$ strictly terminates.** | **Correct.** $n=5$, $F=2$: a cycle (two crashes in round 1, then the two survivors circle forever). $F=1$ passes for $5\le n\le 63$; $F=0$ ends with no robot enabled for $5\le n\le 63$. | high |
| **No symmetric moving view; no rule conflict.** | **Correct.** Only rule 21 has a symmetric guard, and it does not move. My simulator branches on every symmetric moving view and counts conflicting matches: 0 and 0 for every $n$. `rules.py` and the report's table agree on every view with at most 5 robots (`table_equiv.py`). | certain |
| **All $n\ge 6$: "not proved", ≈80%.** | **Too pessimistic. The gap can be closed.** All 441 wander cases have one simple shape (§3 below). A short second-level check (`lap_check.py`) shows that each of them terminates on every large ring. Together with the parts of `allsizes.py` that pass, which I read and found sound (§3.3), this gives a computer-assisted proof for every $n\ge 22$. With the exhaustive checks for $6\le n\le 140$, CAT3 is correct for **every $n\ge 6$**. | ≈93% (the start, independent and liveness phases were run only with the authors' code, though on a rule table proved equal to mine) |
| **Description of the 441 wander cases** (§5.2: "an intact A pair (or A's surviving 0) arrives at a frozen B remnant"). | **Partly inaccurate** (E1). | – |
| **Consequence $c_T(2)=3$.** | **Correct**, given the row above and Theorem C. | ≈93% |
| **Strict reading fails.** | **Correct.** A short example is in §2.3. | certain |
| **§3.1, the use of Theorem C (split 2 + 3).** | **Correct as a design heuristic**, with an overstatement (E3). | high |
| **§4.6, the reduction for every $f$.** | **Logically correct, but almost empty.** All the difficulty is in "the meetings terminate". It also misses that $f=3$ needs only teams of size 3 (E4). | high |
| **Running time** (not claimed in the report) | The worst case is exactly $4n-14$ rounds for every $6\le n\le 140$. | measured |
| **Literature** | I agree: no published answer. | ≈85% |

The main claim stands, and it is stronger than the report says. The errors are editorial or
descriptive (E1–E6).

## 1. The model

The report follows `crash-terminating-f1-two-colours.md` §1 and its referee report.
- The guard convention is exact own-node multiset, matched in either orientation.
- There are two crash phases: before Look, and between Compute and Move (new colour, no move).
- Crashed robots look like correct ones.
- Termination means no correct robot is enabled.

I used exactly this model. The start check of §4.1 is right. In round 0 both middle 0s match rule
13 (reversed for A's follower) and move towards their 2; the A leader uses rule 9, the B mid rule
7, the B front rule 8. The configuration in round 1 is P0 for B and a pair for A.

## 2. Independent exhaustive check (`refring.c`)

The simulator is written in C from the report's table.
- It enumerates every subset of correct robots within the budget at every round, in phase a or b. A
  phase-b crash of a disabled robot is the same as phase a.
- It also enumerates every direction for a symmetric moving view (none occurs).
- It uses grey/black DFS cycle detection, with memoisation on (positions, colours, crashed set,
  budget, visited set).
- It checks that the visited set is always one arc of the ring (it is), which allows a compact
  key, so $n$ up to 255 is possible.

### 2.1 Results

| $F$ | $n$ | result |
|---|---|---|
| 0 | 5–63 | pass; no robot enabled at the end |
| 1 | 5–63 | pass |
| 2 | 5 | **fail** (cycle), as the report says |
| 2 | 6–140 | **pass** (e.g. $n=140$: 7 469 220 states, 1504 terminal states with a crashed robot enabled) |

- For $n\le 42$, my numbers of states and of strict-reading-bad terminals are **identical** to
  `ring_f2.log` (e.g. $n=42$: 206 209 and 420).
- The longest run until termination is $4n-14$ rounds for every $6\le n\le 140$.
- Running time: 3 s for $n\le 63$, 18 s for $64\le n\le 100$, about 60 s for $101\le n\le 140$.

### 2.2 The checker detects failures

Deleting **any one** of the 30 rules makes $F=2$ fail already at $n\in\{6,7,8\}$. All 30 rules
are necessary.
- The report says that deleting rule 28 makes $F=2$ fail "for $n=10$ and $n=14$". That is true,
  but it fails for every $6\le n\le 20$ (E5, cosmetic).

### 2.3 The strict reading

`strict_example.py` on $n=10$ gives a counterexample:
- the fault-free run reaches `b0,m1 | f2 | L2 | F0` (round 4);
- in round 5 the B back is crashed before Look;
- at the end, `b1* | m2,f2 | L2,F0`: no correct robot is enabled and every node is visited;
- but the crashed `b1` has view $(\varnothing,(1),\{2,2\})$, which matches rule 20.

So CAT3 is not a solution under the literal Def. 2 of [Ooshita2022Ring], as the report says.

## 3. The 441 wander cases: an argument for all $n$

### 3.1 What the wander cases really are

I collected the 4678 meeting configurations that `allsizes.py` enumerates (`collect_meetings.py`)
and explored each of them with **my own** stepper (`meet_escape.py`, `refline.py`). The window is
$[-4, D_E+4]$, and all crash schedules within the remaining budget are explored.
- **Same split as the authors:** 4237 configurations stop inside the window; 441 have a run in
  which a correct robot leaves it ("escape"). There are no cycles and no unvisited gaps.
- **Every one of the 885 escape states has the same shape:**
  - the escaping robots are an intact (follower 0, leader 2) pair, adjacent, moving outward
    on **A's side** (back along A's trail) with rules 6 and 9;
  - every other robot is disabled, and at distance $\ge2$ from the pair;
  - **all five robots are in the window**: no robot was dropped earlier, so the rest of the ring
    is empty;
  - the far gap is already visited;
  - the remaining budget is 0 (833 states, one other correct robot) or 1 (52 states, two other
    correct robots).
- **Example** (`wander_trace.py`).
  - Start: B intact in P0 and A intact at distance 2, `b0,m1 | f2 | . | L2 | F0`.
  - B's back and mid crash in two consecutive rounds.
  - B's front, now 0, faces the A pair, which has collapsed into a tower {2,0}: `f0 | L2,F0`.
  - This is the s1/s7 pattern, so rule 11 makes the 2 step out *away* from the front as a leader.
  - The A pair walks back over its own trail, and B's front freezes as a lone 2.

**(E1)** The report's description is only partly right.
- The "tower that mimics s1/s12" mechanism is right.
- But the B remnant is often produced by crashes *during the meeting*, with both teams intact
  when they come within distance 3.
- The wanderer is always a full pair, never "A's surviving 0".
- Some cases keep one crash in the budget.

### 3.2 The lap

On a ring, the escaping pair moves through empty nodes that are all visited.
- Nobody else is enabled, and no rule changes the pair's colours. So the pair translates rigidly
  (period 1) all round the ring and comes back to the **other side** of the window.
- A crash of a pair robot during the lap freezes the survivor far from everybody:
  - the follower moves onto its crashed leader, and the view $(\varnothing,(0)\{2\},\varnothing)$
    matches no rule;
  - or the leader takes one step and is a lone 2, which matches no rule.
  Either way exploration is complete.
- A crash of a disabled robot is invisible, so it can be deferred to the arrival.

The run therefore reaches, independently of $n$, the **arrival configuration**: the static window
robots unchanged, and the pair with its leader 3 nodes before the nearest static robot on the
other side, moving towards it.

`lap_check.py` checks that in all 885 escape states the shape is exactly as described in §3.1.
- It builds the 23 distinct arrival configurations.
- It explores each one, on the line, under every crash schedule within the remaining budget.

**Result:** all 23 arrival configurations stop (no correct robot enabled) **without a second
escape**. So after at most one lap, every wander case terminates, for every $n$ large enough for
the lap to exist (about $n\ge 25$; smaller $n$ are covered by §2).

### 3.3 Soundness of the rest of `allsizes.py`

I read `allsizes.py` and found its decomposition sound.

1. **Start phase.** Rounds 0–5 are run jointly on the line. The backstops then guarantee that
   every live robot is at distance $\ge2$ from every robot of the other team across the near arc.
   They are re-checked at every step of the independent phase.
2. **Independent phase.**
   - Only crashed robots are dropped: live robots must stay $\ge E-R+3$, and dropping a live
     robot aborts.
   - Underestimating the extent at time 6 is conservative.
3. **Liveness.** A schedule has finitely many crashes. After the last one, the team's fate is the
   crash-free fate of a reachable state, so "both teams non-moving within the budget" is the
   right test.
4. **Meeting.**
   - The two fronts approach by at most 2 per round, so the first distance $\le3$ is 2 or 3.
   - Pairs of team states are combined without synchronising time, which over-approximates.
   - The gap between the two extents is treated as unvisited, which is conservative.
   - Dropped robots lie behind a team's own window, so they can be reached only through a
     wander, which is caught.

Combined with §3.2, this gives a machine-assisted proof for every $n\ge 22$.
- The rule tables are identical (`table_equiv.py`: 0 differences over all 2145 views with at most
  5 robots).
- The meeting phase was re-run with my own stepper and gives the same 4237/441 split.
- The remaining reliance on the authors' code is phases 1–3 of `allsizes.py`; I read them but did
  not re-implement them.
- Hence ≈93% rather than ≈99%. The report should replace "Not proved, ≈80%" with this
  argument, after its own check.

## 4. Theorem C and the split 2 + 3 (§3.1)

- **Lower bound.** With $\kappa=2$, $2\kappa+1=5\le f+3=5$, so $c_T(2)\ge3$. This is correctly
  quoted.
- **The heuristic.** The proof of Theorem C (Steps 3–6) works at **any** time $t$ of the
  fault-free line execution with a gap of at least 12, on rings with $n\ge N(t)$. It does not need
  the first such time. So in the fault-free execution, every such gap must have pairwise distinct
  colours on each side. With 5 robots and 3 colours, the split is $2+3$ and there is at most one
  long gap.
- **CAT3 respects this.** A has colours {0,2}, and each of B's phases P0, P1, P2 uses all three
  colours.
- **(E3)** The report says "at every late time" and "in either phase". Theorem C covers only
  fault-free prefixes, crashes at a single instant, and phase a.
  - Tolerating a single crash at any time and in either phase is required by the problem itself,
    not by Theorem C.
  - Item 2 (the lone survivor is confined by Lemma C) is a motivation, not a consequence: Lemma C
    assumes that nobody comes near.

This does not affect the result, since §3 is only design motivation.

The gait enumeration (`gaits.py`, "only the caterpillar") and the mirror filter (`mirror.py`)
are design aids under ad hoc criteria (the "contact" condition). They are not used for
correctness and should not be read as theorems. Both run as described.

## 5. The reduction for every $f$ (§4.6)

- **The counting is right.** If both teams kept at most one survivor, then
  $x+y\ge a+b-2=f+1$.
- **The bound is right.** Theorem C, by the argument of §4 above, forces $a,b\le\kappa$, hence
  $\kappa\ge\lceil (f+3)/2\rceil=\lfloor (f+2)/2\rfloor+1$.
- **But the statement is close to a tautology.** "Suppose also that the meetings terminate"
  contains essentially all the difficulty. For $f=2$ that is where the 441 hard cases were.
- **(E4) A missed observation.** For $f=3$ the lower bound is 3 and $a=b=3$. Each team needs to
  tolerate only $s-2=1$ crash, and the **caterpillar of CAT3 is exactly such a team**. So
  "only $f\le2$ is instantiated / need $s\ge4$" undersells it:
  - the first open case of the conjecture is $f=3$ with two caterpillars (six robots, three
    colours);
  - it needs only new meeting rules (caterpillar against caterpillar, and against degraded
    remnants), not a new team.
  - The first case that needs a new team ($s=4$, 4 colours, tolerating 2 crashes) is $f=4$ or
    $f=5$.

The conjecture $c_T(f)=\lfloor (f+2)/2\rfloor+1$ remains unsupported beyond $f=2$.

## 6. Literature

I ran one quick search on 22 October 2026 ("terminating ring exploration luminous robots crash
faults number of colors Ooshita 2025 2026"). It returned only
[arXiv 1805.03965](https://arxiv.org/pdf/1805.03965) / [HAL 02076489](https://hal.sorbonne-universite.fr/hal-02076489),
[OPODIS 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.OPODIS.2024.12) and a
Kyutech repository record ([kyutech 2001680](https://kyutech.repo.nii.ac.jp/records/2001680)),
which I did not open. Nothing on crash-tolerant *terminating* exploration turned up. I agree with
the report's verdict: novel, ≈85%. I did not access DBLP, Semantic Scholar or Google Scholar.

## 7. Errors and gaps

- **E1** (§5.2, descriptive). The wander cases are not only "an intact A pair (or A's surviving
  0) arriving at a frozen B remnant". The B remnant is often created by crashes during the meeting
  itself; the wanderer is always a full (0,2) pair; 52 escape states keep one crash in the budget.
  See §3.1.
- **E2** (§0, §5.2, §7 item 1: status). "All $n\ge6$: not proved, ≈80%" can be upgraded. The lap
  argument of §3.2 closes the 441 cases, and exhaustive checks now cover $6\le n\le140$.
- **E3** (§3.1). The heuristic is stated more strongly than Theorem C gives (see §4).
- **E4** (§4.6). $f=3$ needs only teams of size 3, and the caterpillar is one. The open frontier
  is the meeting rules, not the teams.
- **E5** (cosmetic).
  - The rule-28 deletion test fails for every $6\le n\le20$, not only for $n=10$ and $n=14$.
  - §4.3 is headed "twelve first-abnormal configurations" but lists eleven (there is no s10).
  - §6 cites "(§5.2)" for the verified range, which is §5.1.
- **E6** (process). The report says the session used 11–12 CPU-minutes, over the 10-minute
  guideline of `AGENTS.md`.

## 8. What remains open

1. An independent re-implementation of phases 1–3 of `allsizes.py`, which would raise the all-$n$
   claim to near certainty.
2. A strict-termination variant with 3 colours.
3. $f=3$ with two caterpillars (6 robots, 3 colours), and $f\ge4$.
