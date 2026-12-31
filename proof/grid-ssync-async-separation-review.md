# Referee report: `proof/grid-ssync-async-separation.md`

Referee for the report and for `search/grid-sync-sep/check.py`. Referee scripts:
`search/grid-sync-sep/review/` (`geom.py`, `reach.py`, `structured.py`; about 15 CPU-seconds in
total, one core).

## Verdicts

| Claim | Verdict | Confidence |
|---|---|---|
| (1) The proof of Bramas et al.'s Thm 2 (TCS 1082 (2026) 116072) uses only sequential full-cycle schedules, so it covers SSYNC; the published proof has gaps | **Correct.** One more gap should be named (G1 below). | high |
| (2) Theorem 1: PGE with $\varphi = 1$ and exclusive robots is impossible under SSYNC (sequential round-robin), for any $n$ and any colours, with or without chirality; also terminating exploration | **Correct.** The invariant step checks in every case. Minor corrections only (C1–C4). | high |
| (3) Thm 3 ($\varphi = 2$, three oblivious robots) also uses only SSYNC-legal schedules | **Agreed, at medium confidence.** The description of the schedules it uses is slightly wrong (C5). | medium |

No error invalidates a claim.

## 1. The model (task a)

Checked against the TCS author copy, Section 2, and the HAL version of SSS 2024.

- **View at $\varphi = 1$.** The robot sees "the subgraph induced by the nodes within distance $\Phi$". That is the 4-neighbourhood, and a missing node is a wall. An isolated robot that sees no wall therefore has a view (its own colour and four empty nodes) that is invariant under the four rotations.
- **Frames.** The set of indistinguishable transformations always contains the four rotations, and the robots are self-inconsistent ("different transformations may be applied at different rounds"). The global move is $f^{-1}(T(f(V)))$, and the impossibility results explicitly allow algorithms that are not well-defined. So, at every activation, the adversary can send an isolated wall-free robot in any of the four directions, even with chirality.
  - The paper's "set of rules" convention ($T(f(V)) = (f(d), c)$) would force a robot with a symmetric view to stay idle.
  - Theorem 1 covers both readings, because its adversary also handles *Idle*.
- **Exclusivity.**
  - In the paper, an algorithm that puts two robots on one node is "not well-defined", and "exclusive" refers to swaps. The impossibility proofs do not assume the no-swap condition. The paper's Lemma 2 makes tower-freedom a requirement.
  - The report's wording (no towers; swaps not used) matches this.
  - Under single-robot rounds no swap can occur, and the configuration at the Look is the configuration at the Move. So "ordered onto an occupied node" is exactly a tower.
- **Walls.** A robot next to a wall is not isolated in the symmetric sense. Theorem 1 handles this correctly: the outward rule is applied only to isolated, wall-free robots. The entering robot $r$ lies in $Q_{d+1} \subseteq Q_{D-1}$, and every node of $Q_{D+2}$ has 4 neighbours, so $r$ is wall-free. Robots that see walls are never controlled, and are never needed.
- **Init.** The paper requires $Init(G)$ to be non-empty for every grid with at least $n$ lines and columns, and correctness on all of them. The proof needs only one grid and any $C_0$, because the pigeonhole works for every configuration. Correct.

**C1 (Remark 1, "where each assumption is used").** Self-inconsistency is essential and should be listed.
- With a fixed private frame per robot, an isolated robot that has colours (or memory) could keep walking along its own "North".
- The list attributes the ambiguity only to "no common North". Remark 3 mentions self-inconsistency, but only in connection with memory.
- *Fix:* add "*self-inconsistent frames*: the adversary chooses the rotation anew at each Look".

## 2. Theorem 1 (task b)

I re-derived each step.

- **Grid.** The side is $(2D+5)(n+3)$, cut into $(n+3)^2$ blocks.
  - The $(n+1)^2 > n$ interior blocks avoid row and column 0 and $S-1$.
  - $Q_{D+2}$ around the centre of a block is exactly the block, so all its nodes have 4 neighbours.
  - An empty block puts every robot outside $Q_{D+2} \supseteq Q_D$.
  - Verified for $n \le 12$ (`geom.py`). Walls never interfere.
- **Base case.** $P(0)$ is trivial. At time 0, $Q_d$ is empty for every $d \le D$.
- **First crossing.** One robot moves at most one edge per round, so the count in $Q_d$ changes by at most 1. The first round in which the count reaches $n-j$ has $n-j-1$ robots in $Q_d$ before the move. By (a), the mover $r$ comes from ring $d+1$.
- **Corners.** A corner of ring $d+1$ has no neighbour in $Q_d$, so robots never enter at a corner. This is consistent with (b), and checked.
- **$w$ empty.** This is tower-freedom.
- **$r$ is not isolated.**
  - If $r$ were isolated, it would be wall-free (see above), and the adversary would have sent it strictly outward or let it stay. Neither is the inward move to $w$.
  - Robots whose view is not isolated are not controlled by the adversary, and the argument does not need to control them.
- **The helper $s$.** $s$ is on a neighbour of $r$ other than $w$. By (b), that neighbour is not in $Q_d$, and it lies in $Q_{d+2}$. I checked the stronger form (b′): every non-$w$ neighbour of a ring-$(d+1)$ node lies in $Q_{d+2} \setminus Q_d$.
- **Count.** Just before the move, $Q_{d+2} = Q_{D-2j}$ holds at least $(n-j-1) + 2$ robots, which contradicts $P(j)$. The range is right: $d = 2n - 2j - 2 \ge 0$ for $j \le n-1$, and $P(n)$ gives $Q_0 = \{u\}$ never occupied.
- **Fairness.** Round-robin activates each robot infinitely often.
- **Every execution of this schedule is SSYNC-legal** (singleton activations, full cycles).
- **Any $n$ and any grid size.** The square of radius $2n$ fits because the grid is chosen large enough. Only one grid is needed.
- **Terminating exploration.** Node $u$ is never visited. Correct.
- **Memory and colours.** Neither is used. The adversary's choice depends only on the output direction, which can be any function of the robot's internal state. Correct.

**C2 (minor, Theorem 1).** "If some robot is ever ordered onto an occupied node … assume this never happens": this is a correct use of tower-freedom, because that execution is a legal execution of the algorithm. It would help to say explicitly that the frames of non-isolated robots are fixed arbitrarily (deterministically), so the execution is well-defined. The text has "Otherwise $f$ is arbitrary", but only for isolated robots that stay idle.

**C3 (observation, not an error).** The radius $D = 2n$ is far from tight.
- The exhaustive check (below) shows that for $n = 2$, starting outside $Q_1$ already keeps $u$ unvisited. For $n = 3$ the same holds starting outside $Q_2$, within the window.
- The loss seems to be one robot per ring, not one per two rings.
- Nothing in the report depends on this.

**C4 (Section 1 and the Corollary).** Nagahama et al. differ from Bramas et al. not only by towers: they also use multiplicity in views, fixed corner starts, and "solves from some $C_0$". The report's remark "towers are what defeat Theorem 1" is still right: Theorem 1 works from every start, and the only step that breaks is "$w$ is empty".

## 3. Independent computer checks (task c)

- **`geom.py`.**
  - Facts (a), (b), (b′) and (c), and "corners have no inner neighbour", for all nodes with $L_\infty \le 60$.
  - The grid-size construction for $n \le 12$.
  - All pass.
- **`reach.py`: an exhaustive check against all algorithms at once.**
  - **Setup.**
    - Positions only. In a single-robot round, the active robot may stay or move to *any* empty neighbour. An isolated robot may only stay or move strictly outward.
    - This over-approximates every rule table, every number of colours, every frame choice for non-isolated robots, and every activation order (not only round-robin). Moves out of the window $|x|, |y| \le W$ are dropped, which is the only under-approximation.
    - Starts: *all* exclusive configurations with every robot outside $Q_R$.
  - **Results.**
    - $n=1$ ($W=6$): $u$ is unreachable for every $R \ge 0$.
    - $n=2$ ($W=9$): $u$ is reachable only for $R=0$, and unreachable for $R \ge 1$.
    - $n=3$ ($W=7$): $u$ is unreachable for $R = 2, \dots, 6$.
    - With $R = 2n$, the invariant $P(j)$ holds in every reachable configuration.
  - **Controls.** If isolated robots may move inward, $u$ becomes reachable for $n=1$ and $n=2$, so the check is not vacuous.
- **`structured.py`.**
  - **Setup.**
    - The report's concrete adversary, on the proof's finite grid *with walls*, with the robots packed against the empty block.
    - The frames of non-isolated robots are chosen by an ally that prefers the direction closest to $u$. This is the worst case for the proof.
    - Tables: "push forward" (`follow`), "caterpillar" (a perpendicular slide that changes colour), a colour "relay", and two seeded random tables.
    - $n = 2..5$, with 1 or 3 colours.
  - **Results.**
    - $P(j)$ was never violated.
    - The deepest $L_\infty$ distance reached was $\ge D$ in all 40 runs.
    - Two random 3-colour tables stopped on a collision, i.e. they are not exclusive.
- **On `check.py`.**
  - Part 1 is correct.
  - Part 2's frame bookkeeping is consistent: local index $j$ corresponds to global $j + k$, and moves are mapped the same way.
  - Part 2 is vacuous: rerun, it reports "deepest penetration … 0.00 of D", which means no run entered $Q_D$. The report says so honestly.
  - *Suggestion:* cite `review/reach.py` instead, or add an exhaustive check of this kind.

## 4. Claim (1) against the paper (task d)

**What the TCS 2026 proof of Theorem 2 says.**
- "The scheduler selects robots one by one in a round-robin fashion and activates each robot three times so that it performs a full cycle before the next robot is activated."
- Lemma 2 activates only $r$.

Both are SSYNC executions, so the report's reading is correct. The paper never states an SSYNC result: its title, contribution and Table 1 say "asynchronous".

The two gaps named in the report are real:
1. The adversary is "not towards the inside of the fence", where the fence is given by Lemma 1.
2. Lemma 1's proof ("some robots are not crossing and are left behind") is informal.

**G1 (gap to add to the report's Remark 3).** Lemma 1 is *existential*: "There is an execution of A, a grid $G$, a fence $F$ … such that $S$ single-handed crosses $F$."
- Theorem 2 needs it for the *specific* round-robin execution that its adversary produces. The statement as written does not give this.
- The proof sketch supports the stronger form "in every execution that achieves PGE on a large grid", but the stated form does not.
- A second mismatch: Theorem 2's proof considers "the first time at which all the robots are inside $F$", while Lemma 1 provides only a subset $S$ that crosses single-handedly.
- Theorem 1's single target $u$ with nested squares, and the invariant $P(j)$, repairs all three points at once. The report should name the quantifier mismatch explicitly.

**Correctness of the paper's own isolation step.** I checked it. A robot on the inner layer of a width-2 fence has at most one neighbour inside the inner square, and that neighbour is the empty destination. Any robot beside it must therefore be on the fence or outside it, which single-handedness excludes. So the published idea is sound; only its packaging has gaps.

## 5. Claim (3): Theorem 3 at $\varphi = 2$

The proof says "unless otherwise mentioned … when a robot is activated by the scheduler, it atomically executes a full LCM cycle". Pending moves appear only as hypotheses ("no robot has a pending move") in Lemmas 3–4, which hold trivially between SSYNC rounds.

**C5 (Section 0 and the Corollary).** The report says the proof uses only "full-cycle activations of single robots, and rounds that activate all robots". That is not quite accurate:
- Lemmas 3 and 4 use the synchronous scheduler $Sync^9$, which is FSYNC.
- Lemma 4 derives "they cannot move toward each other" from an all-robot round.
- Claim 3 executes $R_1$ "directly on $C_0$ together with the already scheduled rule". That is a *two-robot* simultaneous activation.
- Claim 1 and Claim 2 re-route the schedule with single activations and frame alternation.

All of these are SSYNC-legal (activations of subsets, full cycles), so the conclusion stands.
- *Fix:* say "activations of subsets of robots (one, two, or all), each performing a full cycle".
- I did not re-verify the figure-based case analysis (Figs. 3–5), so medium confidence is appropriate.

**Positive cells of Table 1** ($[12]$, A1, A2, A3) are ASYNC algorithms. Every SSYNC execution is an ASYNC schedule in the paper's phase model (all Looks, then all Computes, then all Moves), so the algorithms are also correct under SSYNC. A minor wording point: the "one open cell" (2 robots, 2 colours, $\varphi = 2$, chirality) is not a row of their Table 1. Say "the one open case adjacent to Table 1".

## 6. Literature (task e)

- An extended web search (SSYNC / semi-synchronous, exclusive, myopic, perpetual grid exploration, $\varphi = 1$) found:
  - Bramas et al. ICDCN 2021 / TCS 2023 (FSYNC);
  - Rauch et al. NETYS 2021 (FSYNC, no chirality);
  - SSS 2024 / TCS 2026 (ASYNC);
  - Nagahama et al. (terminating, towers; its Theorem 1 is an SSYNC proof for 2 robots);
  - the infinite-grid papers (FSYNC).
- None states the SSYNC impossibility for exclusive PGE at $\varphi = 1$.
- Nagahama et al. note that Bramas et al.'s lower bounds also hold for terminating exploration. That supports the report's terminating remark, but it does not concern SSYNC.
- I agree with the report's verdict: the result is implicit in Bramas et al.'s scheduler, and stated here for the first time (moderately high confidence).
- **Caution for later text.** An ASYNC impossibility does *not* in general transfer to SSYNC, because SSYNC is the stronger model. The transfer here rests on the specific schedule. The report states this correctly.
- **Not accessed:** the publisher PDF of TCS 2026 (I used the author copy, cached as text), Google Scholar.

## 7. Required and suggested changes

| Id | Location | Change |
|---|---|---|
| G1 | §4 Remark 3; §0 | Add: Lemma 1 is existential in the execution, while Thm 2 needs it for the adversary's execution; also "all robots" versus subset $S$. |
| C1 | §4 Remark 1 | List self-inconsistent frames as an assumption that is used. |
| C2 | §4 adversary | State that the frames of non-isolated robots are fixed deterministically (any choice). |
| C3 | §4 (optional) | Note that the radius $2n$ is loose (empirically $\approx n-1$). |
| C4 | §2 table, Nagahama row | Mention the other model differences; keep "towers" as the step that breaks. |
| C5 | §0, Corollary | Thm 3 uses one-, two- and all-robot activations, all SSYNC-legal. |
| — | §5 | Part 2 of `check.py` is vacuous; point to an exhaustive check such as `review/reach.py`. |

The report may keep "Theorem 1: high confidence" and "Thm 3: medium".
