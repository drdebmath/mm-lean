# Grid, visibility 1, exclusive perpetual exploration: SSYNC is as weak as ASYNC

Follow-up to `proof/ring-ssync-async-separation.md`, Section 7, item 4 ("the grid lead"). The
survey's question (Ooshita and Tixeuil 2022) asks whether the difference between SSYNC and ASYNC
persists for myopic luminous robots. The lead was this: Bramas, Devismes, Durand, Lafourcade and
Lamani prove that exclusive perpetual grid exploration with $\varphi = 1$ is impossible under ASYNC.
If the same task were solvable under SSYNC, grids would separate the two schedulers.

## Corrections applied

These follow the referee report `proof/grid-ssync-async-separation-review.md`. The referee's
scripts are in `search/grid-sync-sep/review/`. All three claims stand.
1. **G1.** A third gap in the published proof is named (Section 0, Remark 3). Lemma 1 is
   existential in the execution, while Thm 2 needs it for the adversary's own execution. Lemma 1
   also gives a subset $S$, while Thm 2 argues about "all the robots".
2. **C1.** Remark 1 now lists self-inconsistent frames as an assumption that is used.
3. **C2.** The adversary now fixes the frames of non-isolated robots deterministically.
4. **C3.** A remark notes that the radius $2n$ is loose; the referee's check suggests about
   $n-1$.
5. **C4.** The Nagahama row lists the other model differences.
6. **C5.** Thm 3's schedules are described as activations of one, two or all robots, each
   performing a full cycle. "The one open cell" now reads "the one open case next to Table 1".
7. **Section 5.** It now says plainly that Part 2 of `check.py` is vacuous, and records the
   referee's independent checks (`geom.py`, `reach.py`, `structured.py`).

## 0. Status

- **The lead is closed, negatively.** The task is impossible under SSYNC too, for any number of
  robots, any number of colours, with or without common chirality. In fact it is impossible under
  the *sequential* round-robin scheduler, in which one robot at a time performs a full
  Look-Compute-Move cycle. Every such execution is an SSYNC execution. (Theorem 1, Section 4.)
- **So the grid gives no SSYNC/ASYNC separation here.** What it does separate is **FSYNC from
  SSYNC**: under FSYNC the same task is solvable with $\varphi = 1$. It takes 2 robots and 3
  colours with common chirality (Bramas, Lafourcade and Devismes, TCS 2023), or 3 robots and
  3 colours without it (Rauch et al., NETYS 2021).
- **The published ASYNC proof is already an SSYNC proof.** It uses exactly this sequential
  scheduler (TCS 2026, proof of Theorem 2). As written, though, its adversary depends on a fence
  that is chosen only after the execution is fixed, and its Lemma 1 is informal. Lemma 1 is also
  existential ("there is an execution"), while Thm 2 needs a crossing in the adversary's own
  execution. And Lemma 1 gives a subset $S$ that crosses, while Thm 2 reasons about "all the
  robots". Theorem 1 below is a self-contained proof that fixes all three points, with a potential
  argument over nested $L_\infty$-squares.
- **Visibility 2 does not separate them either, by inspection.** Bramas et al.'s other
  impossibility (three oblivious robots, $\varphi = 2$, Theorem 3) also uses only SSYNC-legal
  schedules: activations of subsets of robots (one, two, or all), each performing a full cycle.
  Their algorithms are ASYNC, hence SSYNC. So every cell of their Table 1 has the same answer
  under SSYNC and ASYNC. The one open case next to Table 1 is two robots, two colours,
  $\varphi = 2$, chirality (`proof/grid-two-luminous-async.md`), and it is open under both.
- **Confidence.** Theorem 1: high; the proof is short and fully written out. The reading of their
  Theorem 3: medium; its proof is figure-heavy and we did not re-verify it.
- **No SAT search was needed.** The question was answered by a proof, and on small grids the walls
  are always visible, so small grids say nothing about the obstruction.

## 1. Model

This is the model of Bramas et al. (SSS 2024, Section 2; TCS 2026, Section 2), with the scheduler
changed to SSYNC.

- **Grid.** A finite grid $G$ with $L$ lines and $C$ columns, where $L, C \ge n$ and $n$ is the
  number of robots. The robots do not know $L$ or $C$.
- **Robots.**
  - Anonymous and identical.
  - Luminous: a finite set $Cl$ of colours, and the light is the only persistent memory.
    $|Cl| = 1$ means oblivious.
  - Myopic with $\varphi = 1$: a Look returns the robot's own node and its (at most) 4 neighbours,
    each labelled empty, wall, or with the colour of the robot on it. Diagonal nodes are at
    distance 2, so they are **not** seen.
- **Frames.**
  - The local view is the global view transformed by an indistinguishable transformation $f$. The
    set of these transformations always contains the four rotations; without chirality it also
    contains the reflections.
  - Robots are *self-inconsistent*: $f$ may change at every Look.
  - There is no common North, even with chirality.
  - Rules need not be well-defined. An *ambiguous* rule's global destination depends on $f$, and
    the adversary chooses it.
- **Exclusivity.** Two robots are never on the same node; an algorithm that creates a tower is
  incorrect. Exclusive algorithms must also avoid swaps, but Theorem 1 does not use this.
- **SSYNC.** In each round the scheduler activates a non-empty subset of robots, fairly. The
  activated robots Look at the same configuration and then Compute and Move atomically. The
  *sequential* scheduler activates exactly one robot per round, in round-robin order; it is fair.
- **Initial configurations.**
  - $Init(G)$ is any non-empty set of configurations for each grid; locally defined sets are a
    special case.
  - The algorithm chooses $Init$.
  - It must work from every $C_0 \in Init(G)$, on every grid with at least $n$ lines and $n$
    columns.
- **Perpetual grid exploration (PGE).** Every node is occupied infinitely often.

## 2. Literature

| Paper | Model | Result | Answers or implies the question? |
|---|---|---|---|
| Bramas, Devismes, Durand, Lafourcade, Lamani, SSS 2024 (LNCS, pp. 89–105; HAL hal-04620468); TCS 1082 (2026) 116072 (author copy `sancy.iut.uca.fr/~durand/docs/TCS26.pdf`, read in full for Section 3) | Finite grid, PGE, exclusive, ASYNC, luminous, myopic, self-inconsistent, chirality or not | Thm 2: $\varphi = 1$ impossible, any $n$, any colours, even with chirality. Thm 3: 3 oblivious robots, $\varphi = 2$, impossible even with chirality. Algorithms: 4 oblivious robots with $\varphi=2$ and chirality; 3 robots with 2 colours and $\varphi=2$; 3 oblivious robots with $\varphi=3$ | **Implies the SSYNC answer, though it does not say so.** The proof of Thm 2 uses "the scheduler selects robots one by one in a round-robin fashion and activates each robot three times so that it performs a full cycle", which is an SSYNC execution. Thm 3's proof states "when a robot is activated by the scheduler, it atomically executes a full LCM cycle". It also uses all-robot rounds ($Sync^9$ in Lemmas 3–4) and a two-robot simultaneous activation (Claim 3). All are SSYNC-legal. |
| Bramas, Lafourcade, Devismes, ICDCN 2021; TCS 977 (2023) 114162 | Finite grid, PGE, exclusive, opaque, **FSYNC**, chirality, $\varphi=1$ | 2 robots with 3 colours suffice; optimal. Section 7.2: an ASYNC variant needs $\varphi = 2$ | Gives the FSYNC side, so this is an FSYNC/SSYNC separation, not an SSYNC/ASYNC one. |
| Rauch, Bramas, Devismes, Lafourcade, Lamani, NETYS 2021 | Finite grid, PGE, exclusive, FSYNC, no chirality, $\varphi=1$ | 2 robots impossible; 3 robots with 3 colours suffice | The FSYNC side without chirality. |
| Nagahama, Ooshita, Inoue, IJNC 12(1) 2022 | Finite grid, **terminating**, towers allowed (**not exclusive**), FSYNC/SSYNC/ASYNC. Other differences from Bramas et al.: multiplicity visible in views, fixed corner starts, and "solves from some $C_0$" | With $\varphi = 1$ under SSYNC/ASYNC, 3 robots are necessary; ASYNC algorithms exist with $\varphi=1$ | No. Theorem 1 works from every start. Of all these differences, towers are the one that breaks it, at the step "$w$ is empty": a robot may step onto an occupied node and so is never isolated. This shows that exclusivity is essential. |
| Bramas, Devismes, Lafourcade, infinite grids (SSS 2019, "Infinite grid exploration by disoriented robots"; SIROCCO 2019) and DAM 2025 ("Infinite grid exploration with synchronous myopic robots without chirality") | Infinite grid, FSYNC, exclusive, $\varphi = 1$ | 5 (resp. 6) robots with (resp. without) chirality; the original "test of the fence" | No: FSYNC. The source of the fence technique. |
| Ooshita, Tixeuil, SSS 2018 / 2022 (rings) | Rings, FSYNC/SSYNC/ASYNC, $\varphi=1$ | The origin of the question | Context only. |
| Our `proof/grid-two-luminous-async.md` | Grid, PGE, exclusive, $\varphi=2$, chirality | 2 robots and 3 colours under ASYNC; 2 colours impossible under SSYNC for cohesive algorithms | The only remaining SSYNC/ASYNC grid case for PGE (next to Table 1, not a row of it): open under both. |

**Forward citations of SSS 2024 (Semantic Scholar):**
- "Synthesizing Algorithms to Avoid an Obstacle with a Swarm of Robots" (ICDCS 2026);
- the DAM 2025 infinite-grid paper.

Neither gives an SSYNC grid result. Searches (web, extended mode) for SSYNC, exclusive, myopic
perpetual grid exploration found no positive or negative SSYNC result stated as such.

**Verdict.** The answer, "impossible under SSYNC too", is implied by Bramas et al.'s own proof
technique, but the paper never states it: it phrases Thm 2 for ASYNC and calls its setting the
first asynchronous one. Our contributions are the explicit statement, the observation about the
scheduler, and a rigorous proof. Confidence that no published paper claims an SSYNC algorithm for
this task: high, since one would contradict Thm 2's own proof.

**Not accessed:**
- the publisher version of TCS 2026 (403); the author copy was read;
- Semantic Scholar citation lists for TCS 2023 (rate-limited);
- Google Scholar.

## 3. Method

1. Read the ASYNC impossibility (TCS 2026, Section 3.1) and identify the scheduler it uses.
2. Rewrite the argument so that the adversary is fixed before the execution, with a potential
   over nested $L_\infty$-squares (Section 4).
3. Inspect the proof of Thm 3 for ASYNC-only scheduling (pending moves, stale snapshots) and find
   none.
4. Run a small script for the geometric facts and a demonstration (Section 5).

## 4. Result

For a node $u$ and $d \ge 0$, let $Q_d = \{v : \|v-u\|_\infty \le d\}$, and call
$\{v : \|v-u\|_\infty = d\}$ *ring $d$*. A robot is *isolated* if none of its 4 neighbours holds a
robot, and *wall-free* if all 4 neighbours exist in $G$.

**Geometric facts.**
- (a) Adjacent nodes differ by at most 1 in $\|\cdot - u\|_\infty$.
- (b) A node of ring $d+1$ has at most one neighbour in $Q_d$.
- (c) Every node $v \ne u$ has a neighbour strictly farther from $u$ in $L_\infty$.

All three are immediate, and checked in Section 5.

**Theorem 1.** No algorithm solves PGE on finite grids with $\varphi = 1$ and exclusive robots
under SSYNC, for any number $n$ of robots and any finite (or infinite) set of colours, with or
without common chirality. It already fails under the sequential round-robin scheduler. The same
holds for terminating exploration, since some node is never visited.

*Proof.* Fix an algorithm with $n$ robots, and let $D = 2n$.
- **The grid and the start.** Take a square grid $G$ so large that, for some $C_0 \in Init(G)$
  and some node $u$, every robot lies outside $Q_D$ and every node of $Q_{D+2}$ has all 4
  neighbours in $G$. A side of $(2D+5)(n+3)$ suffices: cut the grid into disjoint $(2D+5)$-squares; at least
  $(n+1)^2 > n$ of them do not touch the border, so one of them holds no robot, and $u$ is its
  centre.
- **The adversary**, fixed now:
  - activate robots one per round, in round-robin order; each does a full cycle;
  - when the activated robot is isolated and wall-free, its view (its own colour, and four empty
    neighbours) is invariant under all four rotations, so whatever its rule outputs, the adversary
    picks the rotation $f$. If the rule says *move*, the adversary makes the global direction one
    that strictly increases the $L_\infty$-distance to $u$, by (c). Otherwise $f$ is arbitrary.
  - for every other activation (a non-isolated robot, or one that sees a wall), $f$ is fixed in
    some deterministic way, for instance the identity. The argument never needs to control these
    robots; the choice only makes the execution well-defined.

  If some robot is ever ordered onto an occupied node, a tower forms and the algorithm is not
  exclusive (that execution is a legal execution of the algorithm); so assume this never
  happens.

*Claim $P(j)$, for $0 \le j \le n$:* at every time, $Q_{D-2j}$ contains at most $n-j$ robots.

- **Base case.** $P(0)$ is trivial.
- **Inductive step.** Assume $P(j)$, let $d = D - 2j - 2$, and suppose that $Q_d$ ever holds
  $n-j$ robots. It holds none at time 0, and in each round one robot moves at most one edge, so
  there is a first round in which the count reaches $n-j$. In that round a robot $r$ moves from
  ring $d+1$ to its unique neighbour $w \in Q_d$, by (b).
  - The node $w$ is empty, by exclusivity.
  - So $r$ is not isolated: otherwise it is also wall-free (it is in $Q_{d+1} \subseteq Q_{D+2}$),
    and the adversary would have sent it outward.
  - So some robot $s$ is on a neighbour of $r$ other than $w$, and by (a) and (b) $s \in
    Q_{d+2} \setminus Q_d$.
  - Just before the move, $Q_{d+2} = Q_{D-2j}$ therefore contains the $n-j-1$ robots in $Q_d$,
    plus $r$, plus $s$: that is $n-j+1$ robots. This contradicts $P(j)$.

So $P(n)$ holds: $Q_0 = \{u\}$ is never occupied. The execution is a fair SSYNC execution, so
PGE fails. $\square$

**Remarks.**
1. **Where each assumption is used.**
   - *Exclusivity*: $w$ empty. With towers, Nagahama et al. explore under ASYNC with $\varphi=1$.
   - *No common North*: the isolated robot's move is ambiguous. With a compass, one robot can
     sweep the grid.
   - *Self-inconsistent frames*: the adversary chooses the rotation anew at each Look. With a
     fixed private frame per robot, an isolated robot with colours (or memory) could keep walking
     along its own "North".
   - *$\varphi = 1$*: a robot entering $Q_d$ sees no robot inside $Q_d$.
   - *Scheduler*: only single-robot rounds are used, and under them the configuration seen at the
     Look is the one at the Move.
2. **Why FSYNC escapes.** Two adjacent robots move in parallel in the same round and stay
   adjacent. In the proof, the helper $s$ is "left behind" only because rounds are sequential.
3. **The fix to the published proof.** The proof of Thm 2 says the adversary sends ambiguous
   isolated moves "not towards the inside of the fence". The fence comes from Lemma 1, which is
   applied to the execution and so is chosen after the adversary. Lemma 1's counting ("some
   robots are left behind") is informal. Using a single target $u$ and the invariant $P(j)$
   removes these issues. A third gap (from the referee, G1) is about quantifiers. Lemma 1 is
   existential: "there is an execution of A, a grid $G$, a fence $F$ … such that $S$
   single-handed crosses $F$". Thm 2, however, needs the crossing to happen in the specific
   round-robin execution that its adversary produces. Moreover, Thm 2's proof considers "the
   first time at which all the robots are inside $F$", while Lemma 1 gives only a subset $S$.
   The fixed target $u$ and the invariant $P(j)$, which hold in the adversary's own execution
   and count robots in nested squares rather than whole groups, repair all three points. The
   paper's local isolation step itself is sound: a robot on the inner layer of the fence has at
   most one inner neighbour, the empty destination. Robot memory does not matter: the argument
   holds even with unbounded internal memory, because frames are self-inconsistent.
4. **The radius is loose.** $D = 2n$ loses one robot every two rings. The referee's exhaustive
   check (`review/reach.py`) suggests the true loss is about one robot per ring. For $n = 2$,
   starting outside $Q_1$ already keeps $u$ unvisited; for $n = 3$, starting outside $Q_2$
   does, within the window. Nothing here depends on this.

**Corollary.** For exclusive PGE on finite grids, SSYNC and ASYNC have the same solvability in
every cell of Bramas et al.'s Table 1:
- $\varphi = 1$: impossible under both (Theorem 1).
- 3 oblivious robots, $\varphi = 2$: impossible under both, *by inspection* of their Thm 3,
  medium confidence. Its schedules activate one, two (Claim 3) or all ($Sync^9$, Lemmas 3–4)
  robots, each for a full cycle, which SSYNC allows. Pending moves appear only as the hypothesis
  "no robot has a pending move", which holds trivially between SSYNC rounds.
- The positive cells: ASYNC algorithms, hence SSYNC.

FSYNC differs from both at $\varphi = 1$.

## 5. Computer checks

`search/grid-sync-sep/check.py` takes 2 CPU-seconds.
- **Part 1** checks facts (a), (b) and (c) exhaustively for all nodes with $L_\infty \le 40$.
- **Part 2** is a demonstration only. It runs the adversary of Theorem 1 against 300 random rule
  tables (2–5 robots, 1–4 colours) and asserts $P(j)$ at every step. No violation occurred.
  **This part is vacuous**: rerun, it reports a penetration of "0.00 of D", that is, no run ever
  entered $Q_D$. It tests nothing about the invariant step, and the proof does not depend on it.

**The referee's independent checks** (`search/grid-sync-sep/review/`, about 15 CPU-seconds):
- **`geom.py`.**
  - Facts (a), (b) and (c) for all nodes with $L_\infty \le 60$.
  - Fact (b′): every neighbour of a ring-$(d+1)$ node other than $w$ lies in
    $Q_{d+2} \setminus Q_d$.
  - Corners have no inner neighbour.
  - The grid-size construction for $n \le 12$.
- **`reach.py`: exhaustive, against all algorithms at once.**
  - In each single-robot round, the active robot may stay or move to any empty neighbour. An
    isolated robot may only stay or move strictly outward.
  - This over-approximates every rule table, every number of colours, every frame choice for
    non-isolated robots, and every activation order. The only under-approximation is that moves
    out of the window are dropped.
  - Starts: all exclusive configurations outside $Q_R$.
  - Results: for $n = 1$, $u$ is never reached. For $n = 2$, it is reached only when $R = 0$. For
    $n = 3$, it is never reached for $R = 2, \dots, 6$. With $R = 2n$, $P(j)$ holds in every
    reachable configuration.
  - Control: if isolated robots may move inward, $u$ becomes reachable for $n = 1, 2$.
- **`structured.py`.**
  - The concrete adversary of Theorem 1, on the proof's grid with walls.
  - Non-isolated frames are chosen by an ally of the robots: the worst case for the proof.
  - Tables: push-forward, caterpillar, colour relay, and random; $n = 2..5$.
  - $P(j)$ was never violated, and no robot got closer than $D$ to $u$ in any of the 40 runs.

## 6. Caveats

- Theorem 1 concerns the standard model of Bramas et al.: exclusive robots, no common North, and
  a 4-neighbour view at $\varphi=1$.
  - A model where $\varphi=1$ includes diagonals (8-neighbourhood) is not covered. There, fact (b)
    fails, since a ring-$(d+1)$ node sees up to 3 nodes of $Q_d$.
  - A model with a global compass is not covered.
- The statement about $\varphi = 2$ (Thm 3) relies on reading their proof, not on re-proving it.
- "Separation" is meant here as solvability with the same resources, as in the survey's question.
  Time complexity is not considered.

## 7. What remains open

1. **An SSYNC/ASYNC separation for myopic luminous robots** remains open on grids as well as on
   rings. The grid lead from `proof/ring-ssync-async-separation.md` is closed.
2. **The one grid PGE cell not settled under either scheduler:** 2 robots, 2 colours,
   $\varphi = 2$, common chirality (`proof/grid-two-luminous-async.md`). A separation would need
   it to be solvable under SSYNC and not under ASYNC. Our Theorem B there shows that cohesive
   algorithms fail already under SSYNC, which makes this unlikely.
3. **Other places to look:**
   - terminating exploration with towers on grids (Nagahama et al.), where the published SSYNC and
     ASYNC bounds coincide;
   - tasks where the ASYNC lower bound uses pending moves or stale snapshots in an essential way,
     unlike the two grid proofs examined here.
