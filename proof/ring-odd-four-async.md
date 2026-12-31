# Four oblivious robots on odd rings under ASYNC: terminating exploration

Survey: `problems/oblivious-exploration.json`, variants `ring` (ASYNC) and `ring-ssync` (SSYNC).
Open question (variant `ring`): *"Can four robots explore and stop on every ring of odd size $n$
under ASYNC? Four suffice under SSYNC for odd $n > 7$; the question is posed in [Lamani2010Ring]."*

Code: `search/ring-odd-async/`. Date: 21 October 2026.

**Corrections applied** (from the referee report `proof/ring-odd-four-async-review.md`; referee
scripts in `search/ring-odd-async/review/`):
- **L1.** The line-23 defect is in the printed pseudo-code; the paper's proofs of Lemmas 6 and 8
  describe the corrected rule. The referee's simpler SSYNC counterexample, from $\{1,3,5,7\}$, is
  added (§4.1).
- **T1.** Two interpretation choices that were not listed are now listed (§3): the metric for
  "closest isolated robot", and configurations with two towers or a tower of $\ge 3$.
- **T2, T3.** Theorem 1 now:
  - names the three stale moves;
  - says that for $n \ge 15$ the single on node 8 is not activated before $C_5$;
  - lists the exact conditions behind $n \ge 13$;
  - notes that for $n = 13$ the proof does not depend on the twin-distance reading.
- **A1.** The ASYNC livelocks rely on the "everybody stays" convention for configurations the
  paper does not specify. The referee showed for $n = 9, 11$ that the livelock survives without
  them; for $13 \le n \le 21$ this is unchecked. The state counts for $n = 9, 11$ are complete.
- **F1–F3.** Lemma 2 now has the induction on sequential reachability, set-valued moves for
  symmetric views, and the fairness remark for the "only if" direction.
- **S1–S3.** Lemma 3 now:
  - is stated for undirected edges, with the correct partner for each sign of move;
  - calls the 4-block's move an *inward* A-move;
  - restricts the non-persistence conclusion to the family in which each $X$ enables only its
    lagging twin. §0 is changed to match.

## 0. Status in one paragraph

**Not solved.** The question stays open, but this report settles part of it:

- **The SSYNC algorithm fails under ASYNC.** Exploration-odd [Lamani2010Ring, appendix A] was
  transcribed faithfully. Read literally, it is wrong even under SSYNC. With a one-line
  correction it is correct under SSYNC for every odd $n$ with $9 \le n \le 21$, which an
  exhaustive model check confirms. Under ASYNC it fails for every odd $n$ with
  $9 \le n \le 21$ (model check). A hand-checked execution shows that it fails for **every odd
  $n \ge 13$** (Theorem 1): the robots stop after visiting only nodes $1,\dots,8$.
  Theorem 1 is a counterexample to the algorithm. It is not an impossibility result.
- **What a repair must achieve.** Lemma 2 gives a sufficient condition for ASYNC correctness:
  the algorithm is *persistent* and correct under the sequential scheduler. Lemma 3 and a MaxSAT
  computation show that persistence cannot hold within one natural family of algorithms. In that
  family, every symmetric configuration makes one towerless twin move toward the S-tower-plan,
  and every configuration $X$ reached when only one twin has moved enables only its lagging twin
  (completion):
  - at least $h-2$ conflicts are unavoidable for $h = 3,\dots,10$, where $n = 2h+1$;
  - the S-tower-plan and the 4-block always conflict.

  So an ASYNC algorithm that stays in this family must tolerate at least one race, in which a
  robot moves on a snapshot that is out of date. An algorithm outside the family, for example one
  whose $X$ enables two robots, is not excluded.

I found neither an ASYNC algorithm nor an impossibility proof.

## 1. Model

This is the model of [Lamani2010Ring], which the survey adopts.

- **Ring.** An anonymous, unoriented ring with $n$ nodes, $n$ odd. There is no common chirality.
  When a robot's snapshot is symmetric and it decides to move, the adversary chooses the
  direction.
- **Robots.** $k = 4$ robots that are anonymous, oblivious and deterministic, with no
  communication. Each Look shows the whole ring with *global weak multiplicity detection*: for
  each node, whether it is empty, holds one robot, or holds a tower (two or more robots).
- **Initial configuration.** Any configuration without towers. The algorithm must work from
  every such configuration. The robots do not know $n$, but every snapshot shows the whole ring,
  so $n$ can be read from it.
- **Towers** may be formed during the execution, and every final configuration must contain one
  (survey primer: a final configuration without towers could also be a start).
- **ASYNC (CORDA with instantaneous moves),** following [Lamani2010Ring, §2]:
  - Look, Compute and Move of different robots interleave arbitrarily.
  - A Move is instantaneous: a robot is always seen on a node, never on an edge.
  - A robot may move on a snapshot that is out of date.
  - The scheduler is fair: every robot completes infinitely many cycles.

  In the model checker, a robot is either idle or holds one *pending* move, whose direction was
  fixed at its Look. A Look whose result is "stay" is a complete null cycle. This is exactly the
  CORDA semantics with atomic moves. Because moves are instantaneous, the only effect of
  asynchrony is a pending move computed from a configuration that no longer exists.
- **SSYNC (ATOM).** Each round, a non-empty set of robots chosen by the adversary executes atomic
  cycles together.
- **Terminating exploration:**
  1. every node is visited by some robot;
  2. eventually a configuration is reached in which no robot is pending and every robot's
     decision is "stay". No robot moves again after that.

  Termination does not have to be detected explicitly: a configuration in which everyone stays
  is final.

## 2. Literature

A background agent searched the literature (arXiv, Semantic Scholar, forward citations of
[Lamani2010Ring], about 40 citing papers, and the verification and synthesis papers). I read
[Lamani2010Ring] (arXiv version) in full myself.

| paper | model | result | answers the question? |
|---|---|---|---|
| Lamani, Potop-Butucaru, Tixeuil, SIROCCO 2010 (arXiv 0910.0832) | as in §1 | 4 robots impossible for even $n$ (Lemma 1, proved in ATOM, so it also holds in CORDA); 5 robots in CORDA when $\gcd(n,5)=1$; appendix: Exploration-odd, 4 robots, **ATOM only**, odd $n>7$ | It **poses** the question (conclusion, item 2). The abstract's claim that "less than five" is infeasible is proved only for even $n$. |
| Devismes, Petit, Tixeuil, TCS 2013 (RR-6838, 2009) | SSYNC, probabilistic | 3 robots never suffice; 4 probabilistic robots suffice for $n>8$ | Gives only the lower bound of 4. |
| Flocchini, Ilcinkas, Pelc, Santoro, Algorithmica 2013 | ASYNC | impossible when $k \mid n$; $k \ge 17$ coprime with $n$ suffices | No ($4 \nmid n$ for odd $n$). |
| Ilcinkas, LNCS 11340 (2019), survey | — | "4 robots can explore the rings of odd size in Ssync" | Says nothing on ASYNC, so it is still open. |
| Bérard et al., Distributed Computing 2016 | model checking, all three schedulers | checks the Flocchini et al. algorithm (terminating) and the Blin et al. algorithm (perpetual; finds a bug) | The 4-robot algorithm is not checked. |
| Sangnier et al., FMCAD 2017 / FMSD 2020 | parameterised verification | safety decidable for FSYNC and SSYNC; perpetual exploration | Terminating exploration is left as future work. No. |
| Doan–Bonnet–Ogata 2016; Doan–Riesco–Ogata 2019; Millet et al. SSS 2014; Bonnet et al. 2014; Balabonski et al. (Pactole) 2018/19; Aminof, Rubin et al. | verification and synthesis | other algorithms or problems | No. |
| Datta, Lamani, Larmore, Petit 2013–15; Ooshita, Tixeuil 2022 | myopic robots (the latter with lights) | 4 luminous myopic robots work under ASYNC | Different model (robots are not oblivious, or vision is limited). No. |
| Devismes et al., grids (SSS 2012; Comput. J.) | ASYNC, towers | 3 robots on grids | Grids only. No. |

**Verdict.** No published work answers the question, for or against: confidence about 85%. As
far as I could find, nobody has observed before that Exploration-odd itself fails under ASYNC.
Its own authors state only that it is designed for ATOM.

**Not accessed:**
- Lamani's PhD thesis (Amiens, 2013), which may contain an extended version;
- Millet's thesis;
- the full texts of Doan–Riesco–Ogata 2019 and Pactole ICDCN 2018;
- the SIROCCO version of [Lamani2010Ring] (only the arXiv version was read);
- a complete Google Scholar list of citing papers.

## 3. Method

1. **Transcription** (`paper.py`) of Algorithms 5–8 of the appendix. The following points are
   ambiguous in the text and are resolved as follows:
   - **Algorithm 5.** As printed, a configuration with a tower but no S- or A-tower-plan would run
     Phase 1. It is read with its evident intent:
     - a tower-block or tower-sole configuration stays;
     - otherwise a configuration with a tower runs Phase 3;
     - otherwise an S- or A-tower-plan runs Phase 2;
     - otherwise Phase 1 runs.
   - **Distances in Algorithm 6.** For a symmetric configuration without towers, $n$ odd forces
     two twin pairs and an empty axis node. Distance(me, symRobot) is the length of the hole
     between the twins:
     - it is even ($2a$) for the pair whose hole contains the axis node;
     - it is odd ($2b+1$) for the other pair.

     distance(RobotAxes) $= c$ is the hole between the two robots on one side of the axis.
   - **Line 23 of Algorithm 6.** Read literally ("even and $>2$"), the even pair also moves
     outward when its distance is 2. Together with the odd pair this can create two towers.
     This is a defect of the printed pseudo-code: the `else` of line 27 is aligned with line 23.
     It is not a defect of the paper's reasoning, because its proofs of Lemmas 6 and 8 assume
     that only R3 and R4 (the odd pair) move there. The *fixed* reading lets only the odd pair
     move, as those proofs intend. Both readings were checked.
   - **Phase 3.** "Distance from the tower" is the shortest-path distance. Only single robots
     move; tower robots never do. "Isolated" means that no neighbouring node is occupied.
   - **"Closest isolated robot"** (line 35) is measured by the hole between the robot and the
     block, not by the shortest-path distance. This choice is immaterial: the referee's
     shortest-path variant gives identical tables for $n = 9, 11, 13$.
   - **Configurations with two towers, or with a tower of $\ge 3$ robots,** which the paper
     does not specify: every robot stays. Under SSYNC with the fixed reading these
     configurations are unreachable (checked for $n = 9, 11$), so §4.1 does not depend on the
     choice. Neither do Theorem 1 nor the $n = 9, 11$ exploration witnesses. Under ASYNC such
     configurations are reachable; see the livelock remark in §4.2.
   - **Multiplicity detection.** Every configuration used in Theorem 1 and in the witnesses
     contains at most one tower, of exactly 2 robots. There, weak and strong multiplicity
     detection give the same view.
2. **Exhaustive model checker** (`mc.c`) for SSYNC and ASYNC. It reads a decision table over all
   multisets of 4 positions and checks two properties:
   - **(L) Liveness:** Tarjan's algorithm on the labelled state graph, reduced by rotation. It
     looks for a reachable strongly connected component of non-final states whose internal edges
     include a complete cycle of every robot. Such a component is a fair execution that never
     terminates.
   - **(E) Exploration:** a breadth-first search from all starts that avoid node 0, never stepping
     onto node 0. Reaching a final state means the robots stop without visiting node 0. By
     rotation, checking node 0 covers every node. The search prints the shortest witness.
3. **Structural analysis** of what an ASYNC repair needs (Lemmas 2 and 3). It uses a SAT/MaxSAT
   model of "symmetric strategies with completion" (`symstrat.py`, `minconf.py`).

## 4. Results

### 4.1 Exploration-odd under SSYNC (confirmation, with a correction)

With the fixed line 23, the exhaustive model check finds Exploration-odd correct under SSYNC for
every odd $n$ with $9 \le n \le 21$: liveness and exploration hold from all starts without
towers. It fails for $n = 5, 7$ (livelock), which the paper excludes ($n > 7$). The literal
line 23 fails under SSYNC for every odd $n \le 21$: two towers form and the robots stop early.
So the paper's SSYNC claim holds, with a one-line correction, on the checked range.

**A simple SSYNC counterexample to the literal line 23** (the referee's, checked by
`review/literal_ssync.py` for every odd $n$ from 9 to 39). It works for every odd $n \ge 9$.
- **Start $\{1,3,5,7\}$.** The holes are $2,2,2,n-6$, so:
  - the A twins are $\{3,5\}$ with $E = 2$;
  - the B twins are $\{7,1\}$ with $O = n-6$;
  - $c = 2$.

  Since $E \ne O+1$, the literal rule moves both pairs outward.
- **Round 1.** Only the robots on 1 and 3 are activated. Both move to node 2, giving a tower on 2
  and singles on 5 and 7.
- **Phase 3.** The single on 5 is isolated, and no robot is at distance 1 or 2, so it moves away
  from the tower, to 6.
- **Result.** The singles on 6 and 7 are adjacent, so neither is isolated. The configuration is
  not a tower-sole and nobody moves. Only nodes 1, 2, 3, 5, 6, 7 were visited.

### 4.2 Exploration-odd fails under ASYNC

**Theorem 1.** For every odd $n \ge 13$, Exploration-odd (with either reading of line 23) does
not solve terminating exploration under ASYNC. There is a fair ASYNC execution, from a start
without towers, that reaches a final configuration after visiting only nodes $1, \dots, 8$.

*Proof.* Nodes are numbered $0, \dots, n-1$. A pending move is written $p\pm$. "Hole" means the
gap measured in edges.

- **$C_0 = \{1,4,5,8\}$.** The holes are $3,1,3,n-7$, so $C_0$ is symmetric:
  - pair $\{4,5\}$ across hole $1$ (odd distance, $O=1$);
  - pair $\{8,1\}$ across hole $n-7$ (even distance, $E = n-7 \ge 6$);
  - $c = 3$.

  Since $E \ne O+1$, line 23 applies. The even pair has $E > 2$ but $c \ne 1$, so it does not
  move (the two readings differ only when $E=2$). The odd pair moves away from each other
  (lines 28–29): $4 \to 3$ and $5 \to 6$. Robots 4 and 5 both Look: $4-$, $5+$.
- **Robot 4 moves: $C_1 = \{1,3,5,8\}$** (5 still pending $+$). The holes are $2,2,3,n-7$, so
  $C_1$ is asymmetric, with inter-distance $d=2$ and one $2$.block of size 3, $\{1,3,5\}$.
  Lines 40–42: since $d>1$, the border robots move toward the block, $1 \to 2$ and $5 \to 4$.
  Robot 1 Looks: $1+$.
- **Robot 5 executes its stale move $5 \to 6$: $C_2 = \{1,3,6,8\}$** (1 pending $+$). The holes
  are $2,3,2,n-7$, so $C_2$ is symmetric:
  - pair $\{3,6\}$ across hole 3 ($O=3$);
  - pair $\{8,1\}$ across hole $n-7$ ($E=n-7 \ge 6 \ne O+1$);
  - $c=2$.

  As before, only the odd pair moves away from each other: $3 \to 2$, $6 \to 7$. Robot 3 Looks:
  $3-$.
- **Robot 1 executes its stale move $1 \to 2$: $C_3 = \{2,3,6,8\}$.** Then robot 3 executes
  $3 \to 2$, giving $C_4$: a tower on node 2 and single robots on 6 and 8.
- **$C_4$, Phase 3 (Algorithm 8).** No robot is at distance 1 or 2 from the tower, and there is
  no tower-guide (node 4 is empty). By lines 15–17, isolated robots not at distance $(n-1)/2$
  move away from the tower. Robot 6 Looks and moves to 7: $C_5$ = tower on 2, singles on 7
  and 8.

  For $n \ge 15$ the single on node 8 is also enabled in $C_4$: it is isolated, and its
  distance 6 differs from $h$. (For $n = 13$, $h = 6$, so it is not enabled.) The adversary does
  not activate it before robot 6 has moved. Its next Look takes place in $C_5$, where it stays.
- **$C_5$ is final.** It is neither a tower-block nor a tower-sole (the distances to the tower
  are 5 and 6). No robot is at distance 1 or 2, and there is no tower-guide. Both singles are
  adjacent, so neither is isolated, and lines 15–17 move nobody. Every robot stays, and no robot
  is pending.

So the execution ends in $C_5$. After that every robot completes null cycles forever, so the
execution is fair. The nodes visited are $\{1,\dots,8\}$, and node 0 and nodes $9,\dots,n-1$ are
never visited. $\square$

The execution contains three stale moves:
- robot 5 at $C_1 \to C_2$ (in $C_1$ it is prescribed $-1$, but it moves $+1$);
- robot 1 at $C_2 \to C_3$ (nothing is prescribed for it in $C_2$);
- robot 4 at $C_3 \to C_4$.

The proof needs $n \ge 13$ at four points:

| condition | why it holds for $n \ge 13$ |
|---|---|
| $C_0$ and $C_2$ symmetric, with $E = n-7$ even and $\ge 6$ | $n$ is odd and $n \ge 13$ |
| $C_1$ asymmetric (holes $2,2,3,n-7$) | $n-7 \ne 2, 3$ |
| $E \ne O+1$ in $C_2$ | $n-7 \ne 4$, i.e. $n \ne 11$ |
| in $C_5$, the singles are at distances 5 and 6 from the tower, both $\le h$ and unequal | $n \ge 13$ |

For $n = 13$, the shortest-path reading of the twin distances agrees with the hole reading on
$C_0$ and $C_2$, so the proof does not depend on that interpretation choice. The referee replayed
the execution with an independent simulator for $n = 13, \dots, 25$, under both readings of
line 23.

Rings with $n = 9$ and $n = 11$ have counterexamples found by the model checker. For $n=11$:
start $\{1,4,6,10\}$, 12 steps, final state with a tower on 9 and singles on 1 and 2. For $n=9$:
start $\{1,3,6,7\}$, final state with a tower on 2 and singles on 6 and 7. Full traces are
printed by `mc`. For every odd $9 \le n \le 21$ there is also a fair livelock (property L
fails).

The livelocks were found with the "everybody stays" convention for configurations the paper does
not specify (two towers, or a tower of $\ge 3$). Such configurations are reachable under ASYNC.
For $n = 9, 11$ the referee deleted all of them and found that a fair livelock still exists
(`review/live_robust.py`), so the livelock does not depend on the convention. For
$13 \le n \le 21$ this has **not been checked**, so the livelock verdict there holds only under
the convention. The exploration failures, including Theorem 1, never use these configurations.

**The mechanism.** In a symmetric configuration both twins Look. One moves and breaks the
symmetry, the algorithm then moves a third robot, and the stale twin moves afterwards. Bérard et
al. found the same kind of race in the perpetual algorithm of Blin et al.

### 4.3 What an ASYNC algorithm must achieve

**Definition.** For a robot $L$ in configuration $C$, let $M_C(L)$ be the set of moves the
algorithm allows it. This set has two elements when $L$'s view is symmetric and it decides to
move, because the adversary chooses the direction. An algorithm is *persistent* if the following
holds for:
- every configuration $C$ reachable under the sequential scheduler;
- any two distinct robots $L, R$ that are enabled in $C$;
- every $m_L \in M_C(L)$ and every $m_R \in M_C(R)$.

Then, if $C'$ is the configuration reached when $R$ executes $m_R$, we have $m_L \in M_{C'}(L)$.

**Lemma 2.** If an algorithm is persistent, it solves the problem under ASYNC if and only if it
solves it under the weakly fair sequential scheduler. The sequential scheduler moves one enabled
robot at a time; weakly fair means that a robot enabled forever eventually moves.

*Proof.*

**"Only if".** A weakly fair sequential execution is an ASYNC execution. Each move is a Look
immediately followed by a Move. A robot that never moves is not enabled forever, so it is
disabled infinitely often. Insert its Looks at those moments: they are null cycles that do not
change the configuration, and they make it complete infinitely many cycles, as ASYNC fairness
requires.

**"If".** By induction on the ASYNC execution, the following two facts hold at every moment:
1. the current configuration $C$ is reachable under the sequential scheduler;
2. every pending robot $L$ holds a move in $M_C(L)$.

Initially both hold: no robot is pending and the start is reachable. At each step:
- **A Look of an idle robot** creates a pending move in $M_C$ and leaves $C$ unchanged, so both
  facts are kept.
- **A Move by $R$** executes a move $m_R \in M_C(R)$, by fact 2. So the new configuration $C'$ is
  a sequential successor of $C$, which gives fact 1 for $C'$. Persistence applies at $C$, which
  is sequentially reachable by fact 1. It shows that every other pending robot $L$ still holds a
  move in $M_{C'}(L)$, which gives fact 2 for $C'$.

So every executed move is allowed at the moment it is executed. Erasing the Looks turns the
ASYNC execution into a sequential execution with the same configurations. It is weakly fair: a
robot enabled forever eventually Looks, its move stays allowed by persistence, and it eventually
Moves. $\square$

Lemma 2 is the natural way to "argue that stale snapshots are harmless". Exploration-odd is not
persistent: in $C_1$ above, robot 5 was enabled in $C_0$ but loses its move after robot 4 moves.

**Symmetric configurations.** For $n$ odd and 4 robots without towers, a symmetric
configuration has exactly one axis. The axis node is empty, and the robots form two twin pairs:
- pair A across a hole $2a$ that contains the axis node;
- pair B across a hole $2b+1$ that contains the axis edge;
- side holes $c$, with $a+b+c = h = (n-1)/2$.

Any move there is a twin move, and the adversary can keep the execution symmetric. Write $X$ for
the asymmetric configuration reached when only one twin has moved. Persistence forces the
lagging twin to stay enabled in $X$ with the same move ("completion").

**Lemma 3 (obstruction to completion).** Consider a twin move from a symmetric configuration and
let $X$ be the configuration after one twin has moved. Write a point as $(a,b)$, with
$c = h-a-b$. The lemma is stated for *undirected edges*: an edge joins two symmetric
configurations that differ by one twin move.
- **A-edges.** The A-edge $\{(a,b),(a-1,b)\}$ and the A-edge $\{(b+1,a-1),(b,a-1)\}$ give the
  same $X$. Seen from each move:
  - the inward A-move of $(a,c,b)$ (hole $2a \to 2a-1$; holes of $X$:
    $(c, 2a-1, c+1, 2b+1)$) has as partner the inward A-move of $(b+1, c, a-1)$;
  - the outward A-move of $(a,c,b)$ (hole $2a \to 2a+1$; holes of $X$:
    $(c, 2a+1, c-1, 2b+1)$) has as partner the outward A-move of $(b, c, a)$.
- **B-edges.** The B-edge $\{(a,b),(a,b-1)\}$ and the B-edge $\{(b,a),(b,a-1)\}$ give the same
  $X$. Seen from each move:
  - the inward B-move of $(a,c,b)$ (hole $2b+1 \to 2b$; holes of $X$: $(c, 2a, c+1, 2b)$) has
    as partner the inward B-move of $(b, c, a)$;
  - the outward B-move of $(a,c,b)$ (hole $2b+1 \to 2b+2$; holes of $X$:
    $(c, 2a, c-1, 2b+2)$) has as partner the outward B-move of $(b+1, c, a-1)$.
- No other twin move gives the same $X$.
- A self-paired edge gives a symmetric $X$. Self-paired means $a = b+1$ for the A-edge with
  larger endpoint $(a,b)$, and $a = b$ for the B-edge.

For distinct partner edges, the lagging robots in $X$ differ. The referee's `review/partners.py`
confirms all of this by brute force for $h \le 12$. In particular:

1. **S-tower-plan and 4-block.** The S-tower-plan $(1,1,h-2)$ builds the tower by an inward
   A-move: the A twins step onto the axis node. The 4-block $(h-1,1,0)$ has no towerless twin
   move other than its inward A-move: the A hole $2h-2$ shrinks, giving holes
   $(1, 2h-3, 2, 1)$. These two edges are partners, so they give the same $X^\ast$: a $1$.block
   of size 3 plus a robot at distance 2. In $X^\ast$ the lagging robot is:
   - for the S-tower-plan, the middle of the block, moving toward the end next to the isolated
     robot;
   - for the 4-block, the far end, moving outward.

   So persistence forces $X^\ast$ to enable *both* robots. Hence no algorithm that uses both
   steps is persistent *if each $X$ enables only its lagging twin*. Persistence alone does not
   forbid enabling both. Following that option one step leads to $(h-2,2,0)$, where persistence
   would force the adjacent B twins to step onto each other. That move lies outside the family
   below, but it is not excluded for all algorithms.

   Exploration-odd is not persistent in any case. Its Phase 2 rule at $X^\ast$ matches neither
   completion, and the step $C_0 \to C_1$ of Theorem 1 already violates persistence.
2. **The family as a whole.** Consider the algorithms in which:
   - every symmetric configuration without towers makes one towerless twin move;
   - the twin moves are acyclic and lead to the S-tower-plan;
   - every $X$ enables only its lagging twin, with that twin's move (completion).

   Within this family, at least $h-2$ partner conflicts are unavoidable for every
   $h = 3, \dots, 10$ ($n = 7, \dots, 21$), by an exact MaxSAT optimum (`minconf.py`). A
   conflict means two used twin moves that share the same $X$, or a used move whose $X$ is
   itself symmetric. The count does not include the S-tower-plan/4-block conflict at $X^\ast$,
   because the tower step has no encoded move. The referee reran $h = 3, \dots, 8$ (minimum) and
   $h = 3, \dots, 9$ (unsatisfiable) and got the same results. The plain SAT version (`symstrat.py`), with no conflict allowed, is
   unsatisfiable for $h = 3, \dots, 9$.

   Allowing an $X$ to enable *both* lagging robots does not help either. Persistence then forces
   the configurations on both sides to alternate inward moves of the A pair and the B pair along
   a whole chain. When the chain ends ($a = 1$ or $b = 0$), the final step is a self-paired move
   or leaves the B hole unvisited. This was worked out by hand and is not part of a proof.

**What this means for the open question.** Completion alone cannot make a 4-robot ASYNC
algorithm for odd rings safe, within the family above. Such an algorithm must either leave the
family, for example by letting an $X$ enable two robots in a persistent way, or tolerate at least
one stale twin move and argue directly that the race is harmless. One candidate race is
$X^\ast$:
- if the far end's stale move fires after the tower forms, it is an ordinary outward step of the
  tower phase;
- if it fires first, the stale tower move of the middle robot lands in the symmetric
  configuration $(h-2, 2, 0)$.

A "visited-arc" invariant could absorb this: at the moment the tower forms, the arc from one
single through the tower to the other single has been visited. That route is the most promising
one I see, but I have not completed it.

## 5. Computer checks

All runs are in `search/ring-odd-async/`. `sh run_all.sh` regenerates `results.txt` in about
2 s of CPU. `minconf.py 3 10` takes 55 s. The total CPU used was about 2 minutes, on one core.

| n | SSYNC, fixed | SSYNC, literal | ASYNC, fixed | ASYNC, literal |
|---|---|---|---|---|
| 5, 7 | livelock | livelock | fails | fails |
| 9 to 21 (odd) | **correct** | fails (L and E) | **fails** (L and E) | fails (L and E) |

- Reachable state counts for SSYNC with the fixed reading: 600 ($n=9$) to 8112 ($n=21$),
  rotation-reduced.
- For ASYNC: about $2.6\cdot10^4$ to $4.3\cdot10^5$ states. The search stops at the first bad
  component, so in general these counts may be partial. For $n = 9, 11$ the referee's
  independent search shows that they are complete: $9 \times 26268$ and $11 \times 51090$
  labelled states.
- The counterexample of Theorem 1 is exactly the shortest witness printed for
  $n = 13, 15, \dots, 21$.
- **Validation of the checker.** It reproduces the paper's SSYNC claim for $n \ge 9$, and the
  paper's $n > 7$ bound, which the checker confirms by failing at $n = 5, 7$. It also finds the
  two-tower bug of the literal line 23, where the printed pseudo-code disagrees with the
  paper's proofs of Lemmas 6 and 8. No independent
  ASYNC-correct 4-robot algorithm exists to test it against.

## 6. Caveats

- Theorem 1 is about my transcription of an informally specified algorithm.
  - The counterexample uses only rules whose reading is not in doubt: lines 23–29 with $E > 2$,
    lines 40–42, and lines 15–17 of Algorithm 8.
  - It does depend on reading distance(SymRobot) as the hole between twins. This reading is
    needed for "SymRobotEv" and "SymRobotOd" to be defined at all.
  - A different reading of Phase 3's "isolated" could change the final state. Even so, the
    model checker also finds livelocks for every $n$.
- Lemma 3, point 2, is a computation within a restricted family of algorithms, in which each $X$
  enables only its lagging twin. It is not an impossibility result for 4 robots, nor for
  persistent algorithms in general.
- For $13 \le n \le 21$, the ASYNC livelocks hold only under the "everybody stays" convention
  (see §4.2). The exploration failures do not depend on it.
- I read the arXiv version of [Lamani2010Ring], not the SIROCCO version or Lamani's thesis.

## 7. What remains open

1. The question itself: either a 4-robot ASYNC algorithm for all odd $n$ (by Lemma 3, it must
   be non-persistent or lie outside the completion family) or an impossibility proof. The natural impossibility route uses
   a symmetry-keeping adversary. It must still account for:
   - pairs of towers formed symmetrically off the axis;
   - tower robots, which have symmetric views on the axis;
   - non-persistent but harmless races.
2. A concrete next experiment, small: model-check the visited-arc variant sketched at the end
   of §4.3. In it:
   - the tower phase moves the closer single away from the tower;
   - completion is used wherever it is conflict-free;
   - a specified race is allowed at $X^\ast$ and at the partner pairs of a chosen symmetric
     strategy.

   This fits in the 10-CPU-minute budget for $n \le 21$. The work is in the design, not the
   computation. A first naive version of it (completions plus a generic asymmetry-reducing move)
   failed even under SSYNC, and I removed it.
3. For the survey entry `ring-ssync`: record that Exploration-odd needs the correction to
   line 23 and is model-checked correct under SSYNC for $9 \le n \le 21$.
