# Time of probabilistic terminating ring exploration with four robots (SSYNC)

Survey: `problems/oblivious-exploration.json`, variant `ring-randomized-ssync`. Open question:
*"How many moves (or rounds) do four probabilistic robots need to explore a ring of $n$ nodes
and stop, and how does the time decrease when more robots are used? Posed in
[Devismes2013Probabilistic], where termination is only shown to be finite."*

Code: `search/ring-prob4/`. Date: 21 October 2026.

**Corrections applied** (from the referee report `proof/ring-probabilistic-time-review.md`;
referee scripts in `search/ring-prob4/review/`):
- **E1.** The expected number of attempts is at most $15/4 + 225/16 = 17.8125$, not "$< 17.8$".
  The constants are redone in Section 4.3, and $67n$ still holds.
- **E2.** Section 0 and Theorem 4.3 overstated the rounds. The upper bound is $O(n)$ rounds
  against every scheduler. The lower bound in rounds is only a worst case over schedulers: a
  sequential scheduler from a 4-segment finishes in $O(1)$ expected rounds.
- **E3.** Section 4.4 claimed $\Theta(n)$ moves for every $k$. It is now $\Omega(n)$: no $O(n)$
  algorithm is known for general $k \ge 5$.
- **E4.** More robots could save up to a factor of about 2 in moves compared with [DPT], not
  "nothing beyond an additive $k$".
- **Odd $n$.** The bound $2n-9$ is valid but not tight. The referee's exhaustive shortest-path
  check gives $2n-8$ for odd $n$ too, for $n \le 30$.
- **Literature.** Two forward citations added: the 2019 *Computing* paper on the torus, and the
  grid paper.
- **Minor.**
  - The trap scheduler must not re-activate the robot that just moved.
  - The coupling behind "two consecutive good attempts" is now stated.
  - The paper's model has weak multiplicity detection, not strong.
  - The paper's Lemma 7(c) cites Line 26 where it means Line 18.

## 0. Status in one paragraph

**Mostly solved, with a correction to the source.**
1. **The source algorithm has a gap.** The algorithm of INRIA report RR-6838 (Algorithm 1–4)
   does **not** terminate with probability 1 when $n \equiv 3 \pmod 4$ ($n \ge 11$). A fair
   *sequential* scheduler keeps the robots forever in configurations whose holes are
   $(L-1, L, L, L)$, where $n = 4L+3$ (Section 4.1). For these $n$ the expected time is infinite.
   For $n \not\equiv 3 \pmod 4$ that configuration does not exist and the algorithm is correct.
   A one-line repair (Section 4.2) removes the trap for every $n$.
2. **The time is $\Theta(n)$ in the worst case.** This is for the repaired algorithm, and for the
   original one when $n \not\equiv 3 \pmod 4$.
   - **Upper bound.** From every start and against every SSYNC scheduler, the expected number
     of moves and the expected number of rounds are $O(n)$. The proved constants are crude:
     at most $67n$ moves and $134n$ rounds.
   - **Moves.** Every execution makes $\Omega(n)$ moves: at least $n-5$, in Phase III alone.
   - **Rounds.** The lower bound $\Omega(n)$ is a worst case over schedulers. It holds under
     FSYNC, so the worst-case number of rounds is $\Theta(n)$. It does not hold for every
     scheduler: from a 4-segment, a sequential scheduler finishes in $O(1)$ expected rounds.
   - **Exact values for $9 \le n \le 60$.** The worst case over starts and schedulers is between
     $2n-8$ and $2n-1$ moves. The value $2n-1$ comes from solving a stochastic game exactly. The
     lower bound $2n-8$ holds for every execution from the start "two antipodal 2-segments".
   - **Under the fully synchronous scheduler,** the worst case is about $2n-6.5$ rounds.
3. **More robots cannot help asymptotically.** Take any $k$ robots and any algorithm
   (randomized or not, even under FSYNC), and the worst case over towerless starts.
   - **Lower bounds:** at least $n-k$ moves, and at least $\lceil (n-k)/2 \rceil$ rounds.
   - **The time stays $\Omega(n)$.** No $O(n)$ algorithm is known for general $k \ge 5$.
   - **What more robots could save.** Against [DPT]'s worst case of about $2n$ moves and about
     $2n$ FSYNC rounds, at most a factor of about 2 in moves and about 4 in rounds. Against the
     4-robot lower bound of $n-4$ moves, at most an additive $k-4$.

**Confidence.** High for the trap: it is a hand proof, and a simulation with labelled robots
confirms it. High for $\Theta(n)$: it is a hand proof, and the exact game values agree. The
constants $2n-1$ and $2n-6.5$ are numerical, for $n \le 60$ only.

**Caveat.** The TCS 2013 journal version could not be read (paywalled). It may already have
changed the rule that causes the trap.

## 1. The model

The model is that of [Devismes2013Probabilistic], read in RR-6838 (2009), Section 2.
- **Ring and robots.** The ring is anonymous and unoriented, with $n$ nodes. There are $k$
  anonymous, oblivious robots that cannot communicate.
- **View.** A robot sees the whole ring: its view is the unordered pair of the two sequences
  of node multiplicities read from its node.
- **Multiplicity detection.** The paper's text gives only **weak** multiplicity detection: a
  robot sees whether several robots share a node. The paper does write $d_i(t)$ as a count,
  but this makes no difference here, since only towers of two robots occur.
- **Symmetric view.** If a robot's view is symmetric and it decides to move, the adversary
  chooses which edge it takes.
- **Cycles.** A robot runs Look–Compute–Move cycles. The cycles are **atomic**: every robot
  activated at instant $t$ completes its whole cycle between $t$ and $t+1$. So this is SSYNC,
  although the report's title says "asynchronous"; the SIROCCO and TCS titles say
  "semi-synchronous".
- **Scheduler.** A *distributed fair* scheduler: at each instant any non-empty set of robots
  is activated, and every robot is activated infinitely often. The sequential scheduler is a
  special case.
- **Randomness.** In Compute a robot may toss a fair coin. "Try to move" means: move if the
  coin wins, with probability 1/2, and otherwise stay.
- **Problem.** Every computation starts from a **towerless** configuration and is otherwise
  arbitrary. The robots must reach a terminal configuration, from which the probability that
  any robot moves is 0, in finite expected time, and every node must be visited.
  - The proofs actually show termination with probability 1. The paper never states which
    adversary the expectation is taken against; here it is the supremum over schedulers.
  - Four robots are necessary (Corollary 2), and the algorithm is for $n > 8$.

**The algorithm (RR-6838, Algorithms 1–4), transcribed.**
- **Notation.** A configuration of 4 robots without a tower is a cyclic *gap vector*
  $(g_0, g_1, g_2, g_3)$, with $\sum_i g_i = n-4$. Robot $r_i$ sits between holes $g_{i-1}$ and
  $g_i$. A hole is a maximal run of free nodes. A $j$-segment is a maximal run of $j$ occupied
  nodes. $l_{\max}$ is the largest gap.
- **Phase I** (no 4-segment and no arrow):
  - **3-segment and one isolated robot:** the isolated robot moves toward the 3-segment
    through its shorter hole.
  - **Unique 2-segment** $(0,a,b,c)$: the isolated robot(s) nearest to the 2-segment move toward
    it through the hole they share with it. If $a<c$ only one moves; if $a=c$ both move.
  - **Two 2-segments** $(0,a,0,b)$: every robot that is a neighbour of a longest hole *tries*
    to move into it. If $a \ne b$ that is two robots; if $a=b$ it is all four.
  - **Four isolated robots:**
    - **(4c)** If every robot is a neighbour of an $l_{\max}$-hole, each *tries* to move
      through a neighbouring $l_{\max}$-hole.
    - **(4b)** If exactly three robots are neighbours of an $l_{\max}$-hole (two adjacent
      maximal holes), the two robots that neighbour only one of them move toward the fourth
      robot.
    - **(4a)** Otherwise (a unique maximal hole), its two neighbours move away from it through
      their other hole.
- **Phase II** (a 4-segment $u_i..u_{i+3}$): the two inner robots each *try* to move onto the
  other's node. If exactly one moves, a *primary arrow* forms: tail, free node, tower, head.
  If both move, they swap, and the configuration is unchanged.
- **Phase III** (an arrow): only the tail moves, toward the head through the long hole. The
  final arrow, with $n-4$ free nodes, is terminal. Phase III takes exactly $n-5$ moves.

**Time measures.**
- **Instants** are unbounded: the scheduler can activate only robots that will not move.
- **Moves:** the total number of robot moves. A move is a traversal of one edge.
- **Rounds** (SSYNC): the shortest stretch of instants in which every robot is activated at
  least once.
- We bound the **expected** moves and rounds, maximised over all schedulers, which may see the
  configurations (and hence the past coin outcomes). We also give values for three particular
  schedulers: the fully synchronous one, a uniformly random sequential one, and the most
  favourable one.

## 2. Literature

| paper | model | result | answers the question? |
|---|---|---|---|
| Devismes, Petit, Tixeuil, RR-6838 / arXiv 0902.1834 (2009, one version only) | SSYNC, atomic cycles, weak multiplicity detection, towerless starts, coins | 4 robots necessary for every $n>3$; Algorithm 1 for $n>8$; "efficiency only proved finite" (Conclusion, item 2) | Poses the question; no bound. Contains the trap of Section 4.1. |
| Same authors, SIROCCO 2009 (LNCS 5869) and TCS 498 (2013) | as above, "semi-synchronous" | same claims | **Not read** (paywalled; HAL record hal-00930045 has no file). Whether the journal version changed rule 4(c) is unknown. |
| Devismes, WRAS 2010 ("Optimal exploration of small rings") | probabilistic, $5 \le n \le 8$ | ad hoc algorithms | Not read (no open copy). Says nothing about time, according to [Flocchini2013Ring]. |
| Flocchini, Ilcinkas, Pelc, Santoro, Algorithmica 2013 | deterministic ASYNC | $\Theta(\log n)$ robots, $k$ and $n$ coprime | Cites [DPT] for 4 robots; no time analysis of it. |
| Lamani, Potop-Butucaru, Tixeuil, SIROCCO 2010 (arXiv 0910.0832) | deterministic, ATOM | 5 robots, $n$ coprime with 5, $O(n)$ moves; no 4-robot deterministic algorithm for even $n$ | Deterministic, so does not answer. Remarks that a deterministic variant of [DPT] works under a sequential scheduler. |
| Ilcinkas, survey "Oblivious robots on graphs: exploration" (LNCS 11340, 2019) | survey | "4 probabilistic robots are necessary and sufficient … $n > 4$"; "further studies are needed" on probabilistic approaches | No time bound. |
| Bérard et al., "Formal verification of mobile robot protocols" (DC 2016); Bonnet et al., SRDS-W 2014; parameterized verification (FMSD 2019) | model checking of deterministic ring protocols | bugs found in deterministic protocols | Not about the probabilistic protocol. |
| Devismes, Lamani, Petit, Tixeuil, "Optimal torus exploration by oblivious robots", *Computing* 101(9), 2019 | probabilistic, SSYNC, tori $\ell\times L$ with $7 \le \ell \le L$ | 4 robots suffice | No time bound. Not read (full text inaccessible); whether it reuses a rule like 4(c) is unchecked. |
| Devismes, Lamani, Petit, Raymond, Tixeuil, grid exploration (SSS 2012; *Comput. J.* 2021; local `Devismes2012Grid.pdf`) | deterministic, grids | restates the ring result as "four robots necessary and sufficient … any ring of size at least 4" (citing the TCS version and WRAS 2010) | No time bound. Suggests the journal version together with WRAS 2010 covers $n \ge 5$. |
| Forward citations (Semantic Scholar, 63 citing papers to 2026: grids, tori, myopic and luminous robots, gathering, dynamic rings, theses) | — | — | No expected-time analysis and no erratum found. |

**Verdict.** As far as we can see, no published work bounds the time of probabilistic
terminating ring exploration, and none reports the $n \equiv 3 \pmod 4$ trap.
- Confidence: medium-high for the time bound. The search covered arXiv, DBLP, Semantic Scholar
  forward citations, Google-style web searches and the local copies of the survey's papers.
- Confidence: medium for the trap, because the journal version could not be read.
- Not accessed: the TCS 2013 and SIROCCO 2009 texts, Devismes WRAS 2010, and Devismes's
  habilitation.

## 3. Method

1. **Transcribe Phase I** as a stochastic game on canonical gap vectors (`phase1.py`).
   - The adversary picks a non-empty set of enabled robots and a direction for each robot
     whose rule leaves the edge open.
   - The coins then resolve.
   - An assertion checks that no tower is ever formed, for every $n \le 60$.
2. **Look for traps** (`trap.py`). For every $n \le 40$, compute the minimum, over schedulers,
   of the probability of reaching a 4-segment.
3. **Compute exact values** for $9 \le n \le 60$ (`solve.py`, by value iteration to
   $10^{-11}$):
   - the maximum expected number of moves over schedulers;
   - the expected number of rounds under FSYNC (the adversary chooses only directions);
   - the expected number of instants under a uniform random sequential scheduler.
4. **Compute the most favourable scheduler** (`minadv.py`).
5. **Prove** the order $\Theta(n)$ by hand (Section 4.3), using a structural classification of
   Phase I transitions.

## 4. Results

### 4.1 The trap (original algorithm, $n = 4L+3$, $L \ge 2$)

Take the holes $(g_0,g_1,g_2,g_3) = (L-1, L, L, L)$. Every robot is a neighbour of an
$l_{\max} = L$ hole, so rule 4(c) applies and every robot tries to move.
- **One move keeps the shape.** Activate only $r_0$, which lies between $g_3 = L$ and the short
  hole $g_0 = L-1$. Its only neighbouring $l_{\max}$-hole is $g_3$. If its coin wins, it moves
  into $g_3$, and the gaps become $(L, L, L, L-1)$. This is the same configuration rotated: the
  short hole is now $g_3$, between $r_3$ and $r_0$.
- **The schedule.** Activate exactly the robot at the left end of the short hole, alone. If
  its coin loses, activate it again.
- **The schedule is fair and sequential.** The short hole moves one place per successful move,
  so every robot is activated infinitely often.
- **Which end to activate.** "Left" refers to a fixed global orientation. After a move, the
  robot that just moved again neighbours the short hole, on its other side. The scheduler must
  **not** re-activate it. Doing so would only make the configuration oscillate, with a single
  robot activated, and that schedule is unfair.
- **The robots never stop.** With probability 1 the configuration keeps the shape
  $(L-1,L,L,L)$ forever, never reaches a 4-segment, and never terminates. Every activation
  has probability 1/2 of a move, so the number of moves is infinite.

Where the paper's proof fails: case 4(c) of Lemma 7 (which cites "Line 26" for the rule of
Line 18, a typo in the source) asserts that after exactly one robot
moves "we retrieve Subcases 4(a) or 4(b)". Exactly one move turns two holes $(L, h)$ into
$(L-1, h+1)$, and it lands in 4(c) again exactly when there are three maximal holes and the
fourth hole is $h = L-1$. That is the configuration above, and it needs $n = 3L + (L-1) + 4$.
A short enumeration confirms that no other trap exists:
- `trap.py` finds sets of states from which some scheduler avoids a 4-segment with positive
  probability exactly when $n \in \{11, 15, 19, \dots\}$, i.e. $n \equiv 3 \pmod 4$;
- the only states that the scheduler can keep forever are rotations and reflections of
  $(L-1,L,L,L)$;
- `trap_sim.py` replays the schedule with labelled robots for $n = 11, \dots, 43$:
  20 000 activations, about 5 000 per robot, and no 4-segment.

### 4.2 The repair

In rule 4(c), **if exactly three holes have length $l_{\max}$, only the two robots that neighbour
two $l_{\max}$-holes try to move** (through either one; the adversary picks).
- These two robots are mirror images under the symmetry of the configuration, so coins are
  still needed.
- If exactly one of them moves, its other maximal hole becomes the unique longest hole: case
  4(a).
- With the repair, `trap.py` finds no trap for any $9 \le n \le 40$, and the analysis below
  covers every $n > 8$.

### 4.3 Theorem ($\Theta(n)$)

**Theorem.** Consider the repaired algorithm for any $n>8$, or the original one for
$n \not\equiv 3 \pmod 4$, any towerless start, and any SSYNC scheduler, fair or not.
1. $E[\text{moves}] \le 18.82\,(3.5(n-4)+4) + 2 + (n-5) \le 66.84n - 191 < 67n$.
2. $E[\text{rounds}] \le 2\,E[\text{moves}]$.
3. From the start "two antipodal 2-segments" $(0,k,0,k)$ with $n = 2k+4$, *every* execution has
   at least $2n-8$ moves. For odd $n$, the start $(0,k,0,k+1)$ gives at least $2n-9$ moves.
   The referee's shortest-path search (`review/minpath.py`) shows that the true minimum for odd
   $n$ is also $2n-8$, for $n \le 30$; this is a numerical result only.
   Under the FSYNC scheduler, every execution needs at least $n-5$ rounds.

Hence the expected time is $\Theta(n)$ moves against every scheduler, and the worst case over
schedulers is $\Theta(n)$ rounds. The lower bound in rounds does not hold for every scheduler:
from a 4-segment, a sequential scheduler finishes in $O(1)$ expected rounds. Any algorithm with 4
robots needs at least $n-4$ moves and $\lceil (n-4)/2 \rceil$ rounds (Section 4.4), so this is
optimal up to a constant factor.

**Proof.**

*Classes of Phase I states.* We split them into:
- A: a 3-segment with one isolated robot;
- B: a unique 2-segment;
- C: two 2-segments;
- 4a, 4b, 4c: four isolated robots, in the three cases of the rule.

C and 4c are the *probabilistic* classes; in them every enabled robot tries. The others are
deterministic.

*(i) Transitions of the deterministic classes.* All moves go into a hole of length at least
1, so no tower forms (Lemma 6 of the paper; also checked by assertion for $n \le 60$).
- **4a.** The unique maximal hole $M$ grows by 1 with each move, and stays the unique maximum.
  The holes that shrink, $g_{i-1}$ and $g_{i+1}$ around $M$, are not adjacent to each other.
  So 4a leads only to 4a, B (one zero gap) or C (two zero gaps, not adjacent). It never
  reaches 4b or 4c. At most $n-4$ moves are spent in 4a.
- **4b.** Each move enlarges one of the two adjacent maximal holes by 1. Only the two holes
  next to the fourth robot shrink, and they are adjacent. So 4b leads only to 4b, 4a, B or A
  (two adjacent zero gaps), never to C. At most $n-4$ moves are spent in 4b.
- **B.** Each move shrinks one of the two holes between the 2-segment and an isolated robot.
  The hole between the two isolated robots only grows. So B leads to B, A or the 4-segment,
  within at most $n-4$ moves.
- **A.** The isolated robot's shorter hole shrinks by 1 with each move. So A reaches the
  4-segment within at most $\lfloor (n-4)/2 \rfloor$ moves.

So from any state, at most $3.5(n-4)$ moves happen before a 4-segment or a probabilistic state.

*(ii) Attempts.* Call an activation in C or 4c in which at least one robot moves a *resolved
attempt*; it contains at most 4 moves. Suppose the scheduler activates a set $S$ of trying
robots, with $|S| \le 4$. Then:
- $P(\text{exactly one moves} \mid \text{at least one moves}) = |S|/(2^{|S|}-1) \ge 4/15$.
  Call such an attempt *good*.
- A good attempt in C leaves exactly one zero gap: class B. By (i), the 4-segment then follows
  with no further attempt.
- A good attempt in 4c gives 4a or 4b. This is the case analysis of Section 4.1: with $m$
  maximal holes, $m=2$ gives 4a or 4b; $m=3$ gives 4b, or 4a under the repair; $m=4$ gives 4a.
  The only exception is the trap, which is excluded. By (i), the next attempt, if there is
  one, happens in C.

So the attempts stop no later than the second of two consecutive good attempts.

*Coupling.* Whatever the history, each attempt is good with conditional probability at least
$p = 4/15$. So the indicators "attempt $j$ is good" can be coupled with i.i.d.
Bernoulli($p$) variables $X_j$ such that $X_j = 1$ implies that attempt $j$ is good. The time
of the first two consecutive successes is monotone: turning a failure into a success can only
make it earlier. Hence, against any adaptive scheduler, the number of attempts is dominated by
the waiting time for two consecutive successes of the $X_j$. Its expectation is
$1/p + 1/p^2 = 15/4 + 225/16 = 17.8125 \le 17.82$.

Each attempt is followed by a
deterministic stretch of at most $3.5(n-4)$ moves, and there is one more stretch at the start.
This gives the bound on Phase I.

*(iii) Phases II and III.* In Phase II, each resolved activation produces exactly one move with
probability at least 2/3, and otherwise a swap of 2 moves. The worst expected cost is 2 moves.
Phase III takes exactly $n-5$ moves.

*(iv) Unfair or stalling schedulers.* A scheduler that activates only robots that will not move
adds no moves. A scheduler that never activates an enabled robot violates fairness; even so,
the bounds above hold, because they count moves only.

*(v) Rounds.* Let $\gamma$ be the configuration at the start of a round, and suppose
$\gamma$ is not terminal.
- **The round reaches an enabled robot.** Some robot $R$ is enabled in $\gamma$, and $R$ is
  activated during the round. Look at the first instant of the round at which a robot that is
  enabled in the current configuration is activated. Before that instant, nothing has moved.
- **It contains a move with probability at least 1/2.** At that instant at least one enabled
  robot is activated. Hence the round contains a move with probability at least 1/2,
  conditionally on the past.
- **Sum over rounds.** With $R$ the number of rounds,
  $E[R] = \sum_j P(R \ge j) \le 2 \sum_j P(R \ge j,\ \text{round } j \text{ has a move}) \le 2\,E[\text{moves}]$.

*(vi) Lower bound.* In Phase I the robots never pass each other (no towers), so they keep
their cyclic order.
- **Displacements and gaps.** Let $d_i$ be the net signed displacement of $r_i$. The change of
  gap $g_i$ is $d_{i+1} - d_i$.
- **The target.** A 4-segment has three zero gaps.
- **Case: the long hole lies between the pairs.** From $(0,k,0,k)$, say the long hole ends up
  between $r_3$ and $r_0$. Then $d_0 = d_1$, $d_2 = d_3$ and $d_1 + d_2 = k$ (with the sign
  convention toward each other), so $\sum_i |d_i| \ge 2k$.
- **Case: the long hole lies inside a pair.** By symmetry, take it between $r_0$ and $r_1$.
  Then $d_2 = d_3$, $d_1 = d_2 + k$, $d_0 = d_2 - k$, and again $\sum_i |d_i| \ge 2k$.
- **Conclusion.** Phase I costs at least $2k = n-4$ moves. Phase II costs at least 1 move, and
  Phase III exactly $n-5$. This gives $2n-8$; for odd $n$ the same argument from
  $(0,k,0,k+1)$ gives $2n-9$.
- **Rounds.** Under FSYNC each instant is a round, and Phase III moves one robot per instant.
  So at least $n-5$ rounds. ∎

### 4.4 More robots

**Proposition.** Fix any $k \ge 1$ and any algorithm, deterministic or randomized, that solves
terminating exploration of the $n$-node ring from every towerless start, under any scheduler
class that contains FSYNC. From the start "the $k$ robots on $k$ consecutive nodes":
- every execution makes at least $n-k$ moves;
- under the FSYNC scheduler, every execution lasts at least $\lceil (n-k)/2 \rceil$ rounds.

*Proof.* There are $n-k$ unvisited nodes, and each move visits at most one new node. The free
node farthest from the block is at distance $\lfloor (n-k+1)/2 \rfloor = \lceil (n-k)/2 \rceil$.
Under FSYNC each instant is a round, and every robot moves at most one edge per instant. ∎

So, in the worst case over starts, the time is $\Omega(n)$ moves for every $k \le n/2$, and at
least $(n-k)/2$ rounds. Only the lower bound is proved: no $O(n)$-move algorithm is known for
general $k \ge 5$. Deterministic algorithms need $\gcd(n,k) = 1$, and probabilistic ones are
known only for $k = 4$.

Where an $O(n)$ algorithm does exist, the time is $\Theta(n)$. Since 4 robots already achieve
$O(n)$, more robots can only improve the constant:
- **Moves.** Compared with the 4-robot lower bound of $n-4$, at most an additive $k-4$.
  Compared with [DPT]'s worst case of about $2n$, at most a factor of about 2.
- **Rounds.** At most a factor of about 4, from about $2n$ (FSYNC) to $(n-k)/2$.
- The algorithm of [DPT] is specific to 4 robots. With more robots, faster *average-case* or
  *favourable-start* behaviour is conceivable, but not in the worst case.
- Deterministic algorithms with 5 robots also achieve $O(n)$ moves [Lamani2010Ring], for $n$
  coprime with 5.

## 5. Computer checks (`search/ring-prob4/`, total under 1 CPU-minute)

**Worst expected moves (repaired algorithm, all schedulers).** Phase I worst value, worst
start, and the total including Phase II (2 moves) and Phase III ($n-5$ moves); see
`fixed_9_30.txt` and `fixed_31_60.txt`.

| $n$ | Phase I max | worst start | total moves | total / $n$ | FSYNC rounds (total) | random sequential, Phase I instants |
|---|---|---|---|---|---|---|
| 11 | 11.00 | (1,2,2,2) | 19.00 | 1.73 | 16.5 | 26 |
| 12 | 13.33 | (2,2,2,2) | 22.33 | 1.86 | 17.6 | 32 |
| 15 | 16.50 | (1,4,2,4) | 28.50 | 1.90 | 24.75 | 42 |
| 16 | 17.81 | (3,3,3,3) | 30.81 | 1.93 | 25.5 | 48 |
| 20 | 21.87 | (1,7,1,7) | 38.87 | 1.94 | 33.5 | 64 |
| 31 | 32.98 | (1,12,2,12) | 60.98 | 1.97 | 56.5 | 106 |
| 40 | 42.00 | (1,17,1,17) | 79.00 | 1.97 | 73.5 | 144 |
| 50 | 52.00 | (1,22,1,22) | 99.00 | 1.98 | 93.5 | 184 |
| 60 | 62.00 | (1,27,1,27) | 119.00 | 1.98 | 113.5 | 224 |

- **Total moves.** For every $9 \le n \le 60$ the worst expected total is at most $2n-1$, and
  it tends to $2n-1$ from below.
- **The original algorithm.** For $n \not\equiv 3 \pmod 4$ it gives almost the same values,
  e.g. 44.0 for $n = 42$ (`orig.txt`).
- **The worst schedulers** start from 4(c) states with two opposite maximal holes and two
  1-holes.
- **The most favourable scheduler** (`friendly_fixed.txt`) from the worst start
  $(0,k,0,k\,[+2])$ still needs $n-4$ Phase I moves, i.e. $2n-8$ in total. The referee's
  `review/minpath.py` finds the same minimum, $n-4$, from $(0,k,0,k+1)$ for odd $n \le 30$. This matches the
  lower bound of Section 4.3.
- **Traps:** see `trap_original.txt` and `trap_sim.txt`.

## 6. Caveats

- The algorithm was read in RR-6838. The SIROCCO 2009 and TCS 2013 versions were not
  accessible and may differ, in particular in rule 4(c). If the journal version already
  excludes $(L-1,L,L,L)$, Section 4.1 concerns only the report, and the $\Theta(n)$ theorem
  applies to the journal algorithm as long as its good attempts still lead to 4a or 4b.
- Where the paper's rule leaves the edge open (a robot next to two maximal holes, or the
  isolated robot of class A with equal holes), we let the adversary choose. Upper bounds hold
  for every resolution; the trap does not use such choices.
- "Expected time" is taken against an adaptive scheduler that sees configurations. The trap
  needs this adaptivity (it reacts to failed coins). Against a scheduler fixed in advance, the
  original algorithm may terminate with probability 1 for $n \equiv 3 \pmod 4$. We did not
  analyse this.
- The constants $2n-1$ (moves) and about $2n-6.5$ (FSYNC rounds) are numerical, for
  $n \le 60$. The proved constant (about $67n$) is crude.
- The exact worst case in rounds under general SSYNC schedulers was not computed: rounds are
  not a Markovian cost. We give only $E[\text{rounds}] \le 2E[\text{moves}]$ and the FSYNC
  values.
- Rings with $5 \le n \le 8$ (Devismes 2010) are not covered.

## 7. What remains open

1. Prove that the worst-case expected moves equal $2n - O(1)$ for every $n$. The numbers say
   $2n-1-o(1)$, and the lower bound is $2n-8$. Prove the analogous statement for rounds.
2. Find the best constant for any 4-robot algorithm. Is $n + O(1)$ moves achievable? The
   general lower bound is $n-4$ moves and $\lceil (n-4)/2 \rceil$ rounds.
3. Determine whether the TCS 2013 version contains the trap.
4. Determine whether $k > 4$ robots can beat $\approx 2n$ in rounds by a constant factor, toward
   the $(n-k)/2$ lower bound, and give average-case or favourable-start speed-ups.
