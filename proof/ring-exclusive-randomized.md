# Do coin flips help exclusive perpetual exploration of a ring?

Survey: `problems/oblivious-exploration.json`, variant `ring-exclusive-perpetual`, second open
question (triage number [149]):

> Would coin flips help in the cases where deterministic exclusive perpetual exploration is
> impossible? Posed in [Blin2010Exclusive].

The original wording, from the conclusion of Blin, Milani, Potop-Butucaru and Tixeuil (HAL
report, §5), is: "Would probabilistic coin tossing help in cases where we proved deterministic
solutions are impossible?"

Code: `search/ring-coins/` (`mdp.py`, `k2.py`, `coinmin.py`, `async_check.py`,
`async_trace.py`).

## Corrections applied

All corrections from the referee report `proof/ring-exclusive-randomized-review.md` have been
applied:

- **E1 (§0).** The answer holds in Devismes et al.'s SSYNC model. For Blin et al.'s ASYNC
  (CORDA) model, in which the question was posed, only the lower bound is settled.
- **E2 (§4.1).** Theorem A is now stated for two robots under M1 or M2, and for one robot only
  under M2.
- **E3 (§4.2, Lemma B1).** The case split is corrected: two zero gaps give $D_n$, and $B_n$
  with $y = 0$ is in the zero-gap case.
- **E4 (§4.2, caveat C2).** **Withdrawn:** the claimed gap in Bérard et al.'s classification.
  - Their $B_n$ literally includes $y = 0$, and their Lemma 3 and Figure 14 handle
    $B_n(x, 0, x)$.
  - The deadlock came from our run-length matching, which drops zero-length blocks; the code
    comment in `coinmin.py` now says so.
  - The recommendation to inform the authors is dropped.
- **E5 (§5.3).** The ASYNC trace now includes $r_1$'s Doubt move $3 \to 2$ at $(10, 3, 8)$.

**The referee's independent checks** (scripts in `search/ring-coins/review/`, written from the
papers):
- *Coin-Min under SSYNC:* a separate re-implementation in gap form, with networkx for the
  strongly connected components. It finds Coin-Min correct for every $n = 3m$ from 12 to 36,
  and Bérard's algorithm correct for $3 \nmid n$, $10 \le n \le 26$.
- *Mutants:* three broken variants fail, as they should: no coin, a deterministic move at $P$,
  and RL2 removed.
- *Lemmas:* B1–B3 machine-checked for every $n = 3m \le 30$.
- *Two robots:* an independent exhaustive search confirms the table of §5.1 for $n \le 12$,
  and the FSYNC counts of §5.2.
- *ASYNC:* the collision is reproduced at $n = 12$ and $15$, under both conventions for when
  the edge is chosen.
- *Bérard et al.'s proof:* the referee read its §7.4 in full. It uses $\gcd(n, 3) = 1$ only to
  exclude $P$.

## 0. Status (short)

**Answered, yes, in the semi-synchronous model of Devismes et al.; for the ASYNC (CORDA) model in
which Blin et al. posed the question, only the lower bound is settled, and the 3-robot question
for $3 \mid n$ is open.** The answer concerns the minimum number of robots.

In the probabilistic model of Devismes, Petit and Tixeuil (SSYNC, and in a symmetric view the
scheduler picks the edge), the following hold.

- **Theorem A (lower bound; it holds for randomized robots).** One or two robots never
  suffice, on any ring, even with coins. The scheduler wins with probability 1, using only
  sequential activations, from every start. This is a short general proof, and an exhaustive
  search over all randomized 2-robot algorithms confirms it for $n \le 13$.
- **Theorem B (upper bound).** Three robots with coins suffice on every ring with
  $3 \mid n$ and $n \ge 12$. The algorithm, *Coin-Min*, is the corrected Min-Algorithm of
  Bérard et al. plus one probabilistic rule for the evenly spaced configuration.
  - It is correct with probability 1 under SSYNC, from every tower-free start.
  - Deterministic robots need 5 robots when $3 \mid n$ and $5 \nmid n$
    (`proof/ring-exclusive-multiple-3.md`), and at least 7 when $15 \mid n$.
- **Corollary.** With coins under SSYNC, the minimum is **exactly 3 for every $n \ge 10$**,
  with no arithmetic condition on $n$. The case $3 \nmid n$ is Bérard et al.'s deterministic
  algorithm. Without coins, the minimum depends on $n \bmod 3$, $5$, $7$, ….

Confidence:
- Theorem A: high. The proof is short, and an exhaustive machine check agrees with it.
- Theorem B: high under SSYNC for every $n = 3m \ge 12$. The proof reduces to Bérard et
  al.'s published correctness proof. Their classification needs one reading of theirs
  (§4.2, caveat C2), and a separate probabilistic model check covers every
  $n = 3m \le 30$.
- Novelty: about 85% that it is unpublished. The literature check found no randomized result
  of either sign for exclusive perpetual exploration.

**What remains open:**
- **ASYNC.** The original question is in ASYNC. Coin-Min is **not** safe there: our model
  check finds a collision at $n = 12$ caused by a stale coin move (§5.3).
- The other deterministic impossibilities: $k \mid n$ for larger $k$, even $k$, and
  $(n-k) \mid n$.
- Three robots with $n = 9$.

A side finding: **under FSYNC, coins even let 2 robots explore** some rings
($n \in \{5, 7, 8, 9\}$; none for $n \in \{3, 4, 6\}$), where no deterministic 2-robot
algorithm works.

## 1. Model

This is Blin et al.'s problem with Devismes et al.'s probabilistic robots.

- **Ring and robots.**
  - An anonymous, unoriented ring of $n$ nodes, with no chirality.
  - $k$ anonymous, oblivious robots with full visibility.
- **View.** The unordered pair of the two occupancy readings from the robot's node. The view
  is *symmetric* if the two readings are equal.
- **Coin flips.** In Compute a robot draws its action from a probability distribution that
  depends only on its view: stay, or move to one of the two neighbours.
  - In an asymmetric view the two neighbours can be told apart, so "move toward the side of
    the smaller reading" is a well-defined action.
  - **In a symmetric view (model M2)** the algorithm can only say "move" (with some
    probability), and **the scheduler picks the edge**, after the coin. This is Devismes et
    al.'s convention (RR-6838, §2): "if the robot decides to move, it may traverse any of the
    two edges. We assume the worst case decision in such cases, i.e., that the decision to
    traverse one of these two edges is taken by an adversary". It is also the
    survey's `ring-randomized-ssync` setting.
  - **Model M1 (non-standard)** is discussed only as a remark. There the robot's coin picks a
    port in a local frame that the scheduler fixed before the coin, so in a symmetric view a
    fair coin moves the robot in a uniformly random global direction.
- **Scheduler.**
  - **SSYNC:** any nonempty set of robots executes an atomic cycle in each round. This is
    Devismes et al.'s "distributed fair scheduler".
  - **SEQ:** one robot per round, a special case of SSYNC.
  - **FSYNC:** all robots in every round.
  - **ASYNC (CORDA with instantaneous moves):** used in §5.3.
  - In every case the scheduler is fair (every robot is activated infinitely often) and
    *adaptive*: it sees the whole past, including past coin outcomes.
- **Exclusive perpetual exploration with coins.** The task has two parts:
  - **Safety, surely.** On every execution, no two robots are ever on one node and no two
    robots ever cross one edge in opposite directions. In a finite system this is the same as
    "with probability 1".
  - **Liveness, with probability 1.** Under every fair scheduler, almost surely every robot
    visits every node infinitely often.
- **Starts.** From **every** tower-free configuration, symmetric and periodic ones included,
  as in [BMPT10] and [Ilc19].

**A reduction used throughout.** Fix $n$, $k$ and an algorithm. The system is a finite Markov
decision process: the states are labelled configurations, and the scheduler resolves the
nondeterminism. Two facts follow.
- Whether the probability is 1 depends only on the *supports* of the robots' action
  distributions.
- Liveness fails if and only if, for some robot $i$ and node $v$, the sub-process avoiding
  "robot $i$ on $v$" has an end component that activates every robot (a *fair end
  component*). By symmetry, $i = 0$ and $v = 0$ suffice.

This standard end-component argument underlies `mdp.py`.

## 2. Literature

A dedicated search covered the following:
- the forward citations of [BMPT10] (about 57 records) and [BLMPTT16] (about 38), through
  Semantic Scholar;
- the Devismes et al. papers, through OpenAlex;
- arXiv, DBLP and web search.

| paper | model | result | answers / implies the question? |
|---|---|---|---|
| Blin, Milani, Potop-Butucaru, Tixeuil, DISC 2010 [BMPT10] (HAL report read) | ASYNC, deterministic, no chirality, every tower-free start | 3 robots for $n \ge 10$, $3 \nmid n$; impossibilities for $k < 3$, for $3$ robots with $n < 10$, and for $k \in \{n-2, n-3, n-4\}$ and $(n-k) \mid n$. Poses our question | Poses it |
| Bérard, Lafourcade, Millet, Potop-Butucaru, Thierry-Mieg, Tixeuil, Distrib. Comput. 2016 [BLMPTT16] (read) | ASYNC, SSYNC and FSYNC, deterministic | ASYNC collision in [BMPT10]; corrected RC5; inductive proof for $n \ge 10$, $\gcd(n, 3) = 1$ | No: deterministic, and $3 \nmid n$. Its algorithm is the deterministic core of our Coin-Min |
| Devismes, Petit, Tixeuil, SIROCCO 2009 / TCS 2013 [DPT13] (RR-6838 read) | SSYNC, **probabilistic**, towers allowed, **terminating**, scheduler picks the edge in symmetric views | 4 probabilistic robots are necessary and sufficient for $n > 8$ | No: terminating and non-exclusive. We take its probabilistic model |
| Devismes, Lamani, Petit, Tixeuil (torus, NETYS 2015 / Computing 2018); Devismes et al. (grid, SSS 2012); Devismes 2010 (small rings) (abstracts / via [Ilc19]) | probabilistic, terminating | robot counts for tori, grids and small rings | No: terminating |
| Ilcinkas, LNCS 11340, 2019 [Ilc19] (read) | survey | For exclusive perpetual exploration "we will only consider deterministic algorithms". Conclusion: "Probabilistic approaches may also help, but further studies are needed." Lemma 1: $k \mid n$ impossible deterministically | No; evidence that the question was open in 2019 |
| D'Angelo, Di Stefano, Navarra, Nisse, Suchan, Algorithmica 2015 (read) | ASYNC, deterministic, rigid starts | $5 \le k \le n - 3$ | No: deterministic, and symmetric starts are left as future work |
| Doan, Bonnet, Ogata 2016 (via [Ilc19]); Sangnier, Sznajder, Potop-Butucaru, Tixeuil, FMSD 2020 (read); Bonnet et al. 2014 (abstract) | deterministic model checking | the [BMPT10] counterexample; decidability; no 5-robot protocol for $n = 10$ | No |
| Other citers: grids, myopic and luminous rings, dynamic rings, crash faults, Sadhu–Mukhopadhyaya 2025 | deterministic | — | No |

**Verdict.** No published work gives a randomized algorithm, or a randomized impossibility,
for exclusive perpetual exploration. The question was open. Confidence about 85%.

**Could not access:** the DISC 2010 LNCS text; the full texts of Bonnet et al. 2014, Doan et
al. 2016, Millet's thesis, Pelle's thesis, Sadhu–Mukhopadhyaya 2025, and the "Formal methods
for mobile robots" chapter; Google Scholar directly.

## 3. Method

1. **Pin down what changes with coins.** Two things change:
   - a coin can break the symmetry of a symmetric start, for example $(x, x, x)$ when
     $3 \mid n$;
   - it cannot choose the edge in a symmetric view (M2).
2. **Lower bound.**
   - We searched all randomized 2-robot algorithms (all support assignments) for
     $n \le 13$.
   - The fair end components the search found suggested a single scheduler strategy, which
     we then proved correct for every $n$ (§4.1).
3. **Upper bound.**
   - We completed the corrected Min-Algorithm with one coin rule at $(x, x, x)$.
   - We showed that its deterministic part never returns to $(x, x, x)$.
   - We reduced correctness to Bérard et al.'s proof.
   - We model-checked the result as a Markov decision process under SSYNC.
   - We also model-checked it under ASYNC, where it fails.

## 4. Results

### 4.1 Theorem A: two robots with coins cannot explore (M1 or M2; SEQ, hence SSYNC and ASYNC)

**Theorem A.** Let $n \ge 3$, and take any randomized algorithm, either for $k = 2$ robots in
model M1 or M2, or for $k = 1$ robot in model M2. From every tower-free start, a fair sequential scheduler makes some robot
never visit some node, with probability 1.

For $k = 1$ under M2 the theorem is immediate: the view is always symmetric, so the scheduler
picks every edge and moves the robot back and forth on one edge. Under M1 it is false for
$k = 1$; see the remark at the end of this section.

*Proof for $k = 2$.* Call the robots $X$ and $Y$.

**Step 1: both robots always have the same view.** Every 2-robot configuration has a
reflection that swaps the two robots. So both robots always have the same view, determined by
the short distance $m \in \{1, \dots, \lfloor n/2 \rfloor\}$. The algorithm is therefore a
support $R(m)$ for each $m$:
- for $m < n/2$, $R(m) \subseteq \{S, T, W\}$: stay, toward the other robot along the short
  arc, or away from it;
- for $m = n/2$, $R(m) \subseteq \{S, M\}$ under M2, plus "random edge" under M1.

Safety forces $T \notin R(1)$, since that move would land on the other robot.

**Step 2: coordinates.** Let $d \in \{1, \dots, n-1\}$ be the clockwise distance from $X$ to
$Y$, so $m = \min(d, n - d)$. Fix any node $v \ne X$, and assume first that $X$ is on
$v + 1$, so that $X$'s only exit toward $v$ is its counter-clockwise move.
- If $d < n/2$, the short arc of $X$ is clockwise, so the exit is a $W$ move. $X$ is **safe**
  (cannot reach $v$ in one activation) iff $W \notin R(d)$.
- If $d > n/2$, the exit is a $T$ move, so $X$ is safe iff $T \notin R(n - d)$.
- If $d = n/2$, $X$ is safe under M2, because the scheduler picks the edge. Under M1 it is
  safe unless $R(n/2)$ contains the random edge.
- $d = n - 1$, that is $Y$ on $v$, is always safe, since $T \notin R(1)$.

**Step 3: unsafe implies $Y$ can increase $d$.** Freeze $X$ and activate only $Y$. $Y$'s
clockwise move increases $d$, and it is:
- a $W$ move when $d < n/2$;
- a $T$ move when $d > n/2$;
- an $M$ move (or a random edge) when $d = n/2$.

$Y$ has the same view as $X$. So **whenever $X$ is unsafe, $Y$'s clockwise move has positive
probability** (or is the scheduler's choice under $M$).

Let $\pi > 0$ be the smallest positive probability that the algorithm uses. Then:
- from any unsafe state, $n$ consecutive activations of $Y$ reach a safe state with
  probability at least $\pi^{n}$, since the value $d = n - 1$ is safe;
- this bound holds afresh after any outcome;
- so repeated activations of $Y$ reach a safe state with probability 1.

The case where $X$ is on $v - 1$ is the mirror image: $Y$ decreases $d$ toward $d = 1$.

**Step 4: the scheduler.** Repeat forever:
1. activate $Y$ once;
2. activate $Y$ until $X$ is safe, that is, until $X$ is not adjacent to $v$, or is adjacent
   to $v$ and cannot step onto it;
3. activate $X$ once.

Step 2 terminates with probability 1, by Step 3. So both robots are activated infinitely
often, almost surely. $X$ moves only from safe states, so **$X$ never visits $v$** on any
execution. $\square$

**Remarks.**
- Only sequential activations are used, so the theorem holds under SSYNC and ASYNC.
- Under FSYNC it fails; see §5.2.
- Under M1, a single robot that moves to a fair-random port in every activation performs a
  simple random walk on the cycle. The walk is recurrent, so the robot visits every node
  infinitely often almost surely, and exclusivity is trivial. So under M1 one robot
  suffices, while two never do. M1 is thus degenerate for this question. It is not the
  model of [DPT13], and we do not use it further.

**Machine check.** `k2.py` enumerates every support assignment of a 2-robot algorithm
(every nonempty subset of the allowed actions in every view) under SEQ:
- for $n = 3, \dots, 13$ under M2;
- for even $n \le 12$ also under M1.

It checks each assignment for a fair end component. **No algorithm is correct.** The largest
case is 117,649 algorithms for $n = 12$ (M1) and for $n = 13$. The search also confirms the
sanity cases for $k = 1$: it fails under M2 and works under M1, as the remark says.

### 4.2 Theorem B: three robots with coins when $3 \mid n$ (SSYNC)

**Coin-Min.** Robots read patterns $\delta(r)$ from themselves, as in [BLMPTT16, Table 7].
Coin-Min consists of:
- the legitimate rules RL1–RL3;
- the convergence rules RC1–RC4;
- RC5 as corrected by Bérard et al.: $(R_2, F_1, R_1, F_{n-4}) \to$ Back;
- **one new rule, RP:** in the periodic configuration $P = (x, x, x)$, with
  $x = n/3 - 1$, a robot moves with probability $1/2$, and the scheduler picks the edge.

**$B_n$ with $y = 0$ (caveat C2).** $B_n$ includes $y = 0$, as in Definition 9 and Lemma 3 of
[BLMPTT16]: the two other robots are adjacent and the isolated robot is on the axis, which
happens for odd $n$. RC2 (Doubt) applies there.

An implementation that matches F-R-T sequences with zero-length blocks removed must handle this
case separately: $R_1 F_0 R_1$ collapses to $R_2$. Our first implementation did not, and it
deadlocked at $n = 11$ and $13$; it is fixed in `coinmin.py`. This is an artefact of the
encoding, not a gap in the paper.

**Lemma B1 (classification).** For $3 \mid n$, $n \ge 12$, every tower-free configuration
other than $P$ lies in exactly one of $A_n, B_n, C_n, D_n, E_n, L^1_n, L^2_n, L^3_n$.

*Proof.* Consider the three gaps.
- All three equal: this is $P$.
- Two equal positive gaps, with the third gap different (possibly 0): this is $B_n$.
- Two zero gaps: this is $D_n$.
- All three distinct and positive: this is $C_n$, or $L^2_n$ when $(x, z) = (1, 2)$.
- Exactly one zero gap and two distinct positive gaps: this is $A_n$, $E_n$, $L^1_n$ or
  $L^3_n$.

Bérard et al. use $\gcd(n, 3) = 1$ only to exclude $P$. $\square$

**Lemma B2 (the deterministic part never creates $P$).** Every SSYNC step of the
deterministic rules, from a configuration other than $P$, leads to a configuration other
than $P$.

*Proof.* In every class except $D_n$, exactly one robot is enabled.
- RC2 sends the gaps $(x, y, x)$ to $(x - 1, y, x + 1)$. Two gaps differ, so the result is
  not $P$.
- RC3 sends $(x, z, y)$, with $x < z < y$, to $(x - 1, z + 1, y)$. Being $P$ would need
  $y = z + 1 = x - 1$, which is impossible since $y > z$.
- RC1, RC5 and RL1–RL3 start from or end in configurations with two adjacent robots. $P$ has
  no adjacent robots for $n \ge 6$.
- In $D_n$ both border robots may move. The result is $(1, n - 5, 1) \in B_n$, or a
  configuration with an adjacent pair. Neither is $P$. $\square$

**Lemma B3 (leaving $P$).** Consider $P$ and any nonempty set $A$ of activated robots, with
$|A| = s$.
- *Exactly one robot of $A$ moves* with probability $s \cdot 2^{-s} \ge 3/8$.
- The result of that move is the configuration with gaps $(x - 1, x, x + 1) \ne P$.
- Every outcome is collision-free. Since $x \ge 3$, robots moving into a gap of $x$ empty
  nodes from both sides end at least $x - 2 \ge 1$ apart.

So the system leaves $P$ after a geometric number of rounds, almost surely. By Lemma B2 it
never comes back.

**Theorem B.** For every $n = 3m \ge 12$, Coin-Min solves exclusive perpetual exploration
with probability 1 under SSYNC (hence also under FSYNC and SEQ), from every tower-free
configuration.

*Proof.*
1. By Lemma B3, almost surely the system reaches a configuration other than $P$ and never
   returns.
2. From there the execution is an execution of the deterministic algorithm of [BLMPTT16],
   started from a non-periodic configuration.
3. Their inductive proof (Section 7.4: convergence trees for each class, parametrised by the
   gaps, then the legitimate cycle $L^1 \to L^3 \to L^2 \to \cdots$) never uses
   $\gcd(n, 3) = 1$, except through the classification (Lemma B1). So it shows that a
   legitimate configuration is reached and that the legitimate phase explores perpetually.
4. Safety: the rule RP is safe by Lemma B3. The deterministic rules are safe by
   [BLMPTT16]; their SSYNC model check, and ours, agree. $\square$

**Corollary.** With coins under SSYNC, the minimum number of robots for exclusive perpetual
exploration is:
- 3 for every $n \ge 10$: from Theorem A, Theorem B, and [BLMPTT16] for $3 \nmid n$;
- at least 3 for every $n$.

Without coins:
- the minimum is 5 for $3 \mid n$, $5 \nmid n$, $n \ge 12$;
- it is at least 7 for $15 \mid n$;
- no number of robots works for $n \in \{3, 6\}$.

So **coin flips do help**. They remove every arithmetic condition, and they bring the
minimum down to the value it takes for $3 \nmid n$.

## 5. Computer checks

All the checks run in `.venv`, on one core, in about
7 CPU-minutes in total.

### 5.1 Two robots (Theorem A)

`k2.py` enumerates every support assignment.

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| algorithms (M2, SEQ) | 7 | 21 | 49 | 147 | 343 | 1029 | 2401 | 7203 | 16807 | 50421 | 117649 |
| correct | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Under M1 the counts are 49, 343, 2401, 16807 and 117649 for $n = 4, 6, 8, 10, 12$, and again
none is correct.

### 5.2 Side check: two robots under FSYNC

The same enumeration under FSYNC (M2) finds correct algorithms:

| $n$ | correct algorithms |
|---|---|
| 3, 4, 6 | none |
| 5 | 3 |
| 7 | 20 |
| 8 | 11 |
| 9 | 117 |

None of them is deterministic. An example for $n = 5$:
- at $m = 1$, move away;
- at $m = 2$, move away or stay, with probability $1/2$ each.

So under FSYNC, coins help even for $k = 2$ on some rings. We did not pursue this for general
$n$; FSYNC is not the problem's model.

### 5.3 Coin-Min

`coinmin.py` builds the support MDP and runs the fair-end-component check.

**SSYNC.**
- Coin-Min is correct for every $n$ from 10 to 25, and for $n = 27$ and $n = 30$. This
  includes every $n = 3m$ from 12 to 30.
- It is also correct under SEQ for $n = 3m$ from 12 to 30.
- *Control:* the same algorithm without RP fails at every $n = 3m$ from 12 to 30, because it
  deadlocks at $P$.

**ASYNC.** `async_check.py` models CORDA with instantaneous moves: Look and coin first, the
move later, and in a symmetric view the scheduler picks the edge at move time.
- For $n = 10, 11$: correct, which agrees with [BLMPTT16].
- For $n = 12$ there is a **collision**. `async_trace.py` prints a shortest execution (the
  output below is the program's, with positions in the order $r_0, r_1, r_2$ and $+1$
  meaning clockwise):
  1. From $P = (0, 4, 8)$, robots $r_0$ and $r_1$ both take the RP coin and decide to move.
  2. $r_0$ moves to 11.
  3. $r_2$ looks at $(11, 4, 8)$, which is a $C_n$ configuration, and RC3 makes it decide
     to move $+1$, to node 9.
  4. The stale coin move of $r_1$ executes ($4 \to 3$).
  5. $r_0$ moves $11 \to 10$.
  6. $r_1$ looks at $(10, 3, 8)$, which is $B_n$ with gaps $(4, 1, 4)$, decides Doubt, and
     moves $3 \to 2$.
  7. $r_0$ moves $10 \to 9$.
  8. The pending move of $r_2$ to node 9 collides with $r_0$.
- The same pattern appears at $n = 15$.

So **Theorem B does not extend to ASYNC as it stands.**

## 6. Caveats

- **C1. The model matters.**
  - Theorem B uses M2 and SSYNC.
  - Under M1 the question becomes trivial: one robot suffices (§4.1, remark).
  - Under ASYNC, Coin-Min is unsafe (§5.3).
- **C2. Implementing [BLMPTT16].** $B_n$ includes $y = 0$ (Definition 9; Lemma 3 of
  [BLMPTT16]). Run-length pattern matching must handle this case explicitly (§4.2). This is
  not a gap in the paper; an earlier version of this report wrongly claimed one (E4).
- **C3. What we checked of Bérard et al.'s proof.**
  - We read the statements and structure of their inductive proof, not every tree.
  - For $3 \mid n$ we rely on their proof, plus Lemmas B1 and B2.
  - Our machine check covers $n \le 30$, and the referee's covers $n \le 36$.
- **C4. Model of a coin in a symmetric view.**
  - We let the scheduler choose the edge after seeing the coin.
  - Theorem A holds even against a scheduler that commits to the edge before the coin.
  - Theorem B holds against the stronger scheduler.
- **C5. "Coins help" here is about the minimum number of robots.** We did not attempt the
  other deterministic impossibilities:
  - $k \mid n$ with $k \ge 4$;
  - even $k$;
  - $k \in \{n-4, n-3, n-2\}$ and $(n-k) \mid n$.

## 7. What remains open

1. **ASYNC with coins.** Is there a 3-robot randomized algorithm for $3 \mid n$ under ASYNC?
   The stale-coin collision of §5.3 has to be prevented. One idea is to make the
   deterministic rules wait near $P$ until any pending coin move must have been executed;
   but oblivious robots cannot tell. Theorem A already gives the lower bound of 3 for ASYNC.
2. **$n = 9$ with three robots, and $n < 10$ in general.** Deterministic robots cannot do it
   [BMPT10]. With coins it is unknown. The exhaustive support search is too large here (about
   $7^{10}$ algorithms for $n = 7$), and a smarter synthesis would be needed.
3. **The other symmetric-start obstructions.** Do coins make even $k$, and $k \mid n$ with
   $k \ge 4$, solvable under SSYNC? The obstruction is the same kind of symmetry. A coin
   breaks it, but one needs an algorithm that handles the asymmetric configurations
   afterwards.
4. **FSYNC with two robots.** Coins help for some $n$ (§5.2). For which $n$ do they help?
