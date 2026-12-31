# Terminating ring exploration under SSYNC when 10 divides n

Survey: `problems/oblivious-exploration.json`, variant `ring-ssync` (triage entry [146] in
`verify/survey/OPEN-TRIAGE.md`), open question:

> What is the minimum number of robots under SSYNC when $n$ is a multiple of 10 (four and five
> robots are impossible)? This is the SSYNC case of the characterisation of solvable pairs
> $(n, k)$ asked for in [FIPS13].

## Corrections applied

All corrections of the referee report `proof/ring-exclusive-multiple-10-review.md` have been
applied:

- **F1 (phase C for $k = 5$).** The old orientation rule ("$t+1$ occupied") picks no direction
  when $m = 2$. Phase C now uses the referee's rule: "$t-1$ empty and $t-2, \dots, t-(m+1)$
  occupied by singles, with exactly one robot outside the fixed group" (§4.2). The rule is
  re-checked for $k = 5, 7, 9$ (§5).
- **F2 (citation).** "Corollary 2" is the numbering of INRIA RR-6838 (2009), the version read.
- **F3 (attribution).** Lemma Q generalises [LPT10] Lemma 1 (case 1) and [FIPS13] Lemma 2.1,
  and Devismes et al. (SSS 2012) assert the co-prime requirement without proof. The new
  content is the general statement and the cases $k = 6, 8, 9$.
- **F4.** [BLMPTT16] checked $k = 7$ only for $n \le 13$, in the asynchronous FIPS model;
  this is evidence for $n = 10$ only.
- **F5.** The algorithm is written for a fixed $k$. The robots know $n$ from full visibility,
  which justifies the $n$-dependent overrides.
- **F6.** Our implementations are cross-checks by one author and share the override code;
  `mc.py` covers phase A only. The referee's all-phase model check is recorded in §5.

## 0. Status (short)

**Solved: for every $n$ with $10 \mid n$ and $7 \nmid n$, the minimum is exactly 7.**

- **Lower bound (new, short proof).** We prove a *quotient lemma*. Suppose $d \ge 2$ divides both
  $n$ and $k$, and $k/d$ robots cannot explore the $(n/d)$-ring under SSYNC. Then $k$ robots
  cannot explore the $n$-ring under SSYNC. Combined with the 3-robot impossibility of Devismes,
  Petit and Tixeuil [DPT13], it shows that **$k$ robots fail whenever $\gcd(n, k) \ge k/3$ and
  $k < n$**.
  - For $10 \mid n$ this rules out 4, 5 and **6** robots.
  - 6 robots fail on every even ring with $n \ge 8$, and on every ring with $3 \mid n$, $n \ge 9$.
  - Before this, only two cases were proved: $k \mid n$ [FIPS13], and $k = 4$ with $n$ even
    [LPT10]. Lemma Q is a general form of their arguments (the evenly spaced start is $d = k$;
    [LPT10] Lemma 1 lets "the four robots behave as two", $k = 4$, $d = 2$). What is new is the
    general statement and the cases $k = 6, 8, 9$.
- **Upper bound (new algorithm, machine-checked for all $n$).** Algorithm *R\** uses 7 robots
  and works for every $n \ge 10$ with $7 \nmid n$, under SSYNC, from every tower-free start. It
  has three phases:
  1. gather into a block without towers;
  2. the middle robot forms a tower;
  3. one robot walks round the ring.

  The proof has three parts:
  - two general lemmas (every move except a "peel" strictly increases a canonical potential);
  - a peel lemma, checked by computer for all $n$ through a compression argument;
  - an explicit model check of phase A for the small rings, $10 \le n \le 13$ (and in fact up
    to $n = 40$);
  - the referee's own node-level SSYNC model check of all three phases, for every
    $n \in \{10, \dots, 27, 30\}$ with $7 \nmid n$.
- **When $70 \mid n$.** 7 is impossible ($7 \mid n$) and 9 is impossible when $3 \mid n$.
  - If $3 \nmid n$, the same algorithm with 9 robots works (checked for all $n \ge 19$ with
    $3 \nmid n$). So the minimum is **9 when $140 \mid n$**, and **8 or 9 when
    $n \equiv 70 \pmod{140}$**: 8 robots then quotient to 4 robots on an odd ring, where 4 robots
    do work, so the lemma says nothing.
  - If $210 \mid n$, the minimum is at least 11 when $4 \mid n$ (at least 8 otherwise), and we
    have no algorithm.

Confidence:
- lower bound: high (a short lifting argument on top of a published theorem);
- upper bound: high (general lemmas, a compression check, our cross-checks, and the
  referee's re-implementation from the text);
- novelty: about 85% for both. No paper states either; see §2.

**A note on the brief.** The brief described the question as *exclusive perpetual*
exploration. The survey entry [146] is the `ring-ssync` variant: **terminating** exploration,
towers allowed during the run, global weak multiplicity detection. We answer that question.

For the exclusive perpetual variant with $10 \mid n$:
- if $3 \nmid n$, 3 robots are known to suffice [BMPT10, BLMPTT16];
- if $30 \mid n$, `proof/ring-exclusive-multiple-3.md` gives "at least 7, open".

## 1. Model

This is the survey's `ring-ssync` statement, which is the model of [FIPS13], [LPT10] and [DPT13].

- **Ring and robots.**
  - An anonymous, unoriented ring of $n$ nodes, with no chirality.
  - $k$ anonymous, oblivious, deterministic robots with no lights and no communication.
  - The robots do not know $n$.
- **Views and multiplicity.**
  - Each Look shows the whole ring, with global *weak* multiplicity detection: for each node,
    empty, one robot, or a tower of at least two robots.
  - A view is the unordered pair of readings in the two directions.
  - If the two readings are equal (a symmetric view) and the robot moves, the scheduler chooses
    the direction.
- **Scheduler: SSYNC** (called ATOM in [LPT10]). In each round the scheduler activates a
  non-empty subset of robots, and they perform Look–Compute–Move atomically. The scheduler is
  fair: every robot is activated infinitely often.
- **Task: terminating exploration.**
  - Every node is visited by at least one robot.
  - Eventually the configuration is terminal: no robot ever moves again.
- **Starts.** The algorithm must work from **every** initial configuration without towers.
  Symmetric and periodic starts are included.
- **Towers.** Towers may be formed during the run.

**Facts used for $k$ odd and $\gcd(n, k) = 1$.**
- No configuration is periodic.
- A configuration has at most one axis of symmetry.
- A symmetric tower-free configuration has exactly one robot on its axis, which we call
  $X$, the axis robot. Every other robot has a mirror twin.
- In a rigid (asymmetric) configuration, the $2k$ oriented readings are pairwise distinct.

## 2. Literature

A literature agent and our own reading covered:
- the local PDFs;
- forward citations of [FIPS13], [LPT10] and [BLMPTT16] on Semantic Scholar;
- arXiv 2009–2026.

| paper | model | result | answers / implies? |
|---|---|---|---|
| Flocchini, Ilcinkas, Pelc, Santoro, Algorithmica 2013 [FIPS13] (read) | ASYNC, weak global multiplicity, every tower-free start, terminating | $k \mid n$ impossible (Lemma 2.1, evenly spaced start, holds under FSYNC). Theorem 3.4: $17 \le k < n$ with $\gcd = 1$ suffices | Gives an upper bound: the least $k \ge 17$ co-prime with $n$. Conclusion: "what happens if $k < 17$?" is open |
| Lamani, Potop-Butucaru, Tixeuil, SIROCCO 2010 / arXiv 0910.0832 [LPT10] (read) | lower bound in ATOM (SSYNC), algorithm in CORDA, weak multiplicity | 4 robots impossible for even $n$ (Lemma 1). 5 robots suffice when $\gcd(n, 5) = 1$. Appendix: 4 suffice under SSYNC for odd $n > 7$ | Conjectures impossibility whenever $\gcd(n, k) > 1$, $k < n$. Lemma 1 is the case $k = 4$ only; its proof is informal ("the four robots behave as two") |
| Devismes, Petit, Tixeuil, TCS 2013 / RR-6838 [DPT13] (RR-6838 read; numbering below is the report's) | SSYNC (distributed fair scheduler), strong multiplicity, every towerless start, possibly probabilistic | RR-6838 Corollary 2: for $k \le 3$ and every $n > k$ there is no exploration protocol (counting distinguishable tower configurations; $k = 3$, $n = 4$ by enumeration) | The base case of our quotient lemma |
| Bérard, Lafourcade, Millet, Potop-Butucaru, Thierry-Mieg, Tixeuil, Distrib. Comput. 2016 [BLMPTT16] (read) | model checking of the whole [FIPS13] algorithm in its asynchronous model, starts with at most one axis | Verifies $k = 7$ only for $n = 8, \dots, 13$, **including $n = 10$**, and $k = 5$ for $n \le 18$. Conjectures odd $5 \le k < 17$ works for $n < 18$ | Evidence for the upper bound at $n = 10$ only (every 7-robot start on 10 nodes has at most one axis). It does not give the minimum, since nothing then excluded 6 robots. Nothing for $n \ge 20$ |
| Devismes, Lamani, Petit, Raymond, Tixeuil, SSS 2012 / arXiv 1105.2461 (grid exploration) | — | states that "deterministically exploring a ring expects the number $k$ of robots to be co-prime with $n$", with no proof or citation | An unproved assertion, matching the [LPT10] conjecture; Lemma Q proves part of it |
| Ilcinkas, LNCS 11340 chapter, 2019 (read) | survey | lists $\kappa^-(n) \ge 5$ for even $n$ under SSYNC; FIPS for $k \ge 17$ | No new bound |
| D'Angelo, Di Stefano, Navarra, Nisse, Suchan, Algorithmica 2015; D'Angelo, Navarra, Nisse, Distrib. Comput. 2017 | ASYNC, exclusive; rigid starts (2015); aperiodic starts with symmetry breaking for odd $k$ (2017) | Align reaches $(0^{k-2}, 1, n-k-1)$ without towers; Ring Clear gives exclusive *perpetual* exploration | Could probably be combined with a tower-and-walk phase into a terminating algorithm. Nobody states this, and the proofs are long |
| Klasing, Markou, Pelc, TCS 2008; D'Angelo, Di Stefano, Navarra (gathering, 2014) | gathering | gathering results | No |
| Forward citations (Semantic Scholar) of FIPS13, LPT10, BLMPTT16; arXiv 2009–2026 | — | myopic or luminous ring exploration, Coq impossibility certificates (Balabonski et al., the $k \mid n$ type), model-checking tools | No |

**Verdict.**
- The question is open in the literature, as the survey says (confidence about 85%).
- No paper proves impossibility for any pair with $\gcd(n, k) > 1$ other than $k \mid n$ and
  $(k = 4, n \text{ even})$. In particular, 6 robots on even rings is not ruled out anywhere.
- No paper gives a proved algorithm for $5 < k < 17$ on a general family of $n$. For $n = 10$,
  $k = 7$, [BLMPTT16] gives model-checking evidence (for the FIPS algorithm), which is
  consistent with our answer.

**Could not access:**
- D'Angelo–Di Stefano–Navarra 2014 and DISC 2012 (gathering);
- the full text of DNN17 this time (earlier project reading used);
- Devismes et al., WRAS 2010 (small rings);
- Lamani's thesis (2013);
- the SIROCCO 2010 text of [LPT10] (the arXiv version was read);
- the Flocchini–Prencipe–Santoro book.

## 3. Method

1. **Lower bound.** Lift any $k$-robot algorithm to an algorithm for $k/d$ robots on the
   quotient ring, using starts that are invariant under rotation by $n/d$.
2. **Design.** We designed the gathering phase around a canonical potential: $\lambda(C)$, the
   lexicographically largest of the $2k$ readings of the gap word. An exhaustive SSYNC model
   checker on gap words guided the design (`search/ring-exclusive-10/`).
   - The first attempt let symmetric configurations use the same "lexmax" move as rigid ones.
     It produced towers and cycles in exactly five symmetric families.
   - Replacing all symmetric moves by "the axis robot moves if it can, otherwise the ends of
     its block step outward" removed every problem for $n \ge 14$.
3. **Proof.**
   - Two hand lemmas show that every move except a peel increases $\lambda$.
   - A peel lemma, checked for all $n$ by a compression argument (as in
     `proof/ring-exclusive-multiple-3.md` §4.5), shows that every peel is compensated within
     6 moves.
   - A cycle argument then gives termination.

Total CPU time is about 7 minutes on one core.

## 4. Result

### 4.1 The quotient lemma (lower bounds)

Lemma Q is a general form of two published arguments: [FIPS13] Lemma 2.1 (the evenly spaced
start, $d = k$) and [LPT10] Lemma 1, case 1, where robots with identical views are activated
together and "the four robots now behave as two" ($k = 4$, $d = 2$). Its new content is the
general statement and the cases $k = 6, 8, 9$ in the table below.

**Lemma Q.** Let $d \ge 2$ divide $n$ and $k$, with $k < n$. If no deterministic SSYNC
algorithm lets $k/d$ robots explore the $(n/d)$-ring and stop from every tower-free start,
then no deterministic SSYNC algorithm lets $k$ robots do so on the $n$-ring.

*Proof.*
- **Setup.** Let $\rho$ be the rotation by $m = n/d$, and let $A$ be a $k$-robot algorithm.
  Write $\pi$ for the projection of the $n$-ring onto the $m$-ring, $v \mapsto v \bmod m$.
- **Lifting starts.** Lift every tower-free configuration $C'$ of $k' = k/d$ robots on the
  $m$-ring to $C = \pi^{-1}(C')$: $k$ robots, tower-free, and $\rho$-invariant.
- **Views.** A robot's view in a $\rho$-invariant configuration $C$ is its view in $C'$ read
  $d$ times round.
  - This holds with multiplicities too: the multiplicity at $v$ equals the multiplicity at
    $\pi(v)$, so towers correspond to towers.
  - Hence the view in $C$ is a function of the view in $C'$, and it is symmetric exactly when
    the $C'$-view is symmetric.
- **The quotient algorithm.** So $A$ induces a $k'$-robot algorithm $A'$ on the $m$-ring: a
  robot does what $A$ prescribes for the lifted view.
- **Lifting executions.** Take any fair SSYNC execution of $A'$ from $C'$. Lift it as follows.
  - Whenever a robot $r'$ is activated, activate its whole fibre $\pi^{-1}(r')$ of $d$ robots.
  - When $r'$ has a symmetric view and the scheduler sends it one way, send the fibre the
    $\rho$-equivariant way.

  Robots of a fibre have identical views (since $\rho$ preserves orientation), so they move
  $\rho$-equivariantly. The lifted configuration stays $\pi^{-1}$ of the quotient one. The
  lifted execution is a fair SSYNC execution of $A$.
- **Conclusion.** A node $v$ is visited iff $\pi(v)$ is visited in the quotient, and the lifted
  configuration is terminal iff the quotient one is. So if $A$ explores and stops from $C$,
  then $A'$ explores and stops from $C'$.
- **Contradiction.** $A'$ cannot do this from every tower-free start. ∎

Weak and strong multiplicity agree in the quotient up to the information $A$ uses. [DPT13]
proves its impossibility with strong multiplicity, which is a stronger robot. Its
impossibility also holds for probabilistic protocols and uses sequential schedules for
$n > 4$ (and an enumeration, its Theorem 2, for $k = 3$, $n = 4$). So its Corollary 2 (the
numbering of INRIA RR-6838, 2009, the version we read) applies to $A'$: there is no SSYNC protocol for $k' \le 3$ robots on any ring with
more than $k'$ nodes.

**Corollary.** Under SSYNC, $k$ robots cannot explore an $n$-ring and stop ($k < n$) whenever
some $d \ge 2$ divides $\gcd(n, k)$ with $k/d \le 3$, that is, whenever $\gcd(n, k) \ge k/3$.
In particular:

| $k$ | impossible when |
|---|---|
| 4 | $n$ even ([LPT10] Lemma 1, reproved) |
| 5 | $5 \mid n$ ([FIPS13]) |
| 6 | $2 \mid n$ or $3 \mid n$ (new) |
| 8 | $4 \mid n$ (new) |
| 9 | $3 \mid n$ (new) |

With $10 \mid n$ this rules out $k = 4, 5, 6$. Here $n/2 \ge 5 > 3$, so the case $n = 4$ of [DPT13]
is not even needed.

**Scope.** These impossibilities are proved under SSYNC, so they also hold under ASYNC. They
use a *periodic* start, which the problem allows ("every tower-free start").

### 4.2 Algorithm R\* (for $k$ odd and $\gcd(n, k) = 1$; instantiated with $k = 7$)

**Gap words.**
- A tower-free configuration is the cyclic word $g = (g_0, \dots, g_{k-1})$ of gaps (empty
  nodes between consecutive robots), up to rotation and reflection.
- A *reading* is the word read from one gap in one direction.
- $\lambda(C)$ is the lexicographically largest reading. It is a canonical form, so
  $\lambda(C) = \lambda(C')$ iff $C$ and $C'$ are congruent.
- The *block* is $(n - k, 0, \dots, 0)$: all robots on consecutive nodes.

**Phase A** (tower-free, not the block):

- **Rigid configuration.** Let $w = \lambda(C)$, read from gap $G^*$ in direction $d$, and let
  $i \ge 1$ be the least index with $w_i \ge 1$. The robots met after $G^*$ are
  $c_0, c_1, \dots$. Robot $c_{i-1}$ (between $w_{i-1}$ and $w_i$) moves one node in
  direction $d$, into gap $w_i$. It is the only robot that moves.
- **Symmetric configuration, $X$ has empty neighbours.** $X$ moves to a neighbour; the
  scheduler chooses which.
- **Symmetric configuration, $X$ blocked.** Let the *block of $X$* be the maximal run of
  occupied consecutive nodes containing $X$. The two ends of that block (twins) each move one
  node outward, away from $X$. This is a *peel*.
- **Overrides** (only for $n = 10$ and $n = 13$; `overrides.py`). The algorithm is written
  for a fixed $k$, and the robots see the whole ring, so they know $n$ and can apply
  $n$-dependent rules. (Phase C also relies on $k$ being built in: under weak multiplicity a
  robot cannot count the robots in a tower.) For $n = 13$ the result of the override is not
  itself overridden; the plain rule takes over.
  - In $(1,0,1,0,1,0,0)$ and $(2,0,2,0,2,0,0)$, the two pairs flanking the opposite node move
    their outer robots one node towards $X$'s block. (The configuration is: pair, gap, pair,
    gap, the block of three containing $X$, gap.)
  - In $(1,1,1,0,0,0,0)$, the two single robots join the ends of $X$'s block.

**Phase B** (the block): the middle robot $X$ moves onto a neighbour. This creates the only
tower. With $m = (k-1)/2$, the result is, in some direction:
- $m$ singles;
- an empty node;
- the tower $t$;
- $m - 1$ singles.

**Phase C** (one tower $t$). Orient the ring so that $t - 1$ is empty and
$t-2, \dots, t-(m+1)$ are occupied by single robots, with exactly one robot outside the fixed
group below (the referee's rule, F1; the earlier rule "$t+1$ occupied" picks no direction when
$m = 2$, that is $k = 5$, once the walker has left $t+1$). The fixed group is:
- singles on $t-(m+1), \dots, t-2$;
- $t-1$ empty;
- the tower on $t$;
- singles on $t+1, \dots, t+m-2$.

The one remaining robot, the *walker*, is at $t + j$. If $m - 1 \le j \le n - m - 3$, it moves
to $t + j + 1$. Otherwise nothing moves: at $j = n - m - 2$ the walker sits next to
$t - (m+1)$, which is terminal.

**Safety (no unwanted tower in phase A).**
- A rigid move enters a gap with $w_i \ge 1$.
- $X$ enters an empty neighbour.
- The two peel targets lie in two different gaps (the outer gaps of the two ends). These gaps
  are mirror images of each other, and they coincide only if $X$'s block contains all the
  robots, which is the block itself. Each is non-empty because the block of $X$ is maximal.
- Under SSYNC the enabled robots are one robot, the axis robot alone, or a twin pair. Any
  subset of them yields a tower-free configuration.

**No deadlock.**
- A non-block word has at least two non-zero gaps, so $i$ exists.
- In a symmetric word, either $X$ is free, or its block has two distinct ends.

### 4.3 Correctness of phase A

**Lemma 1** (rigid moves). A rigid move strictly increases $\lambda$.

*Proof.*
- The move changes only $w_{i-1}$ (+1) and $w_i$ (−1).
- So the reading from $(G^*, d)$ after the move first differs from $w$ at position $i - 1$
  (if $i \ge 2$, where $0 \to 1$) or at position 0 (if $i = 1$, where $w_0 \to w_0 + 1$).
  In both cases it increases.
- Hence $\lambda(\text{new}) \ge$ that reading $> w = \lambda(\text{old})$. ∎

**Lemma 2** (axis moves). A move of the axis robot $X$ strictly increases $\lambda$.

*Proof.*
- Let $w$ be the lexmax reading and $\sigma$ the reflection. The reading from
  $(\sigma G^*, -d)$ is the same word $w$.
- $X$'s two gaps $e$ and $\sigma e$ (both of size $a \ge 1$) occupy two positions $p < q$ of
  $w$. In the mirrored reading they are exchanged.
- $X$ moves into one of them, so the other grows to $a + 1$. In one of the two readings the
  grown gap sits at position $p$ and the shrunk one at $q$. That reading first changes at $p$,
  upwards. ∎

So only peels can fail to increase $\lambda$. (`lamcheck.py` confirms this on every
configuration for $n \le 26$: 0 violations.)

**Peel lemma** (computer-checked). Let $k = 7$ and $n \ge 14$. From every symmetric
configuration $S$ in which $X$ is blocked (other than the block), every SSYNC execution
reaches, within 6 moves, either the block or a configuration with $\lambda > \lambda(S)$. It
does so without towers and without deadlock.

**Theorem A.** For $k = 7$ and every $n \ge 10$ with $7 \nmid n$, every fair SSYNC execution of
phase A from a tower-free start reaches the block, with no tower ever formed.

*Proof for $n \ge 14$.*
- **The move graph.** Consider the graph whose vertices are the tower-free non-block
  configurations up to congruence. It has an edge for every SSYNC step that moves at least
  one robot.
- **It is acyclic.** Suppose there is a cycle, and let $C$ be its vertex with the largest
  $\lambda$ (unique, since $\lambda$ is canonical).
  - The next vertex on the cycle has $\lambda \le \lambda(C)$. So by Lemmas 1 and 2, $C$'s
    step is a peel.
  - Going round the cycle forever from $C$ is then an infinite execution that never exceeds
    $\lambda(C)$ and never reaches the block. That contradicts the peel lemma.
- **Executions reach the block.**
  - Some robot is always enabled.
  - An enabled robot stays enabled until a move happens, because the configuration does not
    change in between.
  - So fairness forces a move in finite time.
  - Hence the sequence of configurations is a path in a finite acyclic graph, and it ends at
    the block.

*Proof for $10 \le n \le 13$.* An explicit model check (§5) with the overrides. ∎

**Theorem.** For every $n \ge 10$ with $7 \nmid n$, R\* with 7 robots explores the ring and
stops, under SSYNC, from every tower-free start.

*Proof.*
- By Theorem A the block is reached. Every node occupied by the block has been visited.
- Phase B: only $X$ is enabled, and it forms the tower.
- Phase C: only the walker is enabled. Its configurations always contain exactly one tower,
  so they are never confused with phases A and B. The orientation is unambiguous: from the
  tower, only one side has an empty neighbour followed by $m$ singles. The walker visits the $n - k$ nodes outside the old block,
  then stops next to the group, in a terminal configuration. ∎

**Answer for $10 \mid n$, $7 \nmid n$.** By §4.1 at least 7 robots are needed, and by the
theorem 7 suffice. So the minimum is **7**. This includes $n = 10$, where [BLMPTT16] also
model-checked the FIPS algorithm with 7 robots.

### 4.4 Other odd $k$, and the case $70 \mid n$

- Lemmas 1 and 2 hold for every odd $k$. The peel lemma was checked by the same compression
  argument for two more values:
  - $k = 9$ (horizon 7 moves): it holds for every $n \ge 18$. It fails only at $n - 9 \in \{2, 4, 8\}$.
  - $k = 5$ (horizon 6): it holds for every $n \ge 10$; it fails only at $n \in \{7, 9\}$.
- So R\* gives:
  - **9 robots for every $n \ge 19$ with $3 \nmid n$**;
  - 5 robots for every $n \ge 11$ with $5 \nmid n$ (under SSYNC), which recovers [LPT10] with
    a different algorithm. This needs the corrected phase-C orientation (F1); with it, the
    referee's `review/k5fix.py` model-checks all three phases for $k = 5$ and every
    $n \in \{11, \dots, 24\}$ with $5 \nmid n$.
- Phases B and C are the same with $m = (k-1)/2$ and the orientation rule of §4.2.

**When $70 \mid n$:**

| $k$ | status |
|---|---|
| 7 | impossible ($7 \mid n$) |
| 8 | impossible when $4 \mid n$; **open** when $n \equiv 70 \pmod{140}$ (the quotient is 4 robots on an odd ring, which is solvable) |
| 9 | impossible when $3 \mid n$; **suffices** when $3 \nmid n$ |
| 10 | impossible ($10 \mid n$) |

So for $70 \mid n$ with $3 \nmid n$, the minimum is 9 if $140 \mid n$, and 8 or 9 if
$n \equiv 70 \pmod{140}$. For $210 \mid n$ the next candidate is 11 (or 8 when $4 \nmid n$),
and it is unchecked.

## 5. Computer checks

All files are in `search/ring-exclusive-10/` (see `README.txt`). Total CPU time is about
7 minutes, on one core.

- **Model check of phase A** (`mc.py`; `run2.py`, `run3.py`). It covers phase A only, on gap
  words.
  - Exhaustive SSYNC semantics on gap words: every subset of the enabled robots, and every
    direction choice for a symmetric view.
  - It checks for towers, deadlocks and cycles.
  - $k = 7$: no tower, deadlock or cycle for every $n$ from 10 to 36 with $7 \nmid n$, and for
    $n = 40$ (233,529 classes). For $n = 10$ and $13$ this uses the overrides; plain R\* has
    a cycle at $n = 10$ and $n = 13$ only.
  - $k = 9$: clean for $n \in \{14, 16, 19, 20, 22, 23\}$; cycles at $n = 11, 13, 17$, which
    are small rings outside the claim.
- **Peel lemma for all $n$** (`peel.c`, mode `compressed`).
  - **Offsets.** In one step a gap changes by at most 2 (it has two end robots), so after
    $t \le T$ moves the offsets satisfy $|\delta| \le 2T$.
  - **What the rule compares.** Everything the rule and the test "$\lambda > \lambda(S)$" look
    at is a comparison $h_i$ vs $h_j$ or $h_i$ vs $S_j$, or a zero test. Here $h = S + \delta$.
    The rule's tests are lexmax readings, the axis test, first non-zero entry, the ends of
    $X$'s block, target availability and the block test.
  - **What the compression keeps.** It must preserve the signs of $S_i - S_j - c$ for
    $|c| \le 4T$, and of $S_i - c$ for $c \le 2T + 2$.
  - **The family.** A blocked $X$ forces a gap 0, so the smallest value is 0. Capping the
    differences between consecutive distinct values at $4T + 1$ preserves all those signs. The
    image of a configuration is again a configuration, with the same symmetry and periodicity.
    So it suffices to check the symmetric $X$-blocked words with values from 0 and capped
    differences.
  - **$k = 7$** ($T = 6$, cap 25; also run with cap 30): 101,400 words, all of them except 6
    pass (`out7.txt`). The 6 failures have $N = n - 7 \in \{2, 3, 6\}$, that is
    $n \in \{9, 10, 13\}$. All their differences are at most 3, below the cap, so no other word
    compresses onto them. Hence the lemma holds for every $n \ge 14$ (and for $n = 11, 12$).
  - **$k = 9$** ($T = 7$, cap 29): 18,480,511 words. There are 12 failures, all with
    $N \in \{2, 4, 8\}$ (`out9.txt`), so the lemma holds for $N \ge 9$.
  - **$k = 5$:** 1,300 words, 3 failures with $N \in \{2, 4\}$.
  - The worst-case horizon actually observed is 6 for $k = 7$ (`horizon.py`: exactly 6 for all
    $15 \le n \le 30$), and 7 for $k = 9$.
- **Cross-checks.**
  - `dumpcmp.py`: the C rule and the Python rule agree on every word with $N \in \{9, 13, 16\}$
    ($k = 7$; 106,729 words) and $N \in \{10, 11\}$ ($k = 9$; 119,322 words).
  - `crosscheck.py`: `algo.py` is a node-level implementation of all three phases, written from
    the specification above (robots compute oriented views from positions). It agrees with the
    gap-word rule on every tower-free configuration for $n \in \{10, 11, 12, 13, 15, 16, 20\}$,
    with no mismatch.
  - Simulating phases B and C from the block gives termination with all $n$ nodes visited,
    after $n - 6$ moves. After fix F1, `phaseBC.py` repeats this for $k = 5, 7, 9$, every
    $n < 60$ co-prime with $k$, and both directions of the phase-B move.
  - These are cross-checks written by one author. They share the override code
    (`crosscheck.py` imports `overrides.py` and the gap rule), so they are not independent.
- **The referee's checks** (`review/`, no code shared with ours):
  - `mc_review.py`: a node-level implementation written from §4.2 only, with an exhaustive
    SSYNC model check of **all three phases** in one graph. It passes for every
    $n \in \{10, \dots, 27, 30\}$ with $7 \nmid n$. It found the $k = 5$ phase-C bug (F1).
  - `k5fix.py`: the same check with the corrected orientation, clean for $k = 5$ and
    $11 \le n \le 24$, $5 \nmid n$.
  - `peel_review.py`, `peel9_review.py`: the compression argument reproduced independently.
- **Lemma 1 and 2 sanity check** (`lamcheck.py`): for $k = 7$ and every $n \le 26$, no rigid or
  axis move fails to increase $\lambda$.

## 6. Caveats

- **The all-$n$ proof rests on a C program** (the peel lemma via compression) and on the C code
  matching the specification. Our own cross-checks are by one author; the referee re-derived
  the offset bound and the caps, and re-implemented the rule from §4.2 (§5).
- **SSYNC only.** The peel moves a twin pair. Under ASYNC a stale twin could move after the
  configuration changed, and we did not add the completion rules that would be needed. The
  survey's question is the SSYNC one.
- **Number of moves.** It is finite; we did not bound it. $\lambda$ only bounds it by the
  number of configurations.
- **The lower bound uses Corollary 2 of [DPT13] (RR-6838 numbering),** which we did not re-prove. The case
  $n' = 4$ of it, proved by enumeration, is not needed for $10 \mid n$.
- **Small rings use explicit overrides** ($n = 10, 13$), found by a small search
  (`search10.py`). They change the rule only on configurations with $n - 7 \in \{3, 6\}$.
- **Novelty.** Neither the quotient lemma nor a proved algorithm for $k = 7$ appears in what we
  could read. The main risk is the unread D'Angelo et al. gathering papers and Lamani's thesis.

## 7. What remains open

1. **$n \equiv 70 \pmod{140}$ with $3 \nmid n$:** are 8 robots enough? The quotient lemma says
   nothing, because 4 robots do work on the odd quotient ring.
2. **$210 \mid n$:** the 11-robot peel check is beyond a cheap compression run. It would need
   about $10^{11}$ raw words, so a smarter enumeration of order types is required. 8 robots
   are also open when $4 \nmid n$.
3. **The general characterisation.** Is $\gcd(n, k) \ge k/3$ (our corollary) the true boundary?
   Lamani et al. conjecture impossibility for every $\gcd(n, k) > 1$. The first open pair is
   $k = 8$, $n \equiv 2 \pmod 4$ with $n > 8$, or $k = 10$ with $\gcd(n, 10) = 2$.
4. **R\* for every odd $k$** with $\gcd(n, k) = 1$: Lemmas 1 and 2 are general, but the peel
   lemma has been checked only for $k \in \{5, 7, 9\}$. A human proof of the peel lemma would
   give $k$ robots for every odd $k$ co-prime with $n$, from some $n_0(k)$ on.
5. **ASYNC versions** of the 7- and 9-robot algorithms (completion rules for the peel), and
   **move bounds**.

## References

- [FIPS13] P. Flocchini, D. Ilcinkas, A. Pelc, N. Santoro. Computing without communicating:
  ring exploration by asynchronous oblivious robots. Algorithmica 65(3), 2013.
- [LPT10] A. Lamani, M. Potop-Butucaru, S. Tixeuil. Optimal deterministic ring exploration with
  oblivious asynchronous robots. SIROCCO 2010; arXiv 0910.0832.
- [DPT13] S. Devismes, F. Petit, S. Tixeuil. Optimal probabilistic ring exploration by
  semi-synchronous oblivious robots. TCS 498, 2013; INRIA RR-6838, 2009 (the version read;
  theorem numbers cited from it).
- S. Devismes, A. Lamani, F. Petit, P. Raymond, S. Tixeuil. Optimal grid exploration by
  asynchronous oblivious robots. SSS 2012; arXiv 1105.2461.
- [BLMPTT16] B. Bérard et al. Formal verification of mobile robot protocols. Distrib. Comput.
  29(6), 2016.
- [BMPT10] L. Blin, A. Milani, M. Potop-Butucaru, S. Tixeuil. Exclusive perpetual ring
  exploration without chirality. DISC 2010.
- D. Ilcinkas. Oblivious robots on graphs: exploration. LNCS 11340, 2019.
- G. D'Angelo, G. Di Stefano, A. Navarra, N. Nisse, K. Suchan. Algorithmica 72(4), 2015;
  G. D'Angelo, A. Navarra, N. Nisse. Distrib. Comput. 30(1), 2017.
