# Exclusive perpetual exploration of rings whose size is a multiple of 3

Survey: `problems/oblivious-exploration.json`, variant `ring-exclusive-perpetual`, first open
question:

> What is the minimum number of robots for exclusive perpetual exploration of a ring whose
> size is a multiple of 3, from every configuration without towers?

## Corrections applied

All corrections from the referee report `proof/ring-exclusive-multiple-3-review.md` have been
applied:

- **E1 (literature).** We read D'Angelo, Navarra and Nisse, *Distrib. Comput.* 2017
  (Search-Ring, HAL hal-01326473), and Theorem 6 (Ring Clear) of D'Angelo et al.,
  *Algorithmica* 2015, and cite both. Together they very probably already imply the 5-robot
  upper bound. The contribution is recast accordingly (§0, §2), and DNN17 §5 is cited for
  Lemma B.
- **E2 (code).** The C progress loop is capped at 6 moves and has been re-run; it passes (§5).
- **E3 (§4.5).** The wording about the un-move is now precise.
- **E4 (§4.4).** $N - H \ge 4$ needs $n \ge 12$; $n = 11$ is covered by the explicit check.
- **E5 (§0).** Our explicit model check is called "separate", not "independent".
- **E6 (§4.1).** For $n = 3$, one robot is ruled out by Lemma A.

## 0. Status (short)

**Solved for every $n = 3m \ge 12$ with $5 \nmid n$: the minimum is 5.** This is the first explicit statement of the answer, with an independent, machine-checked proof. The upper bound is very probably implied, though never stated, by [DNN17] combined with [DDNNS15, Theorem 6] (see §2). For $n \in \{3, 6\}$
no number of robots works. For $n = 9$ no number works, but only if Lemmas 4 and 7 of Blin et
al. hold; we did not re-check them. For $15 \mid n$ the minimum is at least 7, and the upper
bound is open.

- **Lower bound.** We prove it here, and it holds even under FSYNC:
  - 3 robots fail on every ring with $3 \mid n$, because they can be evenly spaced;
  - 4 robots fail on every ring, as does every even number of robots, because a symmetric start
    has no robot on the axis;
  - 5 robots fail when $5 \mid n$.
- **Upper bound.** We give an explicit algorithm for 5 oblivious robots, which we call
  *Crawl-5*. It works under ASYNC (and hence under SSYNC and FSYNC), from every tower-free
  configuration including the symmetric ones, on every ring with $n \ge 11$ and
  $\gcd(n, 5) = 1$.
- **How the correctness proof is checked.**
  - The safety part (no collision, no swap, under ASYNC) is a general argument. It rests on a
    one-step property of the rule.
  - The convergence part rests on a *local progress lemma*. It is checked by computer on a
    finite family of gap words, and a compression argument (§4.5) makes that check cover every
    ring size.
  - A separate explicit ASYNC model check covers every $n$ from 11 to 33 with
    $\gcd(n, 5) = 1$. It was written by the same author; the referee's independent
    re-implementation extends it to $n \le 39$, with the same state counts. It explores every interleaving and every pending move.

**What is new, and what is not.** The upper bound is very probably already implied by published
work, though no paper states it:

- D'Angelo, Navarra and Nisse 2017 [DNN17], Search-Ring and Theorem 3: for odd $k$,
  Break-Symmetry turns any aperiodic tower-free start into an asymmetric configuration, then
  hands over to the rigid-start algorithm of [DDNNS15];
- [DDNNS15], Theorem 6: Ring Clear solves exclusive perpetual *exploration* from rigid starts
  for $4 < k < n - 3$, $n > 9$, $(n, k) \ne (10, 5)$.

For $\gcd(n, 5) = 1$ every start is aperiodic, so the composition gives 5 robots for
$n \ge 11$. DNN17 never states exploration, though, and its pseudo-code header for Search-Ring
says $k \ge 6$ while its Table 2 says $5 \le k$.

Our contribution is therefore:
- the first explicit answer to the survey's question, minimum 5 for $3 \mid n$, $n \ge 12$,
  $5 \nmid n$, together with the lower bounds;
- a short, self-contained algorithm, not taken from those papers;
- a machine-checked proof of that algorithm for every $n$.

Confidence:
- high for the lower bound;
- high for the upper bound (our proof; a referee re-implemented the algorithm from the text
  and model-checked it for $11 \le n \le 39$);
- about 80% that the explicit statement is unpublished;
- about 70% that DNN17 together with DDNNS15 already implies the upper bound.

## 1. Model

This is the model of Blin, Milani, Potop-Butucaru and Tixeuil [BMPT10], and of the survey's
`statement`.

- **Ring.** An anonymous, unoriented ring of $n$ nodes, with no port labels and no common
  chirality. The scheduler fixes the orientation of each Look, and it may change between Looks.
- **Robots.** $k$ robots, anonymous, oblivious, with no lights.
- **Visibility.** Full visibility. A robot's *view* is the ring as seen from its node: the two
  sequences of gaps (numbers of empty nodes between consecutive robots), read in the two
  directions, given as an unordered pair. If the two readings are equal the view is
  *symmetric*, and if such a robot moves, the scheduler chooses the direction.
- **Scheduler: ASYNC.** This is CORDA with instantaneous moves, as in [BMPT10, §2] and
  [BLMPTT16]. Look, Compute and Move are separated in time, so a robot may move on an outdated
  snapshot, but a Look never sees a robot on an edge. The scheduler is fair: every robot is
  activated infinitely often. SSYNC and FSYNC executions are special ASYNC executions, so an
  impossibility under FSYNC holds under all three, and an algorithm that works under ASYNC
  works under all three.
- **Exclusive perpetual exploration** ([BMPT10]; [Ilc19, §2.1]).
  - Every node is visited *by every robot* infinitely often.
  - No two robots are ever on one node.
  - No two robots ever cross one edge in opposite directions.
- **"From every configuration without towers"** means literally every exclusive initial
  configuration, symmetric (non-rigid) ones included. Ilcinkas [Ilc19, §2.2] gives the
  definition: "starting from any initial configuration without towers". It is also the set
  used in [BMPT10] and [BLMPTT16]. This differs from D'Angelo et al. [DDNNS15], who only start
  from rigid configurations, that is, asymmetric and aperiodic ones. Nothing is excluded here:
  periodic and symmetric starts count, which is exactly why $3 \mid n$ is special for three
  robots, since the start $(x, x, x)$ exists.
- **Difference from our earlier result** (`proof/human-proof.md`,
  `Theorems/RingOblivious*.lean`).
  - That result has visibility 1, allows towers and is non-exclusive, so its theorem
    (three oblivious robots cannot explore perpetually under SSYNC) is about a different model.
  - Here robots see the whole ring, and exclusivity is required.
  - Nothing from that proof is used here.

**Facts about configurations** with $k$ odd and $\gcd(n, k) = 1$, and $k = 5$ in particular:

- A configuration is never periodic: a rotation symmetry would have an order dividing both
  $k$ and $n$.
- It has at most one axis of reflection, since two axes would compose into a rotation.
- A symmetric configuration has exactly one robot on its axis, because $k$ is odd and the axis
  meets at most two nodes. We call that robot the *axis robot*. Every other robot has a
  *twin*: its mirror image, with the mirrored view.
- In a rigid configuration, the $2k$ oriented views (robot, direction) are pairwise distinct.
  So a rule that names "the robot and direction minimising X" is well defined, and only that
  robot moves.

## 2. Literature

| paper | model | result | answers / implies the question? |
|---|---|---|---|
| Blin, Milani, Potop-Butucaru, Tixeuil, DISC 2010 [BMPT10] (HAL report v1 read; LNCS text not accessible) | ASYNC (CORDA, instantaneous moves), oblivious, full view, no chirality, every tower-free start | 3 robots for $n \ge 10$; 3 impossible for $n < 10$; impossibility for $n-2$, $n-3$, $n-4$ robots and for $n-k'$ robots when $k' \mid n$; $n-5$ robots for odd $k \ge 7$ with $k \nmid n$ | No. The report's Phase II has no rule for $(x, x, x)$ and cites [FIPS13] (gcd condition) to exclude it. Ilcinkas and Bérard et al. read the DISC version as assuming $3 \nmid n$ |
| Bérard, Lafourcade, Millet, Potop-Butucaru, Thierry-Mieg, Tixeuil, Distrib. Comput. 2016 [BLMPTT16] | ASYNC / SSYNC / FSYNC, 3 robots, every tower-free start | ASYNC counterexample at $n = 10$; corrected rule RC5, model-checked for $n \in \{10, 11, 13, 14, 16\}$, proved for $n \ge 10$ with $\gcd(n, 3) = 1$ | No: assumes $3 \nmid n$ |
| Ilcinkas, survey chapter, LNCS 11340, 2019 [Ilc19] | survey | Lemma 1: $k \mid n$, $k < n/2$ impossible, even under FSYNC with memory; quotes [BMPT10]: even $k$ impossible; quotes $\kappa^-(n) = 3$ "for $n$ and $k$ co-prime" | Implies $\kappa^-(n) \ge 4$ for $3 \mid n$, $n \ge 9$, and with even $k$ excluded, $\ge 5$. Does not discuss the upper bound |
| D'Angelo, Di Stefano, Navarra, Nisse, Suchan, Algorithmica 2015 [DDNNS15] | ASYNC, **rigid starts only**, oblivious, no chirality | Theorem 6: Ring Clear solves exclusive perpetual clearing **and exploration** from any exclusive rigid start, for $n > 9$, $4 < k < n - 3$, except $(n, k) = (10, 5)$ | Alone, 5 robots from rigid starts only. Combined with [DNN17] it very probably gives every start when $\gcd(n, 5) = 1$ |
| Bonnet, Défago, Petit, Potop-Butucaru, Tixeuil, SRDS-W 2014 | SSYNC, protocols on rigid configurations, mechanised | 5 robots on 10 nodes impossible (as reported by [Ilc19]) | No ($n = 10$) |
| Doan, Bonnet, Ogata 2017; Doan, Riesco, Ogata SSS 2019 | model checking (Maude) | reproduce the [BLMPTT16] counterexample; a tool | No |
| Sangnier, Sznajder, Potop-Butucaru, Tixeuil, FMSD 2020 | FSYNC, parameterised SMT | the 3-robot algorithm is collision-free for $n > 10$; bugs in the $n-5$ algorithm | No |
| D'Angelo, Navarra, Nisse, Distrib. Comput. 30, 2017 [DNN17] (HAL hal-01326473 read: Table 2, Theorem 3, Search-Ring, §5) | ASYNC (CORDA), oblivious, no chirality; every aperiodic exclusive start, symmetric included (if $k$ is even, no axis through an empty node) | exclusive searching for $10 \le n$, $5 \le k \le n - 3$, $(n, k) \notin \{(10, 5), (10, 6)\}$. For odd $k$, Break-Symmetry reaches an asymmetric configuration, then the algorithm of [DDNNS15] runs. §5: if $k$ is even and an axis passes through an empty node, a synchronous execution causes a collision or blocks the search | **Very probably implies** the upper bound when combined with [DDNNS15, Theorem 6]: 5 robots from every start if $\gcd(n, 5) = 1$, $n \ge 11$. It never states exploration, and the pseudo-code header says $k \ge 6$. §5 contains the even-$k$ argument |
| Amoussou-Guenou et al., NETYS 2020; Balabonski et al., SSS 2021; Altisen et al., ICDCS 2026; Bournat–Datta–Dubois; myopic luminous ring papers (Ooshita, Tixeuil, Kamei, Nagahama, 2018–2025); Sadhu–Mukhopadhyaya 2025 | synthesis, Coq, dynamic rings, myopic or luminous robots | other problems or models | No |

**How the search was done.**
- We listed the forward citations of [BMPT10] (Semantic Scholar and OpenAlex, 69 citing works)
  and of [BLMPTT16].
- We searched arXiv and the web for 2016–2026 work on exclusive perpetual exploration and
  symmetric starts.
- We read [Ilc19], [DDNNS15] and the [BMPT10] report in full where relevant.

**Verdict.** No published work *states* the answer for $3 \mid n$ (confidence about 80%; the
main risk is the inaccessible DISC 2010 text). The answer does follow implicitly.

- **Upper bound.** It follows from [DNN17, Theorem 3] combined with [DDNNS15, Theorem 6], as
  explained in the table (confidence about 70%; the doubts are DNN17's "$k \ge 6$" header,
  and that we did not check DNN17's proofs).
- **Lower bound.** It is folklore:
  - Lemma 1 of [Ilc19];
  - the even-$k$ symmetric argument. [Ilc19] attributes it to the DISC version of [BMPT10],
    and [DNN17, §5] gives it for searching. We give our own proof below.

**Our contribution** is the explicit answer, a short independent algorithm, and a proof
machine-checked for all $n$. That algorithm also covers rings with $3 \nmid n$, but there 3
robots are already known to suffice.

**Could not access:**
- the DISC 2010 LNCS text of [BMPT10];
- the ICDCN 2014 version of [DNN17] (the journal version on HAL was read);
- Doan–Bonnet–Ogata 2017;
- Laure Millet's thesis;
- the NETYS partial-information-games paper.

## 3. Method

1. **Lower bounds.** Symmetry arguments under FSYNC, where the scheduler's only freedom is the
   direction chosen for robots with symmetric views (§4.1).
2. **Design.** We designed a 5-robot algorithm with three properties.
   - There is a single mover in every configuration except one family, the "T-shapes", where a
     pair of twins must move.
   - The T-shape pair move is made ASYNC-safe by *completion* rules.
   - Exploration is a 5-move "crawl" through five rigid, pairwise non-congruent shapes. We
     found the crawl by a tiny enumeration, `crawl_search.py`.
3. **Checking.**
   - We model-checked the ASYNC semantics explicitly on small rings.
   - We proved safety by an invariant.
   - We proved convergence from a local progress lemma, which we verified for every ring size
     through a finite "compressed" family of gap words.

All code is in `search/ring-exclusive/`. Total CPU time is about 3 minutes on one core.

## 4. Result

**Theorem.** Let $n$ be a multiple of 3.

1. If $n \in \{3, 6\}$, no number of robots solves exclusive perpetual exploration from every
   tower-free start. For $n = 9$ the same holds, provided Lemmas 4 and 7 of [BMPT10] hold;
   we did not re-check them.
2. If $n \ge 12$ and $5 \nmid n$, the minimum number of robots is exactly **5**.
3. If $n \ge 12$ and $5 \mid n$, the minimum is at least 7. More generally, it is at least the
   smallest odd $k \ge 5$ with $k \nmid n$. Whether that many suffice is open.

### 4.1 Lower bounds (FSYNC, hence SSYNC and ASYNC)

**Lemma A** (evenly spaced; [Ilc19, Lemma 1], adapted to "every robot visits every node").

*Statement.* If $k \mid n$ and $k < n$, then $k$ robots fail.

*Proof.*
- Start with the robots evenly spaced. All robots have the same symmetric view.
- If the algorithm says "stay", nothing ever moves.
- If it says "move", the FSYNC scheduler moves all robots clockwise in odd rounds and
  counterclockwise in even rounds. The targets are empty because the spacing is at least 2.
- The configuration stays evenly spaced, and each robot visits only 2 nodes. Since $n \ge 3$,
  that is fewer than $n$. ∎

With $k = 3$ and $3 \mid n$, this rules out three robots on every ring whose size is a multiple
of 3. With $k = 5$ it rules out five robots when $5 \mid n$.

Under the weaker requirement "every node is visited by some robot", the same proof works when
$2k < n$, that is $k < n/2$, which is Ilcinkas's form. The case $n = 6$, $k = 3$ then needs
[BMPT10, Theorem 1].

**Lemma B** (even $k$; stated by [Ilc19] from [BMPT10]; the same axis argument, for searching,
is in [DNN17, §5]; our proof).

*Statement.* If $k$ is even and $2 \le k < n$, then $k$ robots fail.

*Proof.*
- **The start.**
  - If $n$ is odd, take a reflection $\sigma$ whose axis meets one node $w$ and the midpoint of
    one edge.
  - If $n$ is even, take $\sigma$ whose axis crosses two edges $e_1, e_2$.
  - Place the $k$ robots in $k/2$ mirror pairs, avoiding $w$. There is room, because
    $k \le n - 1$.
- **The scheduler keeps the configuration $\sigma$-symmetric.** Run FSYNC. Twins $x$ and
  $\sigma(x)$ have mirrored views. Whenever a robot's own view is symmetric, the scheduler
  picks mirrored directions. So $\sigma(x)$ always moves to $\sigma(\text{target of } x)$.
- **No robot ever reaches the axis.**
  - A robot that enters $w$ does so together with its twin, which is a collision.
  - A robot that crosses $e_i$ swaps with its twin, which is forbidden.
  - So, as long as exclusivity holds, no robot ever stands on $w$ or crosses $e_1$ or $e_2$.
- **Conclusion.** For $n$ odd, node $w$ is never visited. For $n$ even, each robot stays in one
  half. ∎

With $k = 4$ this rules out four robots on every ring with $n \ge 5$. It also rules out 6,
8, … robots.

**Small rings.**
- $n = 3$: only $k \le 3$ robots fit. $k = 3$ cannot move. $k = 1$ fails by Lemma A, since
  $1 \mid 3$ (and by [BMPT10, Lemma 12]). $k = 2$ fails by Lemma B.
- $n = 6$: $k = 1, 2, 4$ fail as above, $k = 3$ fails by Lemma A, and $k = 5 = n - 1$ fails.
  In the last case, the only movable robots are the two neighbours of the empty node. They are
  twins (the configuration is symmetric about the empty node), so they either never move or
  collide under FSYNC.
- $n = 9$: $k = 3$, 4, 6, 8 fail as above. $k = 5 = n - 4$ and $k = 7 = n - 2$ fail by
  [BMPT10, Lemmas 7 and 4]. Those proofs are sketchy, and we did not re-check them; see §6.
  Our algorithm does fail on $n = 9$: the checker finds a collision.

So for $3 \mid n$ and $n \ge 12$, at least 5 robots are needed, and at least the smallest odd
$k \ge 5$ with $k \nmid n$.

### 4.2 The algorithm Crawl-5

**Notation.**
- A configuration is the cyclic word $g = (g_0, \dots, g_4)$ of gaps between consecutive
  robots, with $\sum g_i = N = n - 5$, up to rotation and reflection.
- $M$ is the largest gap.
- If $M$ is attained by a unique gap $B$ (the *big gap*), the other four gaps, read from one
  end of the *chain* of robots to the other, form $h = (h_1, h_2, h_3, h_4)$. We read in the
  direction that makes $h$ lexicographically smaller than its reverse; $h$ equals its reverse
  exactly when the configuration is symmetric. The chain robots are $c_0, \dots, c_4$ in
  reading order. *Forward* is the reading direction, from $c_0$ towards $c_4$.

**The crawl.** The set $\mathcal L$ consists of the five rigid shapes

$$
(0,0,0,2) \to (0,0,1,1) \to (0,0,1,2) \to (0,1,0,2) \to (1,0,0,2) \to (0,0,0,2)\ \text{(shifted by one node)}.
$$

The moving robots are $c_3, c_4, c_2, c_1, c_0$ respectively, each moving one node forward.
After the five moves every robot has advanced one node, and the shape is the same. The five
shapes are asymmetric and pairwise non-congruent, so each one carries its own orientation.

**Rules.** A robot applies the first rule that matches.

1. **Symmetric configuration, axis robot $X$ not blocked** (its gaps $p \ge 1$): $X$ moves to
   either neighbour. The scheduler chooses, and both results are congruent.
2. **T-shape: symmetric, $X$ blocked.** From $X$, the gaps read $(0, q, r, q, 0)$.
   - If $q \ge 1$: the two twins next to $X$ move outward, away from $X$.
   - If $q = 0$ (a block of 5): the two end robots move outward. The targets are distinct
     because $r = n - 5 \ge 2$.
3. **Completion configuration** $I(q, r)$: from some robot $X$, the gaps read
   $(1, q-1, r, q, 0)$, so the configuration is a T-shape in which one near twin has already
   moved. The other near twin moves outward. This configuration is recognised as "moving the
   robot at distance 2 back gives a T-shape with axis $X$"; the recognition is unique (checked).
4. **Unique largest gap, rigid.** Take the chain $h$, oriented as above.
   - If $h$ or its reverse is in $\mathcal L$: make the crawl move.
   - If $h = (0,0,0,1)$ (completion of the block move): $c_0$ moves outward, into the big gap.
   - **R1:** if $h_1 \ge 1$, $c_0$ moves forward, which shrinks the chain.
   - **R2:** else if $h_4 \ge 1$, $c_4$ moves backward, which shrinks the chain.
   - **R3:** else $h = (0, h_2, h_3, 0)$ with $h_2 < h_3$, and $c_3$ moves backward, towards
     $c_2$.
5. **Tie for the largest gap, rigid.** Among the pairs (robot, side) where the gap on that side
   is $M$ and the gap on the other side is at least 1, take the pair whose view read towards the
   side of $M$ is lexicographically least. That robot moves away from the gap $M$, which makes
   the largest gap unique.

The code is `algo5.py` (on nodes) and `word5.py` / `word5.c` (on gap words). All three agree on
every configuration we compared.

### 4.3 Safety under ASYNC (general $n$)

**One-step facts** (S1–S4). Each is a property of a single application of the rule, so the
check in §4.5 covers every $n$:

- **(S1) Who is enabled.** In every configuration the enabled robots are one of:
  - a single robot;
  - the axis robot alone;
  - a T-shape twin pair.

  At least one robot is always enabled (there is no deadlock), and every target is an empty
  node.
- **(S2) T-shapes complete cleanly.** From a T-shape, the move of either twin alone gives a
  configuration in which the *only* enabled move is the other twin's same move.
- **(S3)** Rule 3 never matches two different moves.
- **(S4)** In rule R3, the condition $h_2 < h_3$ always holds.

**Invariant.** At every time, each pending move (computed but not yet executed) is a move that
the rule prescribes, in the current configuration, for that robot.

*Proof.*
- **Initially:** nothing is pending.
- **A Look:** it adds a prescribed move, or nothing.
- **A Move by $x$ in a configuration with a single enabled robot (or the axis robot):** by the
  invariant, only $x$ had a pending move. After the move, nothing is pending.
- **A Move in a T-shape:** both twins may be pending. Suppose twin $y$ moves first.
  - By (S2), the pending move of $y'$ is exactly what the new configuration prescribes.
  - When $y'$ moves, nothing is pending.
- **Collisions and swaps:** every executed move goes to a node that is empty at that moment,
  and moves are instantaneous. So there is no collision and no swap. ∎

### 4.4 Convergence and exploration

**Following the configurations.** By the invariant, the sequence of configurations of any
ASYNC execution follows the rule's move graph. On classes up to congruence this graph is
deterministic:
- the axis robot's two choices give mirror images;
- a T-shape leads to the completion class $I$ and then to the symmetric class $S_1$, or under
  SSYNC directly to $S_1$.

By fairness and (S1), every configuration is eventually left.

**Local progress lemma** (checked for all $n$, §4.5).

*Statement.* Let $C$ be a configuration that is neither in $\mathcal L$ nor the block. Following
the rule from $C$, within at most 6 moves the robots reach either $\mathcal L$ or a configuration
whose largest gap exceeds $M(C)$. From the block they reach $\mathcal L$ in 6 moves.

**Proof of convergence.**
- Suppose an execution never enters $\mathcal L$.
- Let $C$ be a configuration that occurs infinitely often and has the largest $M$ among those.
  It is not the block, since the block leads to $\mathcal L$.
- Each occurrence of $C$ is followed by the same class path, except that an $I$-class may be
  skipped. Skipping one does not matter, because $M(I) = M(T)$ for the T-shape $T$ just
  before it, so the first configuration of larger $M$ never lies at $I$.
- Hence a configuration with $M > M(C)$ occurs infinitely often, which contradicts the choice
  of $C$. ∎

**Exploration.**
- In $\mathcal L$, $H \le 3$. For $n \ge 12$ (that is $N \ge 7$), the largest gap is
  $N - H \ge 4 > 2 \ge \max h_i$. So the crawl is well defined, with a single mover, and
  $\mathcal L$ is closed (checked). For $n = 11$, $N - H \ge 3 > 2$ still holds, and that case
  is covered by the explicit model check (§5).
- Each period of five moves translates the shape by one node in a fixed direction, the
  orientation that the shape itself fixes.
- So every robot visits every node, infinitely often.

### 4.5 Why a finite check covers every $n$

Everything the rule tests along a path of at most 6 moves is a comparison of one of two kinds:
- $g_i + \delta_i$ against $g_j + \delta_j$, as in the largest gap, ties, lexicographic views,
  symmetry tests and the completion pattern;
- $g_i + \delta_i$ against a constant at most 2.

Here $|\delta_i| \le 6$, since each move changes a gap by at most 1. More precisely:
- the rule itself is evaluated only on configurations reached after $t \le 5$ moves, so its
  offsets are at most 5;
- the "un-move" in rule 3's recognition adds 1, which gives at most 6;
- the configuration reached after the 6th move is only tested for membership in $\mathcal L$
  and for "$M > M(C)$", which also have offsets at most 6.

So only two kinds of fact about the word matter:
- the signs of $g_i - g_j - c$ for $|c| \le 12$;
- the signs of $g_i - c$ for $c \le 8$.

**The compression map.** Sort the distinct values $v_1 < \dots < v_m$ of the word. Replace
$v_1$ by $\min(v_1, 9)$, and each difference $v_{t+1} - v_t$ by $\min(v_{t+1} - v_t, 13)$.
This map preserves all those signs. So every word behaves, for 6 moves, exactly as its
compressed image does, and the image is itself a configuration on some ring.

**The finite family.** It is: smallest value at most 9, consecutive distinct values differing
by 1 to 13, at most 5 values, every arrangement on the 5 positions, sum $\ge 7$, not constant.

**The check.** `word5.c compressed` checks, on all 39,802,940 words of the family:
- (S1)–(S4);
- the closure of $\mathcal L$, and that the move made there is the crawl move;
- the local progress lemma.

Every check passes. The longest progress path has exactly 6 moves, from the block with
$N = 7$, so the bound 6 used to choose the constants is consistent. A constant word would need
$5 \mid N$, which is excluded.

## 5. Computer checks

All in `search/ring-exclusive/`, using the project's virtual environment.

- **`crawl_search.py`.** Enumerates 5-move crawl cycles with rigid, pairwise non-congruent
  shapes of $H \le 3$; we chose the first one listed.
- **`check_async.py n …`.** An explicit ASYNC model check of `algo5.py`.
  - A state is the occupied nodes plus the set of pending moves.
  - All interleavings of Looks and Moves are explored, from every tower-free configuration.
  - It checks: no collision; no deadlock; pending moves always agree with the rule; no cycle
    outside $\mathcal L$; $\mathcal L$ closed; the crawl makes each robot visit all $n$ nodes.
  - It passes for $n \in \{11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33\}$,
    with up to 479,127 states.
  - It fails, as expected, for $n = 7, 8, 9$ (collisions).
  - `trace.py` prints a shortest failing path. It found the bug in the first version (a missing
    completion rule for the block).
- **`progress.py`.** Checks the local progress lemma on classes for $n \le 27$; at most 6 moves
  are needed.
- **`crosscheck.py` and `dumpcmp.py`.**
  - `crosscheck.py`: `word5.py` and `algo5.py` agree on every configuration, robot and
    direction for $n = 12, 13, 17, 18, 21$.
  - `dumpcmp.py`: `word5.c` and `word5.py` agree on every word with sum
    $N \in \{7, 8, 9, 13, 16, 22\}$.
- **`word5.c compressed`.** The all-$n$ check of §4.5. It takes 6 seconds.
  - Following the referee (E2), the progress loop is now capped at exactly 6 moves, the bound
    the compression lemma justifies. The first version accepted 7.
  - Re-run with the cap: all 39,802,940 words pass, and the longest path has 6 moves.
  - The referee also ran it with larger caps (smallest value $\le 11$, differences $\le 16$;
    `review/word5_caps.c`): 106,634,420 words pass, again with at most 6 moves.
- **Independent check by the referee** (`review/`). They re-implemented the rule from the
  report's text and model-checked it under ASYNC:
  - it passes for all $11 \le n \le 39$ with $5 \nmid n$, with the same state counts
    (479,127 at $n = 33$);
  - it agrees with `word5.c` on about 776,000 words.

## 6. Caveats

- **The all-$n$ argument depends on the compression lemma** (§4.5) and on the C code agreeing
  with the specification. That agreement was cross-checked against two independent
  implementations, one on nodes and one on gap words. A referee should re-derive the constants
  12 and 8 and re-run the check with larger caps. Raising the caps is cheap: the run takes
  seconds.
- **$n = 9$ rests on [BMPT10, Lemmas 4 and 7]**, for $k = 7 = n - 2$ and $k = 5 = n - 4$.
  Their proofs in the report are informal: the $n - 4$ proof argues about "the only
  information the algorithm may use", and the $n - 2$ proof for odd $n - 2$ is incomplete in
  the text. We did not run an exhaustive protocol search for $n = 9$. That would be a search
  over all SSYNC protocols for 5 or 7 robots on 9 nodes (about 25 decision points with 2–3
  actions each, plus a fair-cycle check). It is small, but not done.
- **The model is CORDA with instantaneous moves**, as in [BMPT10] and [BLMPTT16]. In an ASYNC
  model where robots can be seen in the middle of an edge, the analysis would have to be
  redone.
- **Novelty is limited** (E1). The upper bound is very probably implied by [DNN17] combined
  with [DDNNS15]. What is new is the explicit statement and the self-contained,
  machine-checked algorithm.
- **The even-$k$ lemma.** [Ilc19] attributes it to the DISC version of [BMPT10], which we could
  not read. Our proof is independent of that version.

## 7. What remains open

1. **$15 \mid n$.** The minimum is at least 7. Is 7 enough when $7 \nmid n$? Crawl-5's
   structure should generalise to any odd $k$ with $\gcd(k, n) = 1$:
   - symmetric configurations still have exactly one axis robot;
   - T-shapes become blocks centred on the axis;
   - the tie and contraction rules generalise.

   But the rule, its completion configurations and the progress lemma have to be redone, and
   the compressed family has many more words for 7 robots.
2. **When the smallest odd $k \ge 5$ with $k \nmid n$ shares a factor with $n$.** An example
   is $n = 105$ with $k = 9$. Then periodic starts exist, and neither the lower bound nor an
   algorithm is known.
3. **$n = 9$.** Machine-check [BMPT10, Lemmas 4 and 7], or find an algorithm.
4. **Formalisation.** The safety invariant and the compression lemma are good candidates for
   Lean. The finite check would need a certificate.

## References

- [BMPT10] L. Blin, A. Milani, M. Potop-Butucaru, S. Tixeuil. Exclusive perpetual ring
  exploration without chirality. DISC 2010, LNCS 6343; HAL inria-00464206 (report read).
- [BLMPTT16] B. Bérard, P. Lafourcade, L. Millet, M. Potop-Butucaru, Y. Thierry-Mieg,
  S. Tixeuil. Formal verification of mobile robot protocols. Distrib. Comput. 29(6), 2016.
- [DDNNS15] G. D'Angelo, G. Di Stefano, A. Navarra, N. Nisse, K. Suchan. Computing on rings by
  oblivious robots: a unified approach for different tasks. Algorithmica 72(4), 2015.
- [DNN17] G. D'Angelo, A. Navarra, N. Nisse. A unified approach for gathering and exclusive
  searching on rings under weak assumptions. Distrib. Comput. 30(1), 2017; HAL hal-01326473.
- [Ilc19] D. Ilcinkas. Oblivious robots on graphs: exploration. In: Distributed Computing by
  Mobile Entities, LNCS 11340, 2019.
- [FIPS13] P. Flocchini, D. Ilcinkas, A. Pelc, N. Santoro. Computing without communicating:
  ring exploration by asynchronous oblivious robots. Algorithmica 65(3), 2013.
