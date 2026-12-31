# Referee report: terminating ring exploration under SSYNC when 10 divides n

Report refereed: `proof/ring-exclusive-multiple-10.md`. Code refereed: `search/ring-exclusive-10/`.
The referee's own scripts are in `search/ring-exclusive-10/review/`. Total CPU time was about
3 minutes on one core, most of it spent re-running `peel.c` for $k = 9$.

## 0. Verdict

| claim | verdict |
|---|---|
| (1) Quotient lemma (Lemma Q) and its corollary: $k$ robots fail whenever $\gcd(n,k) \ge k/3$ and $k < n$ | **Correct.** The lifting argument is sound under SSYNC, with weak or strong multiplicity. The base case is [DPT13]: Corollary 2 in the numbering of INRIA RR-6838, which is the version that was read. The technique is not new (see F3), but the general statement and the cases $k = 6, 8, 9$ seem not to be in print. |
| (2) For $10 \mid n$ and $7 \nmid n$ the minimum is exactly 7 (algorithm R\*) | **Correct.** I re-implemented R\* from the report's text at node level, with no code shared with the author. My exhaustive SSYNC model check of all three phases passes for every $n \in \{10,\dots,27, 30\}$ with $7 \nmid n$. I checked the compression argument and reproduced it independently. |
| (3) $70 \mid n$: 9 robots suffice when $3 \nmid n$ ($n \ge 19$), so the minimum is 9 when $140 \mid n$ and 8 or 9 when $n \equiv 70 \pmod{140}$ | **Correct.** The arithmetic of the lower bounds checks out. The $k = 9$ peel lemma for all $n$ rests on `peel.c` alone. I re-ran it, and I checked its rule and its small cases independently (§3.4). |
| Side claim (§4.4): 5 robots for every $n \ge 11$ with $5 \nmid n$ | **Wrong as written.** Phase C is ill-defined for $k = 5$ (F1). It becomes correct after a one-line fix, which I checked for $11 \le n \le 24$. |

No error affects the main answer, which is that the minimum is exactly 7 for $10 \mid n$, $7 \nmid n$.
The findings below are one real error, in a side claim, plus corrections to citations and
attributions.

## 1. Findings (errors and gaps, with fixes)

**F1 (error, §4.4, side claim $k = 5$).** The text says "Phases B and C are the same with
$m = (k-1)/2$". For $k = 5$, $m = 2$:
- the fixed singles $t+1, \dots, t+m-2$ form an empty set;
- the walker starts at $t+1$ ($j = m-1 = 1$);
- after its first move, both $t-1$ and $t+1$ are empty.

The orientation rule "$t+1$ occupied, $t-1$ empty" then picks no direction. As written, every
robot stays still and the configuration is terminal before the ring is explored. My checker
reports `undefined` here (`mc_review.py 5 11`).

*Fix.* Orient by "$t-1$ empty and $t-2, \dots, t-(m+1)$ occupied by singles, with exactly one
robot outside the fixed group". With this fix, `review/k5fix.py` gives a clean model check of
all three phases for $k = 5$ and every $n \in \{11,\dots,24\}$ with $5 \nmid n$. The fix also
works for $k = 7, 9$. The 5-robot sentence in §4.4 and §0 should either state this variant or
be dropped.

**F2 (citation, §2, §4.1, §6).** "Corollary 2" is the numbering of INRIA RR-6838 (2009),
which is the version in `papers/`. The report cites it as the TCS 2013 paper. Either cite the
report, or check the TCS numbering. The survey data also says "Corollary 2 of the 2009 report".

Three remarks on [DPT13] that the report should state:
- Its impossibility holds for probabilistic protocols, with strong multiplicity and a
  distributed fair (SSYNC) scheduler. All three make it stronger than what Lemma Q needs.
- Its proof uses sequential schedules for $n > 4$, and an enumeration (Theorem 2) for
  $k = 3$, $n = 4$.
- The report rightly notes that the case $n = 4$ is not needed for $10 \mid n$.

**F3 (attribution, §2 and §4.1).** The lifting idea is already used in published proofs, in
two special cases:
- [LPT10] Lemma 1, case 1: with two axes of symmetry, R1, R3 and R2, R4 are activated
  together, and "the four robots now behave as two". This is $k = 4$, $d = 2$, after one move.
- [FIPS13] Lemma 2.1, the evenly spaced start: this is $d = k$.

Devismes, Lamani, Petit, Raymond and Tixeuil (*Optimal grid exploration by asynchronous
oblivious robots*, arXiv 1105.2461, SSS 2012) even write that "deterministically exploring a
ring expects the number $k$ of robots to be co-prime with $n$", with no proof or citation.
That matches the conjecture of [LPT10].

The report should present Lemma Q as a general form of these arguments. Its new content is
the general statement and the cases $k = 6$ ($2 \mid n$ or $3 \mid n$), $k = 8$ ($4 \mid n$)
and $k = 9$ ($3 \mid n$). It should not present the lifting technique itself as new. I found
no paper stating Lemma Q or those cases.

**F4 (minor, §2, [BLMPTT16]).** Bérard et al. checked the *whole* FIPS algorithm for
$k = 7$, $n = 8, \dots, 13$ (their Table 6), but only for non-periodic starts, meaning starts
with at most one axis. For $n = 10$, $k = 7$ every start is non-periodic, so the report's
reading is right: for $n = 10$ the upper bound 7 already had model-checking evidence. Their
model is the asynchronous one of FIPS. It is worth one sentence that this is evidence only,
for $n = 10$, and does not give the minimum, since nothing then excluded 6 robots.

**F5 (minor, §4.2 overrides).** The verbal description of the overrides was enough to
re-implement them: from the words alone, my implementation reproduces `overrides.py` exactly.
For $n = 13$, the result of the override $(2,0,2,0,2,0,0)$ is not itself overridden; the plain
rule takes over, and the model check covers it.

The report could add that robots can apply $n$-dependent overrides because they see the whole
ring and so know $n$. It should also say that the algorithm is written for a fixed $k$. Under
weak multiplicity a robot cannot count robots once there is a tower, so phase C relies on $k$
being built into the algorithm, which is standard (FIPS does the same).

**F6 (wording, §5).** `mc.py` checks phase A only, on gap words. Phases B and C are checked
only by simulation from the block, and in one direction of the phase-B move (`crosscheck.py`
uses `min(ds)`). This is correct, but my check (§3.1) is the first that treats all three
phases in one SSYNC graph. The "three independent implementations" of §0 were written by one
author and share the override code (`crosscheck.py` imports `overrides.py` and the gap rule).
They are cross-checks, not independent implementations.

## 2. The model (check (a))

The report's §1 matches the survey's `ring-ssync` statement in
`problems/oblivious-exploration.json`, which says: "As the ASYNC setting, from every initial
configuration without towers and with global weak multiplicity detection, but each activated
robot executes its whole Look–Compute–Move cycle atomically". It also matches the model of
[LPT10]: ATOM, multiplicity detection, views $C^{+i}, C^{-i}$, and a symmetric view lets the
scheduler choose the direction. And it matches [DPT13]:
- the "distributed fair scheduler" is SSYNC;
- multiplicity detection is strong;
- the problem asks that every computation from a towerless start terminates and that every
  node is visited.

Terminating exploration, towers allowed during the run, and every tower-free start including
periodic ones: all as in the report.

The survey's current entry says "for $10 \mid n$ at least six". The report improves this to
7 exactly.

## 3. Independent checks

### 3.1 Node-level SSYNC model check of all three phases (check (c))

`review/mc_review.py` is written from §4.2 of the report only:
- positions on $\mathbb{Z}_n$ with real multiplicities;
- the axis robot is found as the robot $x$ with $2x - v$ preserving the configuration;
- the rigid mover is computed from the lexmax reading;
- the peel uses the ends of the maximal block;
- the overrides are coded from the verbal description;
- phase B moves the middle robot either way;
- phase C needs exactly one tower with the fixed group, and the walker moves while
  $m-1 \le j \le n-m-3$.

States are count vectors up to rotation and reflection. Every non-empty subset of enabled
robots is tried, with every direction choice for a symmetric view.

It checks, from every tower-free start:
- no tower is formed in phase A;
- every reachable configuration with a tower is a phase-C configuration, with orientation
  unambiguous;
- no reachable configuration is terminal except the final pattern;
- the reachable move graph is acyclic (Kahn's algorithm);
- a node-level run of B and C from the block, in both directions of the phase-B move, visits
  all $n$ nodes.

Results:

| $k$ | $n$ | starts (classes) | result |
|---|---|---|---|
| 7 | 10, 11, 12, 13, 15–20, 22–27, 30 | 8, …, 34,112 | clean for every $n$: no tower, deadlock or cycle; the only terminal state is the final one; B+C visit all nodes in $n-6$ moves |
| 7, overrides off (`noover.py`) | 10, 13 | | cycles (10 and 20 cyclic classes). $n = 11, 12$ are clean. This confirms the report: plain R\* fails only at $n = 10, 13$ in this range (also at $n = 9$, outside the claim) |
| 9 | 19, 20, 22, 23 | 2,494, …, 17,930 | clean |
| 5, as written | 11 | | `undefined` in phase C (F1) |
| 5, fixed C (`k5fix.py`) | 11–14, 16–19, 21–24 | | clean |

My counts of tower-free classes agree with `mc.py` for $n = 10, 11, 13, 20, 30$:
8, 20, 76, 1,980 and 34,112. Running the author's `run3.py` gives the same counts, and it is
clean too.

### 3.2 Rule agreement

- `review/peel_review.py agree n` is my second, gap-level rule. It agrees with my node-level
  rule on every tower-free, non-override configuration for $n = 13$ (917 words) and $n = 20$
  (27,125 words).
- `review/dumpcmp_review.py` compares `peel.c`'s `dump` rule with my gap-level rule:
  - $k = 7$, $N = 16$: 74,606 words, 0 mismatches;
  - $k = 9$, $N = 10$: 43,749 words, 0 mismatches;
  - $k = 9$, $N = 11$: 75,573 words, 0 mismatches.

### 3.3 The compression lemma and `peel.c` (check (d))

**Offsets.** One SSYNC step moves each robot at most one node. A gap has two end robots, so it
changes by at most 2 per step, and $|\delta_i| \le 2t$ after $t$ steps.

**What the rule and the test compare.** The rule is applied at depths $\le T-1$, and the test
$\lambda > \lambda(S)$ at depths $\le T$. Every quantity they compare has one of these forms:
- $h_i$ against $h_j$, which needs the sign of $S_i - S_j - c$ with $|c| \le 4T$. This covers
  the lexmax readings, the axis test (equal readings) and the rigid mover's index.
- $h_i$ against $S_j$ (the $\lambda$ test), which needs the sign of $S_i - S_j - c$ with
  $|c| \le 2T$.
- $h_i$ against a constant in $\{0, 1, 2\}$, which needs the sign of $S_i - c$ with
  $-2T \le c \le 2T + 2$. This covers the zero tests, the block test and the tower test.

**What compression preserves.** Map the sorted distinct values $0 = v_0 < v_1 < \dots$ to
$v'_0 = 0$ and $v'_{j+1} - v'_j = \min(v_{j+1} - v_j,\ 4T+1)$. Then:
- a difference of at most $4T$ is kept exactly, since every consecutive step inside it is
  below the cap;
- a difference above $4T$ stays above $4T$ with the same sign.

Since $v_0 = 0$ is forced (the blocked $X$ has a gap 0), and $4T + 1 > 2T + 2$ for $T \ge 1$,
every needed sign is preserved. By induction on depth, the trees of $S$ and $S'$ agree step
for step, with the same $\delta$. In particular $S'$ is again symmetric, X-blocked and not the
block, and a constant word appears in the tree of $S'$ only if one appears in the tree of $S$.

**The caps.** The caps 25 ($T = 6$) and 29 ($T = 7$) equal $4T + 1$. Gap $i$ can change by 2
in one step (when both its ends move), so $2T$, not $T$, is the right bound.

**`peel.c`.** It enumerates $g = (0, x_1, \dots, x_H, \dots, x_1, 0)$ with
$x_i \le H \cdot \mathrm{cap}$ and keeps the words whose consecutive distinct values differ by
at most the cap. This is exactly the image family.
- The axis robot is robot 0, and it is blocked because $g_0 = g_{K-1} = 0$.
- The tree tries one robot (both directions for $X$), or each twin alone, or both twins.
- `apply` flags a tower when a gap receives more entrants than its size. This is conservative:
  a robot moving into a gap of size 0 that is being vacated would also be flagged. It is never
  triggered by a passing run.
- Periodic words are skipped. For prime $k$ they cannot be images of words with $k \nmid n$.

Failures can only transfer to words that compress onto them. All failing words have
differences at most 3, below the cap, so each is the image of itself only. The conclusion
"all $n$ except $N \in \{2, 3, 6\}$" ($k = 7$) and "all $N \notin \{2, 4, 8\}$" ($k = 9$)
follows.

**Reproduction.**
- `review/peel_review.py compressed 25 6` is my own Python, with my own rule and node-level
  moves. It checks 101,400 words, the same number as `peel.c`. It finds the same 6 failures,
  plus one artefact: $(0,2,1,1,1,2,0)$, with $N = 7$, so $7 \mid n$. Its tree reaches the
  periodic word $(1,\dots,1)$, which my code counts as a failure. The word is only its own
  image and is outside the claim.
- `review/peel_review.py sum 1 45 6` checks the uncompressed words directly for every
  $N \le 45$ with $7 \nmid N$. The failures are exactly $N = 2, 3, 6$, as in `out7.txt`.
- `review/peel9_review.py 1 22` checks $k = 9$ by direct enumeration for $N \le 22$,
  $3 \nmid N$. The failures are exactly the 12 words of `out9.txt` ($N = 2, 4, 8$).
- I re-ran `peel.c` (`./peel 7 6 compressed 0 25`, `./peel 9 7 compressed 0 29`). It
  reproduces `out7.txt` and `out9.txt`: 101,400 words with 6 failures, and 18,480,511 words
  with 12 failures.
- With horizon $T = 5$ (`./peel 7 5 compressed 0 21`) there are 44 failures, including large
  words such as $(0,0,22,1,22,0,0)$. So the horizon 6 is really needed, not an artefact of
  the method.

The $k = 9$ compressed run (18.5 million words) was not re-implemented in Python, which would
exceed the budget. Its rule agrees with mine (§3.2), and its small-$N$ output matches my
direct enumeration.

### 3.4 Lemmas 1, 2 and Theorem A

- Lemma 1 is correct. The gaps $w_{i-1}$ and $w_i$ are distinct positions of the reading. The
  reading from $(G^*, d)$ goes up at position $i-1$, or at position 0 when $i = 1$.
- Lemma 2 is correct. $X$'s two gaps are distinct positions $p < q$ of $w$. In whichever of
  the two mirror readings has the grown gap at $p$, the first change is upwards.
- The cycle argument of Theorem A is correct, including cycles of length 1: a step to a
  congruent configuration would contradict the peel lemma at once.
- "No deadlock" holds, and fairness forces a move.

## 4. Phases B and C (check (e))

- **Phase B.** In the block only $X$ is enabled. Both directions give congruent
  configurations, with one tower of two robots.
- **Phase C.** Exactly one robot is enabled, so SSYNC adds no branching. For $k \ge 7$
  ($m \ge 3$), $t+1$ always holds a fixed single and $t-1$ is always empty, so the orientation
  is unambiguous. The walker's possible positions are $j \in [m-1, n-m-2]$, since all other
  positions belong to the fixed group or to $t-1$.
- **The final pattern cannot appear early.** It contains a tower. Phase A never creates a
  tower (hand proof in §4.2, plus §3.1). The only tower-creating step is the phase-B move out
  of the block. So the final pattern, and every phase-C configuration, is reachable only
  through the block. My model check confirms that the final pattern is the only reachable
  terminal configuration and that every reachable tower configuration is a phase-C
  configuration.
- **Exploration.** The block's $k$ nodes have been visited, and the walker visits
  $t+m-1, \dots, t-(m+2)$, which is the rest of the ring. Simulated for every $n$ in §3.1, in
  both phase-B directions: all nodes are visited, in $n - 6$ moves for $k = 7$.
- For $k = 5$, see F1.

## 5. The quotient lemma in detail (check (b))

- **The fibres.** $\rho$ (rotation by $m = n/d$) acts freely on the nodes. The $d$ robots of
  a fibre are on $d$ distinct nodes, so a fibre is never a tower.
- **Towers.** A tower of $j$ robots at $u$ in $C'$ lifts to a tower of $j$ robots at *each*
  node of $\pi^{-1}(u)$. It does not become $dj$ robots on one node, and a tower of $d$ robots
  never appears as a single robot. Multiplicities are preserved node by node, with weak or
  strong detection.
- **Views.** The view at $v$ in $C$ is the view at $\pi(v)$ in $C'$ repeated $d$ times. It is
  symmetric exactly when the $C'$-view is. So $A' :=$ "$A$ on the lifted view" is a uniform,
  deterministic protocol with (weak, hence also strong) multiplicity, which [DPT13] covers.
  $A'$ may depend on $m$, which [DPT13] allows.
- **Executions.** Every fair SSYNC computation of $A'$, and in particular the sequential ones
  used by [DPT13], lifts by activating whole fibres. Symmetric views get $\rho$-equivariant
  direction choices. Fairness carries over.
- **Termination and visits.** The lift is terminal exactly when the quotient is, and $v$ is
  visited exactly when $\pi(v)$ is.
- **Conclusion.** So if $A$ solved the $n$-ring from every tower-free start, $A'$ would solve
  the $m$-ring from every towerless start, with $m > k' = k/d$ because $n > k$. That
  contradicts [DPT13] when $k' \le 3$.
- **Degenerate quotient.** $m = 2$ happens only when $k' = 1$ (for example $k = 5$, $n = 10$).
  [DPT13] Theorem 1 covers $k = 1$ for every $n > 1$, and that case is in any case $k \mid n$
  [FIPS13].
- **The corollary.** It is right that some $d \ge 2$ with $d \mid \gcd(n,k)$ and
  $k/d \le 3$ exists exactly when $\gcd(n,k) \ge k/3$, given $k \ge 4$. The table is right:
  - $k = 4$: $2 \mid n$;
  - $k = 5$: $5 \mid n$;
  - $k = 6$: $2 \mid n$ or $3 \mid n$;
  - $k = 8$: $4 \mid n$;
  - $k = 9$: $3 \mid n$.
- **Scope.** The lift needs simultaneous activations, so the lemma says nothing about FSYNC.
  The report does not claim FSYNC.

## 6. The $70 \mid n$ claims

- $k = 7$ and $k = 10$ divide $n$, so both are impossible [FIPS13].
- $k = 8$: impossible when $4 \mid n$. When $n \equiv 70 \pmod{140}$, $n/2$ is odd and
  $\ge 35 > 7$, and 4 robots explore it under SSYNC ([LPT10] appendix), so Lemma Q gives
  nothing. This is correctly left open.
- $k = 9$: impossible when $3 \mid n$, and R\* works when $3 \nmid n$.
- Hence: 9 when $140 \mid n$ and $3 \nmid n$; 8 or 9 when $n \equiv 70 \pmod{140}$ and
  $3 \nmid n$; when $210 \mid n$, at least 11 if $4 \mid n$ and at least 8 otherwise. All of
  these follow.

## 7. Literature (check (f))

I re-read [DPT13] (RR-6838), [LPT10] (arXiv), [BLMPTT16] (Table 6 and §6.3), [FIPS13]
(Lemma 2.1, Theorem 3.4) and Ilcinkas 2019 (local PDFs). I also searched the web:
- "terminating ring exploration oblivious robots gcd impossibility", in extended mode;
- a search for seven-robot or fewer-than-17-robot algorithms;
- the Devismes et al. grid paper, arXiv 1105.2461.

I found no paper that states Lemma Q in general, the cases $k = 6, 8, 9$, or a proved
algorithm for 7 robots on a general family of $n$. The lifting technique appears in [LPT10]
Lemma 1 and [FIPS13] Lemma 2.1 (F3). Co-primality is asserted without proof in the grid
paper. The report's novelty estimate of about 85% is reasonable, provided F3 is taken into
account.

**Could not access** (as in the report): Lamani's thesis, the D'Angelo–Di Stefano–Navarra
gathering papers, and the TCS 2013 version of [DPT13] (for the numbering of its corollary).

## 8. Summary of corrections requested

1. **F1.** Fix phase C for $k = 5$, or drop the 5-robot claim of §0 and §4.4.
2. **F2.** Cite [DPT13]'s Corollary 2 as RR-6838, or check the TCS numbering.
3. **F3.** Credit [LPT10] Lemma 1 and [FIPS13] Lemma 2.1 as special cases of the lifting.
   Mention the unproved co-primality remark in the grid paper.
4. **F4.** Make precise what [BLMPTT16] checked: the whole FIPS algorithm, under its own
   model, only for $n \le 13$.
5. **F5.** Note that the algorithm is written for a fixed $k$ and that robots know $n$ from
   the view.
6. **F6.** Describe the cross-checks as cross-checks by the same author that share the
   override code. Add the referee's all-phase model check.

Confidence in the main result (the minimum is 7 for $10 \mid n$, $7 \nmid n$): high.
