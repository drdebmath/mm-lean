# Referee report: `proof/ring-probabilistic-time.md`

Referee scripts: `search/ring-prob4/review/` (independent of the authors' code; total CPU
time under 10 seconds). Date: 21 October 2026.

## 0. Verdict

| claim | verdict |
|---|---|
| (1a) The algorithm of RR-6838 has a fair SSYNC trap at holes $(L-1,L,L,L)$, $n=4L+3\ge 11$, contradicting Lemma 7 case 4(c) | **Correct.** Confirmed by hand ($n=11$, $15$) and by an independent simulator ($n=11,15,19,23$). The trap set is exactly the one claimed for every $9\le n\le 40$. |
| (1b) The one-rule repair removes all traps, $9\le n\le 40$, and breaks nothing | **Correct.** No fair trap and no tower for $9\le n\le 40$ (independent check); the hand proof of Section 4.3 covers every $n>8$. |
| (2a) $O(n)$ expected moves (about $67n$) and rounds ($\le 2\,E[\text{moves}]$) against every scheduler | **Correct**, with one arithmetic slip (E1). The constant $67n$ still holds. |
| (2b) Lower bounds $2n-8$ moves (even $n$, start $(0,k,0,k)$), $2n-9$ (odd $n$), $n-5$ FSYNC rounds | **Correct.** The $2n-9$ bound is valid but not tight: the true minimum is $2n-8$ also for odd $n$ (checked for $n\le 30$). |
| (2c) Exact game values for $n\le 60$ | **Reproduced** for $n=9,10,11,12,15,16,20,31,40$ (moves and FSYNC rounds) to all printed digits. |
| (2d) "$\Theta(n)$ rounds from every start and against every SSYNC scheduler" (Section 0, item 2) | **Overstated (E2).** The upper bound holds against every scheduler; the lower bound in rounds holds only for some schedulers (e.g. FSYNC), not for every one. |
| (3) For any $k$ and any algorithm, $n-k$ moves; $\lceil (n-k)/2\rceil$ FSYNC rounds from $k$ consecutive nodes | **Correct.** But two consequences drawn from it in Sections 0 and 4.4 are overstated (E3, E4). |
| Literature | Adequate. No erratum found. The TCS 2013 version is still unread (I could not get it either). Two forward citations should be added (L1). |

**Overall.** The main findings stand: the trap in RR-6838, the repair, and $\Theta(n)$ worst-case
expected time. All corrections below are local rewordings or one-number fixes.

## 1. Transcription (task a)

I re-read RR-6838 (HAL inria-00360305v1, the only arXiv version, 0902.1834v1): Section 2
(model), Algorithms 1–4, Lemmas 6–9 and Theorem 3.
- **Rules.** Algorithm 2 lines 1–3 (3-segment), 6–8 (unique 2-segment), 11–13 (two
  2-segments), 17–18 (4c), 20–22 (4b) and 24–26 (4a), and Algorithms 3 and 4, match the
  report's Section 1. "Longest hole" means the length $l_{\max}$ of a maximal run of free
  nodes. "4-segment" means a maximal run of 4 occupied nodes, which is the whole team.
- **The unique 2-segment rule.** "At the closest distance from the 2-segment" could be read as
  the ring distance rather than the hole length. I checked that the two readings always pick
  the same robot(s).
- **Model.** Atomic cycles (SSYNC). A distributed fair scheduler, with "every robot is
  activated infinitely often". The scheduler is a predicate on computations, so it is
  implicitly adaptive. When a robot's view is symmetric, the adversary chooses the edge. All
  of this is transcribed correctly.
- **Small points the report could add (not errors):**
  - Section 2 of the paper says only that a robot "can perceive whether several robots are
    located on the same node". That is weak multiplicity detection, although $d_i(t)$ is
    written as a count. The report says "strong". This is harmless, because only towers of
    two robots ever occur.
  - The paper adds a constraint before Algorithm 2: "a robot can move through a neighboring
    hole $H$ only if its length is at least 2 or …". The report omits it. It does not affect
    the trap, because every move in the trap is into a hole of length $L\ge 2$.
  - Lemma 7, case 4(c), cites "Line 26" for the 4(c) rule. It should cite Line 18. This is a
    typo in the source.

## 2. The trap (task b)

**By hand, $n=11$ ($L=2$).**
- **Start.** Robots $r_0..r_3$ at nodes $0,2,5,8$. The holes are $\{1\}$, $\{3,4\}$,
  $\{6,7\}$ and $\{9,10\}$, of lengths $(1,2,2,2)$, so $l_{\max}=2$.
- **Line 17 applies.** Each robot neighbours a 2-hole: $r_0$ neighbours $\{9,10\}$, $r_1$
  neighbours $\{3,4\}$, and $r_2$ and $r_3$ neighbour two each. The configuration is
  symmetric, with its axis through node 1 and the middle of $\{6,7\}$.
- **One move.** Activate $r_0$ alone. Its only neighbouring $l_{\max}$-hole is $\{9,10\}$, so
  no tie-breaking and no adversarial edge choice is involved. If its coin wins, it moves to
  node 10. The holes become $\{0,1\}$, $\{3,4\}$, $\{6,7\}$ and $\{9\}$: again $(2,2,2,1)$,
  rotated. The short hole is now between $r_3$ (node 8) and $r_0$ (node 10).
- **Next.** Activate $r_3$, which moves to 7, and so on, in the cycle $r_0,r_3,r_2,r_1,\dots$.

The same works for $n=15$: nodes $0,3,7,11$, holes $(2,3,3,3)$.
- **Atomic SSYNC is respected.** Exactly one robot is activated per instant.
- **The schedule is fair with probability 1.** Each robot is activated about a quarter of the
  time.
- **The paper's rules do not prevent it.** Reading "the configuration is symmetric" as an
  extra precondition of Line 17 changes nothing, because $(L-1,L,L,L)$ is symmetric.

**A pitfall worth stating in the report.** After a move, the robot that just moved again
neighbours the short hole, on its other side. If the scheduler re-activated that robot, the
configuration would oscillate, and only one robot would ever be activated, which is unfair.
The report's rule ("the robot at the *left* end of the short hole", with a fixed global
orientation) avoids this correctly, and so does `trap_sim.py`. One sentence noting this would
help readers who re-implement the trap.

**Independent simulator.** `review/indep.py` works on node occupancy with labelled robots
and is written from the paper's text. It does not use gap vectors and shares no code with
`phase1.py`.
- **`review/replay.py`.** 40 000 activations for each of $n=11,15,19,23$. After every instant
  it asserts that the configuration is still Phase I in case 4(c), that the hole multiset is
  still $\{L-1,L,L,L\}$, and that there is no tower. Activations per robot are about 10 000
  each (`review/replay.txt`). **Trap confirmed.**
- **`review/traps.py`.** This is an exhaustive search for fair end components in the game
  graph, outside the 4-segment. An end component counts as fair when every robot is activated
  in some action or is disabled in some state.
  - Original algorithm, $9\le n\le 40$: exactly one fair end component when $n\equiv 3\pmod 4$,
    with hole multiset $\{L-1,L,L,L\}$, and none for the other $n$.
  - Repaired algorithm: none for any $n$ in $9..40$.

  The output is in `review/traps_9_23.txt` and `review/traps_24_40.txt`. This confirms the
  report's statement that the only states the scheduler can keep forever are the rotations
  and reflections of $(L-1,L,L,L)$. That statement was only checked indirectly in the
  report, through min-reach probabilities.

## 3. The repair (task c)

**Hand check.** Take the configuration $(L,L,L,h)$ with $h<L$. The repair lets only $r_1$ and
$r_2$ try; these are the robots that neighbour two maximal holes, and they are mirror images.
- **Exactly one moves.** Either of its holes becomes $L-1$ and the other grows to $L+1$, which
  is now the unique maximum: case 4a. This holds for both edge choices.
- **Both move.** The outcomes are 4a, or $(L+1,L-2,L+1,h)$, which is 4c with two opposite
  maxima, or (when $L=2$) class B.
- **No tower.** The two robots move from both ends into a common hole of length $L\ge 2$, so
  they land on different nodes.

**Simulator check.** The independent simulator asserts tower-freeness for every transition up
to $n=40$.

**Implementability.** The repaired condition can be computed from the view, because it uses
only hole lengths. The robots it selects have asymmetric views, so a deterministic choice of
edge would also do. Letting the adversary choose is more general.

**Verdict.** The repair breaks nothing.

## 4. The $\Theta(n)$ proof (task d)

**(i) The deterministic classes.** I checked each transition claim against Algorithm 2.
- **4a.** The unique maximum grows by 1 per move, and the shrinking holes are not adjacent.
- **4b.** If one robot moves, there is a new unique maximum (4a). If both move, the
  configuration is still 4b. The two holes next to the fourth robot are the ones that shrink.
- **B.** The hole between the two isolated robots only grows, so B never reaches C.
- **A.** The shorter hole shrinks.

The order 4b → 4a → B → A has no cycles, so the per-class bounds add up to $3.5(n-4)$.
Correct.

**(ii) Attempts.**
- **The good-attempt probability.** $P(\text{exactly one}\mid\ge 1)=s/(2^s-1)$, with minimum
  $4/15$ at $s=4$. Correct.
- **Good attempts.** In C a good attempt gives B. In 4c it gives 4a or 4b. I verified this for
  $m=2$ (opposite maxima), $m=3$ (repaired), and $m=4$.
- **After a good attempt in 4c,** no state of 4c is reached before the next attempt in C.
- **The stopping rule is sound.** The stopping time "two consecutive good attempts" is
  monotone in the success sequence: turning a failure into a success can only make it earlier.
  The coupling with i.i.d. Bernoulli($4/15$) trials is therefore valid against an adaptive
  scheduler. This step is not spelled out in the report, and should be.

**E1 (arithmetic).** $1/p+1/p^2 = 15/4+225/16 = 285/16 = 17.8125$, which is **not** $< 17.8$.
- **Fix.** Write $\le 17.82$ and use $18.82$ in Theorem 4.3(1).
- **The conclusion survives.** $18.8125\,(3.5(n-4)+4)+2+(n-5)=66.84n-191<67n$, and hence
  $E[\text{rounds}]\le 134n$.

**(iii) Phase II.** The expected number of moves $E$ satisfies $E=\tfrac23\cdot 1+\tfrac13(2+E)$,
so $E=2$. Correct.

**(v) Rounds.** I checked the step "each round contains a move with probability $\ge 1/2$"
against an adversarial scheduler.
- Before the first instant of the round at which a robot that is enabled in the current
  configuration is activated, every activated robot is disabled, so the configuration is
  still $\gamma$.
- The robot $R$ that is enabled in $\gamma$ must be activated within the round, so that
  instant exists.
- At that instant the coins are fresh, so a move happens with probability at least 1/2.
- The sum $E[R]\le 2E[\#\text{rounds with a move}]\le 2E[\text{moves}]$ is fine.

**Numbers.** `review/values.py` (independent model, value iteration) reproduces the report's
table.

| $n$ | Phase I worst moves | total moves | FSYNC rounds (total) |
|---|---|---|---|
| 11 | 11.00 | 19.00 | 16.5 |
| 12 | 13.33 | 22.33 | 17.61 |
| 15 | 16.50 | 28.50 | 24.75 |
| 16 | 17.81 | 30.81 | 25.5 |
| 20 | 21.87 | 38.87 | 33.5 |
| 31 | 32.98 | 60.98 | 56.5 |
| 40 | 42.00 | 79.00 | 73.5 |

The worst starts agree up to rotation. The original algorithm gives the same values for
$n=12$ and $16$, and 21.877 instead of 21.874 for $n=20$ (`review/values_*.txt`).

## 5. Lower bounds (task e)

**Moves.** The displacement argument of 4.3(vi) is correct. I redid both cases. For odd $n$,
the case "long hole at $g_3$" gives $2k=n-5$, which yields $2n-9$.

`review/minpath.py` runs a shortest path over *all* executions (scheduler and coins) of the
repaired algorithm. The minimum number of Phase I moves is exactly $n-4$ from $(0,k,0,k)$ and
$n-4$ from $(0,k,0,k+1)$, for $10\le n\le 30$. So:
- the even bound is tight;
- the odd bound can be improved to $2n-8$, but only numerically, since the hand argument gives
  $2n-9$.

**Rounds.** The bound of $n-5$ rounds under FSYNC is correct, but weak. The FSYNC values are
about $2n-6.5$.

**E2 (overstatement).** Section 0, item 2, says the expected moves *and rounds* are
$\Theta(n)$ "from every start and against every SSYNC scheduler".
- **For moves** this holds: every execution makes at least $n-5$ moves, in Phase III alone.
- **For rounds** the lower half fails. Take the towerless start "4-segment". A sequential
  scheduler activates the two inner robots until the arrow forms, then the tail $n-5$ times,
  then the remaining robots once each. The whole execution fits in $O(1)$ rounds in
  expectation.
- **Fix.** Say "$O(n)$ moves and rounds against every scheduler; $\Omega(n)$ moves in every
  execution; $\Omega(n)$ rounds under FSYNC, hence a worst case of $\Theta(n)$ rounds".
  Theorem 4.3's "Hence … $\Theta(n)$ rounds" should also be read as a worst case over
  schedulers, and should say so.

## 6. The $k$-robot proposition (task f)

**The proposition is correct.**
- There are $n-k$ unvisited nodes, and each move visits at most one.
- The farthest free node from a block of $k$ robots is at distance
  $\lfloor (n-k+1)/2\rfloor=\lceil (n-k)/2\rceil$.
- Under FSYNC one instant is one round, and each robot moves at most one edge per instant.

**E3.** Section 4.4 says "the time is $\Theta(n)$ moves for every $k\le n/2$". Only the
$\Omega(n)$ half is proved.
- No $O(n)$ algorithm is given or cited for general $k\ge 5$.
- Deterministic algorithms need $\gcd(n,k)=1$, and probabilistic ones are known only for
  $k=4$.
- **Fix.** Write $\Omega(n)$, or "$\Theta(n)$ whenever some $O(n)$-move algorithm exists for
  that $k$".

**E4.** Section 0, item 3, says that with $k\le n/2$ more robots save "nothing in moves beyond
the additive $k$", and Section 4.4 says the same.
- This compares two *lower bounds* ($n-4$ and $n-k$). It does not compare achieved values.
- The 4-robot algorithm of [DPT] uses about $2n$ moves in the worst case. A $k$-robot
  algorithm could in principle use about $n$, a factor of 2.
- Whether 4 robots can reach $n+O(1)$ is the report's own open question 2.
- **Fix.** Say "compared with the $n-4$ lower bound for 4 robots, at most an additive $k-4$;
  compared with [DPT]'s about $2n$, at most a factor of about 2".

## 7. Literature (task g)

- **Versions.** arXiv 0902.1834 has only v1 (11 February 2009), the same text as RR-6838.
- **Full texts.** The HAL record of the TCS version (hal-00930045) still has no file, and the
  publisher's text is paywalled. I could not read it, so whether the journal version fixed
  rule 4(c) remains open, as the report says.
- **Erratum.** Web searches for an erratum or counterexample found nothing.
- **L1 (add to the table).** Two forward citations are missing from the table.
  - Devismes, Lamani, Petit, Tixeuil, "Optimal torus exploration by oblivious robots",
    *Computing* 101(9), 2019. It gives a 4-robot probabilistic SSYNC algorithm for tori
    $\ell\times L$ with $7\le\ell\le L$, and no time bound. It is worth checking whether it
    reuses a 4(c)-type rule. I could not access the full text.
  - Devismes et al., grid exploration (*Comput. J.* 2021, and `Devismes2012Grid.pdf`). It
    restates the ring result as "four robots are necessary and sufficient … any ring of size
    at least 4 in ATOM [6,5]". This suggests that the journal version, together with the WRAS
    2010 paper, covers $n\ge 5$. The report's statement "the algorithm is for $n>8$" is
    correct for RR-6838.

  Neither paper analyses time or mentions the trap.
- **Verdict.** I agree with the report: no published time bound and no published report of
  the trap. My confidence is medium-high, limited by the unread TCS text.

## 8. Required changes (summary)

1. **E1.** Change $17.8$ to $17.82$ and $18.8$ to $18.82$ in 4.3(ii) and Theorem 4.3(1). The
   bound $67n$ is unchanged.
2. **E2.** Reword Section 0, item 2, and the "Hence" sentence of Theorem 4.3: the round lower
   bound is a worst case over schedulers, not a bound for every scheduler.
3. **E3, E4.** In Section 0, item 3, and Section 4.4, replace "$\Theta(n)$ for every $k$" by
   $\Omega(n)$, and correct the comparison of moves as described above.
4. **Optional.**
   - State the coupling (the monotonicity of "two consecutive goods") in 4.3(ii).
   - Note that the trap scheduler must not re-activate the robot that just moved.
   - Note that the odd-$n$ lower bound is $2n-8$ numerically.
   - Add L1 to the literature table.

## 9. Referee's files

- `search/ring-prob4/review/indep.py` — the independent model, written on node occupancy from
  the paper's text.
- `review/traps.py` with `traps_9_23.txt` and `traps_24_40.txt` — the fair end components.
- `review/replay.py` with `replay.txt` — the labelled replay of the trap.
- `review/values.py` with `values_fixed.txt` and `values_orig.txt` — the game values.
- `review/minpath.py` with `minpath.txt` — the shortest executions from $(0,k,0,k)$ and
  $(0,k,0,k+1)$.
