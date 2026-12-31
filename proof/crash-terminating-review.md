# Referee report on `proof/crash-terminating.md`

Reviewed: Theorem A ($f+2$ robots cannot do crash-tolerant terminating exploration) and Theorem B
($f+3$ robots with one colour cannot, FSYNC, $\varphi = 1$). I also checked the caveat about the
"easy" upper bound with Algorithm 1 of [Ooshita2024Crash].

Sources read with `pdftotext`:
- `Ooshita2022Ring.pdf`: §2 (model, Definition 2), Theorem 8 and its proof, Algorithms 1–2.
- `Ooshita2024Crash.pdf`: §2 (crash model), Theorem 2, Algorithm 1 and §3.2.

## Verdicts

| Item | Verdict |
|---|---|
| Theorem A (fixed initial pattern, any $c$, any $\varphi$, FSYNC/SSYNC/ASYNC) | **VERIFIED** |
| Remark A.3 ($n$-dependent initial configurations, finitely many colours) | **FIXABLE**: wording only (see A-6) |
| Corollary "robot complexity is exactly $f+3$" | **Overstated**: the lower bound is proved; the matching upper bound is only the authors' claim |
| Theorem B | **VERIFIED** (two harmless inaccuracies, see B-4) |
| Caveat: the naive landmark + Algorithm 1 construction can stop early | **CONFIRMED** by simulation |

**Overall:** both theorems are correct as stated in the model of the report: a fixed initial
pattern $P$, the algorithm must work for all $n \ge n_0$, robots do not know $n$, and there is no
chirality. I found no gap that affects either statement. The fixes are editorial.

## Model check

- **Crash timing.** [Ooshita2024Crash] §2: "A robot can crash between two consecutive phases in
  all of the FSYNC, SSYNC, and ASYNC models"; a crashed robot keeps its node and colour and looks
  like a correct robot of that colour.
  - A crash at instant $T \ge 1$ falls between the Move of round $T-1$ and the Look of round $T$,
    so it is allowed.
  - If $T = 0$, this is an initial crash. The authors use initial crashes themselves (Theorem 2:
    "Assume that initially $f$ robots crash"). A crash just after the Look of round 0 has the same
    effect anyway.
- **Termination.** [Ooshita2022Ring] Def. 2 asks that every node is visited and that there is a
  suffix in which no robot is enabled. The report's version ("no correct robot moves or changes
  colour") is weaker. The proof works under either version:
  - termination is used only in fault-free executions (Step 2), where both versions imply a
    frozen configuration;
  - faulty executions fail because a node is never visited.
- **Initial configuration.** Both papers fix a specific pattern, and Theorem 8's proof runs the same
  pattern on rings of sizes $n_1$ and $n_2$. So the fixed-pattern reading is the authors' own.
- **SSYNC/ASYNC transfer.** An FSYNC execution is a legal, fair SSYNC execution (activate everyone)
  and a legal ASYNC execution (all robots Look, then all Compute, then all Move). Crashes between
  phases are legal in all three. So an algorithm correct under SSYNC/ASYNC must survive the FSYNC
  executions built in the proof. Outdated views (question 3) therefore never arise: the proof only
  constructs FSYNC executions.

## Theorem A: step-by-step check

**A-1. Step 1, Fact 1 (ring = line mod $N$).**
- If two line positions differ by $d \le N - \varphi - 2$, their ring distance is
  $\min(d, N-d) \ge \min(d, \varphi+2)$.
- So no robot sees "around the ring". A ring node within $\varphi$ of a robot can be the image of
  only one line node within $\varphi$.
- Hence views coincide, symmetric views coincide, and the fixed tie-break "left" maps consistently.

Correct. The condition is applied at every Look instant up to $T$. There the diameter is at most
$L + 2T \le N_0 - \varphi - 2$; I checked this with $N_0 = L + 2T + 2g + 2\varphi$.

**A-2. Step 2 (unbounded diameter).** Correct, and it answers question 1. If the diameter of
$E_\infty$ stays $\le D$:
- If $E_\infty$ freezes at some time $T'$, all visits lie in $[-T', L+T']$, and large rings have
  an unvisited node.
- If it never freezes, the ring execution equals $E_\infty$ mod $N$ forever, because only the
  diameter matters for Fact 1. Then the fault-free ring execution never terminates. This covers
  the important case of a bounded-diameter group that **walks** forever: it laps the ring and
  cannot notice.

So the diameter is unbounded, and $E_\infty$ never freezes. "What if the robots stop before the gap
appears?" They cannot:
- before $T$, the ring execution equals $E_\infty$, which has a robot that is active later;
- stopping in $E_\infty$ would bound the diameter.

The reduction does not need robots to know $n$. It uses exactly the fact that they don't: the same
pattern and algorithm run on the line and on every large ring.

**A-3. Step 3 ($T$, gap).**
- $T$ is defined from $E_\infty$ alone, so it depends only on $(\mathcal A, P)$, not on $N$.
- At time $T$ there are $\le k-1$ gaps summing to more than $(g-1)(k-1)$, so some gap is $\ge g$.
- The back arc has $\ge N - (L+2T) - 1 \ge 2g + 2\varphi - 1$ empty nodes.

Correct.

**A-4. Lemma C (question 3).** Correct, for any $\varphi$, any colours, lights included.
- The only property used: a robot at distance $\ge \varphi+1$ from every other robot is alone in
  its view, and the view is then symmetric whatever its own colour. The own colour appears in both
  the forward and the backward view, so a colour change cannot break symmetry.
- **Asymmetric views near crashed robots.** With crashed robots on one side only, the robot may
  step outward whenever $\delta \le \varphi$. That raises $\delta$ to at most $\varphi+1$. There it
  is isolated, and the adversary sends any move back inward.
- So "pushed outward and never brought back" is harmless. The bound is
  $\delta \le \max(\delta(p), \varphi+1)$, and nothing needs to bring the robot back.
- Inside $[\min K, \max K]$ the adversary may choose freely. The robot stays inside $H$ widened
  by $\varphi+1$.
- When $\mathcal L$ has internal gaps $\ge g$, $a$ may wander through them, but they lie inside
  $\mathrm{hull}(\mathcal L)$, so this is harmless.
- The confinement region depends only on the time-$T$ configuration, so it is independent of $n$.
- A random test (3000 random deterministic algorithms, $\varphi \in \{1,2,3\}$, $c \le 3$, random
  crashed sets, 400 rounds each) found 0 violations of $\delta \le \max(\delta_0, \varphi+1)$:
  `scratchpad/chk/lemmaC_random.py`, in this session's temp directory and not kept in the project.

**A-5. Separation and joint induction.**
- On the $J$ side, $R_a$ ends at $x+\varphi+1$ and $R_b$ starts at $y-\varphi-1$. Their distance
  is $\ge y - x - 2\varphi - 2 \ge \varphi + 1$. The back arc gives more room.
- Every ring path between $R_a$ and $R_b$ crosses $J$ or $W$.
- So $a$ and $b$ never see each other, nor each other's crashed robots, and Lemma C's hypothesis
  holds at every round.

**A-6. Step 6.** At most $L + 2T + 2\varphi + 3 < N_0 \le N$ nodes are ever visited. Correct.

**A-7. Remark A.3.** The idea is right, but the text should say which crashed robots Lemma C uses.
- **Fix.** Apply Lemma C to each kept robot with $K$ = the crashed robots of **its own cluster**,
  not of the whole "side".
  - Other clusters are $\ge g$ away, so they lie at distance $\ge 2\varphi+2 > \varphi$ from the
    region.
  - The two regions are $\ge \varphi+1$ apart.
  - Each region has $O(k\varphi)$ nodes; the text's $O(k^2\varphi)$ is harmless but loose.
- Taking a whole side's hull would also work if the sides are chosen as two arcs separated by two
  gaps $\ge g$. "One robot in each of two clusters" does not specify this.
- **Single-cluster case.** There are finitely many patterns (positions, multiplicities, finitely
  many colours). The pigeonhole step and Steps 1–6 along the subsequence are fine. They give
  failure on infinitely many $n$, which suffices.
- **The finite-colour restriction is necessary, not a gap.** With infinitely many colours and an
  $n$-dependent initial colouring, the colours can encode $n$. For example, two robots in a G–W
  pair carry a counter initialised to $n$ and stop at 0. That terminates for $f = 0$. So "any
  number of colours" in Theorem A depends on the fixed-pattern model, as stated.

**A-8. Chirality and multiplicity (question 6).**
- **Chirality.** Lemma C, the adversary's direction choice for isolated robots, is exactly where
  the absence of chirality is used. With chirality, a lone robot walks; for example, 2 robots
  terminate with $f = 0$ using one landmark. Remark A.1 states this correctly.
- **Multiplicity and indistinguishability.** Neither is used: views are identical on the line and
  the ring whatever the detection model, and Lemma C needs only isolation.

**A-9. Corollary.**
- "$f+3$ is necessary for every $f$, any $c$, any $\varphi$" is proved.
- "Exactly $f+3$" is not proved. It relies on the authors' unproved "easy" claim, and the report
  itself shows that the naive instantiation fails (see below).
- **Suggested wording:** "$f+3$ robots are necessary; [Ooshita2024Crash] claim that $f+3$ suffice
  (unverified; see §2)." §6 already says "assuming the claimed upper bound"; the Corollary should
  match.

## Theorem B: check

**B-1. Set-up.**
- $k = f+3 \ge 3$ and both sides are non-empty, so one side has $\ge 2$ robots.
- Keeping $a$, $b$, $c$ and crashing $f$ robots is a legal adversary.
- $g = 12$; $a$'s region extends $\varphi+1 = 2$ nodes into $J$ and into $W$.
- $|J'| \ge (12 - 1) - 2 = 9$, and $|W'| \ge 9$ because $W$ has $\ge 25$ nodes at $N \ge N_0$.

Correct.

**B-2. Lemma D, and soundness of `depth_sides.py` (question 5).** I re-ran it (0.03 s), with output
"worst over all tables: 4", and read it. The abstraction projects each robot to (side, depth), and
every robot outside $I$ to $(0,0)$. Every concrete step is matched by an abstract step:
- **Outside $I$:** may stay out or enter at depth 1 at **either** end. This over-approximates
  reality, which needs many steps to reach the far end.
- **Depth 1:** any one-step move ($0$, $1$ or $2$ on the same side). This is an over-approximation:
  such a robot can see $a$, crashed robots, anything.
- **Depth $\ge 2$:** the robot's closed neighbourhood lies in $I$ and contains no robot other than
  the other correct one. So its view is one of `1·0·0`, `2·0·0`, `1·0·1`, and the table plus the
  "shallower" tie-break determine the move.
- **Visibility:** the code sees the other robot iff it is on the same side within depth 1. This is
  exact as long as all depths stay $\le 4$ and $|I| \ge 9$:
  - two robots at depths $x, y \le 4$ on opposite sides are $|I| + 1 - x - y \ge 2$ apart, so they
    are invisible to each other;
  - (side, depth) coordinates stay consistent because the middle of $I$ has depth $\ge 5$.
- **Soundness argument:** by induction, the concrete state stays inside the computed reachable set,
  in which every depth is $\le 4$. That is exactly the condition under which the matching above is
  valid. The cap $K = 12$ is never reached.
- **Independent re-check.** I wrote an explicit-position model with no side/depth abstraction:
  arcs of 9, 10, 11 and 13 nodes, a free outside, arbitrary moves at depth 1, and real views at
  depth $\ge 2$ (`scratchpad/chk/lemmaD_concrete.py`, temp directory). For all 12 tables the
  deepest reachable depth is **4** on every arc length. This agrees with `depth_sides.py` and with
  the hand proof in `crash-colours.md`.
- **Two robots in different arcs** (for example $b$ in $J'$, $c$ in $W'$) are covered: in each arc,
  the robot in the other arc is "outside", and the free re-entry over-approximates it.
- **Global adversary rule.** The arcs $J'$, $W'$ (and any internal arcs) are pairwise disjoint and
  disjoint from $R_a$, so the rule is consistent.

**B-3. Joint invariant.**
- $b$ and $c$ start in $\mathrm{hull}(\mathcal R)$ and can leave it only through $J'$ or $W'$, from
  their $\mathcal R$-ends. They never reach the middle of either arc, so they stay within 4 of
  $\mathrm{hull}(\mathcal R)$.
- $a$ stays at $\le x+2$, and $b, c$ at $\ge y-4$. The distance is $\ge y - x - 6 \ge 6 > 1$, and
  the $W$ side is similar.
- So Lemma C's hypothesis for $a$ holds by induction, and all visits after $T$ lie within $O(1)$
  of the time-$T$ span.

Correct.

**B-4. Harmless inaccuracies.**
- **(i)** Applying Lemma D also to "empty arcs of $\ge 9$ nodes inside $\mathcal R$'s span" is
  unnecessary, because confinement uses only $J'$ and $W'$. It is harmless, since the arcs are
  disjoint.
- **(ii)** The bound "$\ge 12 - 4 - 2 - 1 \ge 2$" understates the true separation ($\ge 6$) but
  is valid.
- **Multiplicity.** The tower view `2·0·0` is the only use. With weak or no multiplicity detection,
  the table space shrinks (`2·0·0` becomes `1·0·0`), so the result still holds. Chirality is used
  through the tie-break rule, as in Theorem A.

## The "easy" upper bound and Algorithm 1 (claim in §2)

**Confirmed.** I simulated Algorithm 1 of [Ooshita2024Crash] with $f = 1$ (F0 and S1 on node 1, B0
on node 0), under FSYNC (`scratchpad/chk/alg1_reversal.py`):
- **Rounds 1–3:** the group walks in the $+$ direction.
- **Crash B0 at node 3.**
  - Rule F1: F0 and S1 step to node 5, leaving B0 at distance 2.
  - F0's view is then symmetric. Rule F2 makes it B1, and the adversary sends it to node 6; Rule
    S3 turns S1 into F1 at node 5.
  - From then on, B1 is on the $+$ side of F1, and the group walks in the $-$ direction
    (positions 4, 3, 2, 1, 0, $-1$, …), passing the crashed B0.

So, with a landmark behind the start, the group comes back to it F-first, that is "from the
opposite direction", after visiting only about a dozen nodes. A rule that stops at the landmark
when approaching it "from the opposite direction" therefore stops early. This refutes the naive
instantiation, not the authors' claim itself. The report presents it that way, correctly. The
suggested fix (a "passed since last reversal" bit) is plausible but unverified, as the report says.

## Minor editorial points

1. §1 says termination is "(Ooshita–Tixeuil: 'no robot is enabled')". Their definition is
   slightly stronger than "no robot moves or changes colour". Say that the proof works under both.
2. Remark A.3: specify $K$ per cluster, and give the bound as $O(k\varphi)$ (A-7).
3. The Corollary's "exactly $f+3$" should be conditional (A-9).
4. Step 6 could add one sentence: crashed robots never move, so they add no visits after $T$.

## Summary

- **Theorem A: VERIFIED.**
  - Step 1's line reduction is valid because robots do not know $n$ and the pattern is fixed.
  - The bounded-diameter case covers both stopping early and walking forever.
  - $T$ depends only on $(\mathcal A, P)$, and the crash at $T$ is legal.
  - Lemma C holds for any $\varphi$, with lights and asymmetric one-sided views.
  - SSYNC/ASYNC follow because FSYNC executions are legal for them.
- **Remark A.3: FIXABLE**, wording only.
- **The Corollary's "exactly $f+3$" is overstated:** the upper bound is the authors' unproved claim.
- **Theorem B: VERIFIED.** `depth_sides.py` is a sound over-approximation, and an independent
  concrete-position check reproduces "deepest depth 4" on arcs of 9 to 13 nodes.
- **The Algorithm 1 reversal caveat is CONFIRMED** by simulation.
