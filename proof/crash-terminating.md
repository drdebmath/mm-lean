# Crash-tolerant terminating ring exploration: the extra robot is necessary

**Question** (conclusion of [Ooshita2024Crash], OPODIS 2024):

> "What is the minimum number of robots and colors to achieve terminating exploration? It is easy
> to observe that one additional robot with one additional color is sufficient ... The question is
> whether such an additional robot and/or an additional color is necessary for any f?"

**Answer in short.**
- **The additional robot is necessary, for every $f \ge 0$.** With $f+2$ robots, terminating
  exploration with up to $f$ crashes is impossible on all large rings. This holds for any number
  of colours, any visibility $\varphi$, and any scheduler (Theorem A). The proof is short; it
  extends the two-robot argument of Ooshita–Tixeuil (Theorem 8), which is the case $f = 0$.
- **The additional colour is not necessary for $f = 0$.** Three robots with two colours terminate
  [Ooshita2022Ring, Alg. 2], which is the same number of colours as the two-robot perpetual
  algorithm.
- **At least two colours are needed with $f+3$ robots, for every $f$** ($\varphi = 1$, FSYNC;
  Theorem B). Equivalently, oblivious robots need at least $f+4$ robots.
- **Open for $f \ge 1$:** whether $f+3$ robots can terminate with as few colours as $f+2$ robots
  need for perpetual exploration. Neither number is known: both lie in $[2, \approx 3f+3]$.

## 1. Model

- **Ring and robots.** An anonymous, unoriented ring of $n$ nodes (no chirality). $k$ identical
  robots with lights of $c$ colours, executing Look–Compute–Move. Visibility is $\varphi$; we focus
  on $\varphi = 1$, and Theorem A holds for every $\varphi$. Strong multiplicity detection is
  allowed, since it only helps the algorithm.
- **Initial configuration.** The algorithm chooses the initial positions and colours. As in
  [Ooshita2022Ring, Ooshita2024Crash], this is a fixed finite pattern $P$ (span $L$, the rest of
  the ring empty), and the algorithm must work on every ring with $n \ge n_0$ nodes. Robots do not
  know $n$. Remark A.3 removes the "fixed pattern" assumption.
- **Crashes.** At most $f$ robots crash, at any time. A crashed robot never moves or changes
  colour again, stays visible, and looks like a correct robot of the same colour.
- **Terminating exploration.** Every node is visited, and from some time on no correct robot
  moves or changes colour. (Ooshita–Tixeuil: "no robot is enabled".) Our impossibility proofs use
  termination only in **fault-free** executions. In faulty executions they show that some node is
  never visited. So the results do not depend on how termination is defined for crashed robots.
- **Adversary.** The scheduler resolves symmetric views: a robot whose two views coincide and
  that decides to move goes in a direction chosen by the adversary. FSYNC is the main setting. An
  FSYNC execution is also a legal SSYNC and ASYNC execution, so the impossibilities transfer to
  those schedulers.

## 2. What was known

| Setting (FSYNC, $\varphi=1$ unless noted) | Necessary | Sufficient | Source |
|---|---|---|---|
| Fault-free perpetual | 2 robots (any $c$); with 2 robots, $c \ge 2$ | 2 robots, 2 colours | [Ooshita2022Ring] Thm 3, Lemma 6 |
| Fault-free terminating | 3 robots (any $c$): 2 robots cannot (Thm 8) | 3 robots, 2 colours (Alg. 2, Thm 9) | [Ooshita2022Ring] |
| Fault-free terminating, $c = 1$ | 5 robots | 5 robots | [Datta et al., ring, $\varphi=1$] |
| Perpetual, $\le f$ crashes, any $\varphi$ | $f+2$ robots (any $c$) | $f+2$ robots, $3f+2$ colours | [Ooshita2024Crash] Thm 2, Alg. 1 |
| Perpetual, $\le f$ crashes, fewer colours | — | $(6f+3, 1)$, $(4f+2, 2)$, $(2f+2, O(\log f))$ | [Ooshita2025Colors] |
| Perpetual, $f+2$ robots | $c \ge 2$; equivalently $c=1$ needs $f+3$ robots | — | ours, `proof/crash-colours.md` |
| Terminating, $\le f$ crashes | $f+2$ (trivially, from perpetual) | claimed $f+3$ robots, $3f+3$ colours | [Ooshita2024Crash] §5, "easy" |
| Perpetual, SSYNC/ASYNC, $\le f$ crashes | $3f+3$ ($\varphi=1$), $2f+2$ ($\varphi\ge2$) | same, $2f+2$ colours | [Ooshita2024Crash] |

**The claimed upper bound** (landmark plus perpetual group). One extra robot with a fresh colour
stays as a landmark. The other $f+2$ robots run Algorithm 1 from next to it, and stop when they
come back to the landmark "from the opposite direction". The authors give no proof.

**A caveat we found.** In Algorithm 1 the walking direction is **not** preserved under crashes:
1. If the backward robot $B_m$ crashes, the forward robot $F_m$ and the spares step away from it
   (Rule F1), so $B_m$ is left at distance 2.
2. $F_m$'s view is then symmetric, and Rule F2 moves the new backward robot $B_{m+1}$ in a
   direction the adversary chooses.
3. The adversary can therefore reverse the walk, and the group returns to the landmark from the
   side it started on.

With a single-robot landmark, the side of approach cannot be seen, so the naive rule stops early.
A fix looks plausible at a constant-factor cost in colours: for example, a group bit "the landmark
has been passed since the last reversal", so that the group stops only at the second landmark
meeting after its last reversal. We have **not** written or verified such an algorithm. So
"$f+3$ robots suffice" rests on the authors' claim plus this unverified fix, with
$\approx 3f+3$ to $O(f)$ colours.

## 3. Literature check (October 2026)

**Method.**
- Forward citations of [Ooshita2022Ring] (Inf. Comput. 2022 and SSS 2018 versions), of
  [Ooshita2024Crash] and of [Ooshita2025Colors] in OpenAlex.
- All of F. Ooshita's 2024–2026 works in OpenAlex.
- arXiv API searches ("myopic AND crash", "terminating AND exploration AND robots"), plus OpenAlex
  keyword searches ("terminating exploration crash", "crash-tolerant exploration robots ring",
  "stand-up indulgent exploration", "fault-tolerant exploration luminous robots").
- Web searches in extended mode.
- The open-problem sections of [Ooshita2024Crash] and [Ooshita2025Colors].

| Paper | Model | Result | Answers or implies the question? | Why |
|---|---|---|---|---|
| Ooshita–Tixeuil, SSS 2018 / Inf. Comput. 2022 [Ooshita2022Ring] | ring, $\varphi=1$, lights, fault-free | FSYNC: 2 perpetual, 3 terminating (Thm 8: 2 robots cannot terminate, any $c$); ASYNC: 3 / 4 | Only $f=0$ | Theorem A is its generalisation; Thm 8's proof does not handle visible crashed robots or the choice of which robots crash |
| Ooshita et al., OPODIS 2024 [Ooshita2024Crash] | ring, crashes, perpetual | FSYNC $f+2$ tight; SSYNC/ASYNC $3f+3$ / $2f+2$ | No: poses the question | Terminating case only conjectured, in §5 |
| Ooshita et al., CANDAR-W 2025 [Ooshita2025Colors] | ring, FSYNC, crashes, perpetual | $(6f+3,1)$, $(4f+2,2)$, $(2f+2,O(\log f))$ | No | Perpetual only; its open problems (robots/colours trade-off, weak multiplicity) do not mention termination |
| Nagahama, Ooshita, Inoue, Inf. Comput. 2023 | ring, $\varphi \ge 2$, fault-free | 2 perpetual, 3 terminating | No | No faults |
| Datta, Lamani, Larmore, Petit (ring, $\varphi \le 3$) | oblivious, fault-free | FSYNC $\varphi=1$: 5 robots terminate; SSYNC/ASYNC impossible | No | No faults; consistent with Theorem B at $f=0$ |
| Bramas, Kakugawa, Kamei, Lamani, Ooshita, Shibata, Tixeuil, AINA 2024; SIROCCO 2025; Bramas, Kamei, Lamani, Tixeuil, SSS 2023 / TCS 2024 / SIROCCO 2024 | stand-up indulgent **gathering**, lines/rings | gathering despite one crash | No | Different task |
| Shibata, Kamei, Ooshita, Kakugawa, SIROCCO 2026 | uniform deployment, myopic luminous, rings | deployment | No (from title and venue; abstract not accessible) | Different task, no crash indication |
| Sadhu, Mukhopadhyaya, SN Comput. Sci. 2025 | target search / exploration, myopic, ring | — | Probably no (abstract not accessible) | Cites [Ooshita2022Ring]; no crash keyword found |
| Sharma, Goswami, Sau, ICDCN 2025 | computational power of discrete robot models | model comparison | No | Different question |
| Crash-tolerant exploration of trees by energy-sharing agents (2024/25) | agents with memory, trees | exploration with crashes | No | Different model (agents, energy, trees) |
| Other forward citations (grid/torus exploration; MIS, filling, gathering on rings) | fault-free | — | No | No crashes, or not rings |

**What we could not access.**
- DBLP is behind a bot check (Anubis), so author pages were not read.
- The Semantic Scholar API returned HTTP 429; OpenAlex was used instead.
- Springer pages redirect to a login, so the full abstracts of the SIROCCO 2026 and SN Comput.
  Sci. 2025 papers were not read; Crossref has no abstracts for them.
- Google Scholar was not queried directly.

OpenAlex lists **0** citations of [Ooshita2024Crash] other than [Ooshita2025Colors]. Its citation
coverage of late-2025 and 2026 proceedings lags.

**Verdict.**
- Nothing we found answers or implies the robot question for $f \ge 1$, or the colour question.
- Theorem A is, as far as we can tell, **not in the literature**. It is close to folklore: its
  proof is Ooshita–Tixeuil's Theorem 8 argument plus a well-chosen crash time.
- Confidence that it is unpublished: about 85%. Given the inaccessible sources, it is possible
  that the authors or a SIROCCO/SSS 2026 paper have since settled it.
- Theorem B depends on our own depth lemma (`proof/crash-colours.md`); confidence that it is
  unpublished: about 85–90%.

## 4. Theorem A: $f+2$ robots cannot terminate

**Theorem A.** Fix $f \ge 0$, $\varphi \ge 1$, any number of colours $c$, and any algorithm
$\mathcal A$ with $k = f+2$ robots from any initial pattern $P$. There is $N_0$ such that on every
ring of $n \ge N_0$ nodes, either some fault-free execution is not a terminating exploration, or
some execution with at most $f$ crashes leaves a node unvisited. In the bad execution all crashes
happen at one instant. The same holds under SSYNC and ASYNC.

**Corollary.** For every $f$ and every $\varphi$, crash-tolerant terminating exploration needs at
least $f+3$ robots, whatever the number of colours. **The additional robot is necessary for every
$f$.** *If* the authors' claimed $f+3$ upper bound holds (it is not proved, and its naive form
fails, see §6), the robot complexity is exactly $f+3$ under FSYNC (for $\varphi \ge 2$, simulate
$\varphi = 1$ by ignoring far nodes). For $f = 0$ this is
[Ooshita2022Ring] Thm 8 (and its $\varphi \ge 2$ analogue).

### Proof

Write $\varphi$ for the visibility and set $g = 3\varphi + 3$.

**Step 1: the line execution.**
- Let $E_\infty$ be the fault-free execution of $\mathcal A$ from $P$ on the infinite line
  $\mathbb Z$. The adversary resolves every symmetric move by a fixed rule, say "left".
- On a ring of $N$ nodes, place $P$ at the same positions and resolve symmetric moves the same
  way.
- **Fact 1.** As long as the line configuration has diameter $\le N - \varphi - 2$, every robot's
  view on the ring equals its view on the line. Two robots can see each other "around the ring"
  only if their line positions differ by at least $N-\varphi$. A view is symmetric on the ring
  exactly when it is symmetric on the line. So the ring execution is $E_\infty$ taken mod $N$.

**Step 2: $E_\infty$ has unbounded diameter.**
- Suppose the diameter of $E_\infty$ stays $\le D$ forever. On every ring with
  $N \ge D + \varphi + 2$, the fault-free ring execution is then $E_\infty$ mod $N$ forever.
- If $E_\infty$ never terminates, termination fails on these rings.
- If $E_\infty$ terminates at time $T$, the visited set is contained in $[-T, L+T]$. So on rings
  with $N > L + 2T + 1$ some node is never visited.
- Either way $\mathcal A$ fails on all large rings.

**Step 3: a gap.**
- Let $T$ be the first time at which $E_\infty$ has diameter $> (g-1)(k-1)$. It exists by Step 2,
  and it depends only on $\mathcal A$ and $P$, not on $N$.
- At time $T$ the $k$ robots occupy $\le k$ nodes with $k-1$ consecutive gaps. So two consecutive
  occupied nodes $x < y$ satisfy $y - x \ge g$, with nothing strictly between them.
- Let $\mathcal L$ be the robots at positions $\le x$ and $\mathcal R$ those at positions
  $\ge y$. Both sets are non-empty.
- At all times $\le T$ the diameter is $\le L + 2T$.

Set $N_0 = L + 2T + 2g + 2\varphi$ and take $N \ge N_0$. By Fact 1, the fault-free ring execution
equals $E_\infty$ mod $N$ up to time $T$. On the ring, $\mathcal L$ and $\mathcal R$ are also
separated by the "back" arc, which has at least $N - (L + 2T) - 1 \ge g$ empty nodes.

**Step 4: the crashes.** At time $T$, the adversary keeps one robot $a \in \mathcal L$ and one
robot $b \in \mathcal R$ correct, and crashes the other $k - 2 = f$ robots.

**Step 5: confinement.** We use the lemma below.

> **Lemma C (lone robot).** Let $r$ be a correct robot at node $p$. Let $K$ be the positions of
> some crashed robots (possibly none), and $H = [\min(K \cup \{p\}), \max(K \cup \{p\})]$. Let
> $R = H$ widened by $\varphi + 1$ on each side.
>
> Suppose that, from now on, no robot other than $r$ and those in $K$ is ever within distance
> $\varphi$ of a node of $R$. Then there is an adversary rule for $r$'s symmetric moves under
> which $r$ stays in $R$ forever.

*Proof of Lemma C.*
- **If $K \neq \emptyset$.** Let $\delta(v)$ be the distance from $v$ to $[\min K, \max K]$.
  - When $\delta(r) \ge \varphi + 1$, $r$ sees no robot, so its view is symmetric. The rule: if
    $r$ moves, it moves to the neighbour with smaller $\delta$.
  - So $\delta(r)$ can increase only from a value $\le \varphi$, and by one per step. Hence
    $\delta(r) \le \max(\delta(p), \varphi + 1)$ at all times.
  - When $\delta(p) > \varphi + 1$, $r$ never moves away from $K$ until $\delta \le \varphi + 1$.
  - So $r \in R$.
- **If $K = \emptyset$.** $r$ always sees nobody, so its view is always symmetric. The rule:
  from $p$ go to $p+1$, from $p+1$ go to $p$. ∎

Apply Lemma C to $a$, with $K$ = the crashed robots of $\mathcal L$, and to $b$, with $K$ = the
crashed robots of $\mathcal R$. This gives regions $R_a$ and $R_b$.
- **The regions are far apart.** Each separating arc has at least $g - 1 = 3\varphi + 2$ empty
  nodes. Each region extends at most $\varphi + 1$ into each such arc. So every node of $R_a$ is
  at distance $\ge (3\varphi + 3) - 2(\varphi + 1) = \varphi + 1$ from every node of $R_b$.
- **Joint induction.** By induction over rounds:
  - $a$ and $b$ stay in their regions, so they never see each other.
  - $a$ never sees $\mathcal R$'s crashed robots, which lie in $R_b$; symmetrically for $b$.
  - So the hypothesis of Lemma C holds at every round.

**Step 6: counting.**
- After time $T$, every visited node lies in $R_a \cup R_b$. Both regions lie within the line
  segment $[-T - \varphi - 1, L + T + \varphi + 1]$ (taken mod $N$).
- Before $T$, the visited nodes lie in $[-T, L+T]$.
- So at most $L + 2T + 2\varphi + 3 < N$ nodes are ever visited, and exploration fails. ∎

**Remarks.**
- **A.1 (what is used).** The proof never uses that crashed robots are indistinguishable, the
  colour count, multiplicity detection, or $\varphi = 1$. It does use the absence of chirality:
  with a common orientation, a lone robot can walk.
- **A.2 (one crash instant).** All crashes occur at the single instant $T$. The bound holds even
  against an adversary that crashes everybody it crashes at once, at a time that depends only on
  $(\mathcal A, P)$.
- **A.3 ($n$-dependent initial configurations).** Suppose $\mathcal A$ may use a different
  initial configuration $\gamma_n$ for each $n$, with finitely many colours. Cut $\gamma_n$ into
  clusters at gaps $\ge g$.
  - If $\gamma_n$ has $\ge 2$ clusters, keep one robot in each of two clusters and crash the other
    $f$ robots at time 0. Confine each kept robot using only the crashed robots of its own
    cluster: Lemma C then confines everything to $O(k \varphi)$ nodes. Finitely many colours are
    really needed here. With infinitely many colours, an $n$-dependent start can encode $n$ in
    the colours, and two robots can then terminate when $f = 0$.
  - Otherwise $\gamma_n$ is a single cluster of span $\le (g-1)(k-1)$. There are finitely many
    such patterns, so one pattern $P$ occurs for infinitely many $n$. Run Steps 1–6 along those
    $n$.

  Either way $\mathcal A$ fails on infinitely many ring sizes.
- **A.4 (SSYNC/ASYNC).** The bound $f+3$ also holds there, but it is weak: perpetual exploration
  already needs $3f+3$ robots when $\varphi = 1$. Whether terminating exploration needs at least
  as many robots as perpetual under SSYNC/ASYNC is not addressed here.

## 5. Theorem B: $f+3$ robots need two colours ($\varphi = 1$, FSYNC)

**Theorem B.** For every $f \ge 0$, $f+3$ robots with **one** colour (oblivious robots) cannot
solve terminating exploration with up to $f$ crashes, under FSYNC with $\varphi = 1$, on all large
rings, even with strong multiplicity detection.

**Corollaries.**
- With the optimal $f+3$ robots, at least 2 colours are necessary.
- Oblivious robots need at least $f+4$ robots.

For $f = 0$ this is weaker than Datta et al. (5 robots).

### Proof

The proof follows Theorem A with $g = 12$. Step 3 then gives a gap $y - x \ge 12$ at time $T$.
Because $k = f+3 \ge 3$, one side, say $\mathcal R$, contains $\ge 2$ robots. Keep correct one
robot $a \in \mathcal L$ and two robots $b, c \in \mathcal R$, and crash the other $f$.

Robot $a$ is confined by Lemma C ($\varphi = 1$) to $R_a$, which extends 2 nodes into each
neighbouring empty arc. For the pair $b, c$ we use the depth lemma of `proof/crash-colours.md`, in
this form:

> **Lemma D (depth lemma).** Let $I$ be an arc of $\ge 9$ nodes. Suppose two correct one-colour
> robots start outside $I$, and every other robot is outside $I$ at all times. Under the rule "a
> correct robot at depth $\ge 1$ in $I$ with a symmetric view that moves goes one step shallower",
> neither robot ever reaches depth 5 in $I$.

*Proof of Lemma D.*
- The proof in `crash-colours.md` uses only two facts:
  - At depth $\ge 2$, a correct robot sees nothing but possibly the other correct robot. Its view
    is then `1·0·0`, `2·0·0` or `1·0·1`.
  - Robots at depth $\le 1$ may move arbitrarily, which is an over-approximation.
- Both facts hold whenever all other robots stay outside $I$; they need not be crashed robots at
  the ends.
- `search/terminating/depth_sides.py` rechecks the case analysis for all 12 tables on the three
  deep views, with each robot carrying a side as well as a depth. This makes the "robots near
  opposite ends" case explicit; a robot at depth 0 may re-enter at either end. The deepest
  reachable depth is 4. ∎

**Applying Lemma D.**
- Let $J$ be the empty arc between $x$ and $y$, and $W$ the back arc.
- Robot $a$ may enter $J$ or $W$, but only their 2 nodes nearest $\mathcal L$. Let $J'$ and $W'$
  be these arcs without those 2 nodes. Then $|J'| \ge 12 - 1 - 2 = 9$, and $|W'| \ge 9$ for large
  $N$. No robot other than $b$ and $c$ ever enters $J'$ or $W'$.
- Apply Lemma D to $J'$, to $W'$, and to every empty arc of $\ge 9$ nodes inside $\mathcal R$'s
  span. These arcs are disjoint, so the adversary rule is well defined.

**Joint invariant.** By induction over rounds, together with the confinement of $a$:
- $b$ and $c$ never reach depth 5 in any of these arcs.
- Every path from $\mathcal R$ to $R_a$ crosses $J'$ or $W'$ completely, and robots move one
  step per round. So $b$ and $c$ stay within distance 4 of $\mathcal R$'s span.
- That region is at distance $\ge 12 - 4 - 2 - 1 \ge 2$ from $R_a$. So $a$ never sees $b$ or $c$,
  and Lemma C's hypothesis holds for $a$.

So all visits after $T$ lie within $O(1)$ of the time-$T$ span, and exploration fails on large
rings, as in Step 6. ∎

**Why this does not go further.**
- **Two colours.** Theorem B uses only that two correct one-colour robots cannot travel. With two
  colours, two robots travel as a G–W pair [Ooshita2022Ring], and the argument stops.
- **$f+4$ oblivious robots.** The argument would need a time with a long gap and $\ge 2$ robots
  on each side. An algorithm that keeps one landmark and moves the other $k-1$ robots as one
  connected caterpillar never offers such a time.

## 6. Status of the question

| Item | Status |
|---|---|
| Is an additional robot necessary? | **Yes, for every $f$**, any $c$, any $\varphi$, any scheduler (Theorem A). FSYNC robot complexity is $f+3$, assuming the claimed upper bound. |
| Is an additional colour necessary, $f = 0$? | **No.** 3 robots with 2 colours terminate [Ooshita2022Ring], and 2 colours are also optimal for 2-robot perpetual exploration. |
| Colours for terminating with $f+3$ robots, $f \ge 1$ | At least $\lfloor (f+2)/2 \rfloor+1$ (`proof/crash-terminating-colours.md`, Theorem C: two robots of the *same* colour on the far side of the gap are as immobile as one-colour robots, and the pigeonhole principle finds them), and at most $\approx 3f+3$ (claimed; see the caveat in §2). In particular **two colours do not suffice for any $f \ge 2$**; the case $f = 1$ (four robots, two colours, one crash) is still open. |
| Is an additional colour necessary, $f \ge 1$? | **Open.** The question is whether $c_T(f) \le c_P(f)$, where $c_P(f) \in [2, 3f+2]$ is the colour complexity of perpetual exploration with $f+2$ robots and $c_T(f)$ that of terminating exploration with $f+3$ robots. Both are unknown. The smallest open case is $f = 1$: can 4 robots with 2 colours terminate despite one crash? Already unknown: whether 3 robots with 2 colours explore perpetually despite one crash (`proof/crash-colours.md`; `search/c/lum3.c` is unsettled). |
| Upper bound $f+3$ robots | Claimed "easy" in [Ooshita2024Crash]. The naive instantiation with Algorithm 1 suffers from direction reversal; a fix with $O(f)$ colours is plausible but not verified here. |

## 7. Computation

- `search/terminating/depth_sides.py` runs in under 1 second; output "worst over all tables: 4".
- No other computation was needed. Theorem A is a pure argument, and Theorem B reuses Lemma D.

## 8. The formalisation

Theorem A is now written in Lean, in `MobilityMatters/Theorems/RingCrashTerminating.lean`:

- `theoremA (f φ) (A) (P)` states exactly the theorem above: there are a time `T` and a size `N₀`
  such that on every ring of `n ≥ N₀` nodes, either some fault-free execution from `P` is not a
  terminating exploration, or some execution in which at most `f` robots crash, all at time `T`,
  never visits some node.
- `not_solves (f φ) (A) (P)` is the corollary: no algorithm for `f + 2` robots solves
  crash-tolerant terminating exploration from a fixed pattern on all large rings, whatever the
  visibility and the colours.
- `#print axioms` reports `propext`, `Classical.choice`, `Quot.sound` for both: the three axioms
  of Lean's standard library, and no `sorry`. The file is part of the library, so `lake build`
  checks it.

The Lean proof follows the six steps of §4: the line run and Fact 1 (`toRing`, `act_cast`), the
gap (`exists_gap`), the confinement (Lemma C, `lemmaC_step`), and the counting
(`exists_unvisited`). The page `site/crash-terminating-lean.html` (built by
`site/build_crash_terminating_lean.py`) walks through it.

What the formalisation does *not* cover: Remark A.3 (an initial configuration that depends on
`n`), the SSYNC and ASYNC schedulers (the impossibility for them follows from FSYNC, since an
FSYNC run is a legal run of the others), and Theorem B, which reuses the depth lemma of
`crash-colours.md`.

## Caveats

- Theorems A and B are proofs written here and not yet independently checked. Theorem A is short
  and, we believe, solid. Theorem B relies on the depth lemma of `crash-colours.md` in a mildly
  generalised form, plus the two-sided abstract check. Theorem A has since been written in Lean
  (§8), which checks it mechanically, but the Lean proof was written by the same hand as the
  report.
- Rings are taken large: $N \ge N_0(\mathcal A, P)$. As usual, small rings can be degenerate.
- The definition of the initial configuration matters. Remark A.3 covers $n$-dependent
  placements with finitely many colours.
- The literature verdict carries the access gaps listed in §3.
