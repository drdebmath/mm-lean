# Uniform deployment on a ring: is knowing $d$ necessary, and what replaces orientation?

**Scope.** The survey's open question for `ring-deployment`, variant `oriented`
[Flocchini2008Deployment]:

> "Is knowledge of $d$ necessary for exact deployment on an oriented ring? Which capabilities allow
> asynchronous exact deployment on unoriented rings?"

**Corrections applied.** The referee report is `proof/ring-deployment-unknown-d-review.md`; its
Section 7 lists ten changes, and all ten are applied here:

1. The sign in the reflection formula for the residues is fixed.
2. The implication from Maiti et al. is now stated as conditional, consistently in Section 0,
   in the literature table and in Remark 7.
3. In Remark 8 the follower status is now stored persistently.
4. Lemma 2(c) now covers the case where $s$ lands on another point of $U$.
5. The progress argument of Theorem 5 is replaced by a cleaner one.
6. Theorem 5 is strengthened to chirality and units that may change from cycle to cycle.
7. Remark 9 is stated for instantaneous synchronous cycles.
8. Défago–Konagaya and Dieudonné et al. are cited, with the remark that Theorem 5 solves their
   problem for every odd $n$.
9. The model is clarified in two places: collision-freedom is a property of FPS's algorithms,
   not part of the problem, and the paper is inconsistent about $v \ge 2d$ versus $v > 2d$.
10. `median_sim.py` now runs every test the report quotes and checks the cyclic order.
    Section 5 is updated.

Proposition 4 now also states that it covers ASYNC.

## 0. Status in short

| Question | Status after this note | Confidence |
|---|---|---|
| Q1 under the survey's recorded model (visibility **unlimited**) | **Trivial: no.** With unlimited visibility $d = L/n$ can be computed from one view, and the *Uniform Known* protocol does the rest (Proposition 1). The survey's model entry is wrong for this question. | certain |
| Q1 in the paper's model (oriented ring, oblivious, ASYNC, visibility radius $v \ge 2d$, $d$ unknown) | **Open.** It is not settled here. We show: (i) why no indistinguishability (lifting or splicing) argument can settle it (Section 4.2); (ii) a necessary condition that every exact algorithm must meet (Proposition 3); (iii) the paper's own protocol for unknown $d$ (*go to half*) is never exact from generic starts when $n$ is not a power of 2, even under FSYNC (Proposition 4). | high for (i)–(iii) |
| Q2 with unlimited visibility, oblivious robots, no chirality | **Solved: exact deployment is possible if and only if $n$ is odd**, under SSYNC and ASYNC alike (Theorem 5 and Corollary 6). This holds even when a robot's chirality and unit may change from cycle to cycle. The "only if" is the paper's Theorem 1, which needs $n$ even. The "if" is a new, short *median algorithm*. The "if" half is also **implied, conditionally**, by the positive half of an unrefereed 2026 preprint [Maiti2026MinSum]: this needs their proofs to be correct, and, for the shortest-arc reading of their distance, a definitional point that has been checked only numerically (Remark 7). That preprint does not state the parity result. | high (full proof below; simulation agrees; referee check) |
| Q2: the paper's claim that the impossibility holds "even with unlimited memory" | **Not established by its proof.** The adversary used in the proof is defeated by a simple rule using persistent memory (Remark 8). Whether memory, or lights, suffice for even $n$ is open. | high (that the proof has this gap) |
| Q2 with limited visibility, no chirality | Even $n$: impossible (the paper's Theorem 1). Odd $n$: open. | — |

The rest of the note gives the model (Section 1), the literature (Section 2), the method
(Section 3), the results with proofs (Section 4), the computer checks (Section 5), caveats
(Section 6) and what remains open (Section 7).

---

## 1. The model

The paper is P. Flocchini, G. Prencipe, N. Santoro, *Self-deployment of mobile sensors on a
ring*, TCS 402(1):67–80, 2008 (ALGOSENSORS 2006, where it was titled "Self-deployment algorithms
for mobile sensors on a ring"). We read the preprint of the TCS version
(`site.uottawa.ca/~flocchin/Papers/TCS-self-deployment.pdf`) and the 2006 technical report.

**Environment.** The robots ("sensors" in the paper) are on a **ring** $C$, a circle (or any
convex closed curve) of length $L$. They move only along $C$. Initially the $n$ robots are at
distinct points. Robots are points, **anonymous** and identical, and they run the same algorithm.

**Frames.** Each robot has its own local coordinate system. The robots agree on the **unit of
distance**. A ring is **oriented** if all robots agree on which direction along $C$ is
clockwise. Otherwise each robot has its own, fixed, notion of clockwise.

**Cycle.** Look–Compute–Move. In Look a robot obtains the positions, in its own coordinates,
of the robots within distance $v$, the **visibility radius**. In Compute it applies the
algorithm to this **view** and gets a destination. In Move it moves towards the destination
along $C$. The move is **non-rigid**: it may stop early, but it covers at least a fixed, unknown
$\delta > 0$ unless it reaches the destination (assumption A2). Every cycle takes finite,
nonzero time, so every robot is activated infinitely often (A1).

**Schedulers.** In SSYNC there are global rounds: in each round a nonempty set of robots,
chosen by the adversary, performs an instantaneous cycle, and every robot is chosen infinitely
often. In ASYNC the phases take arbitrary finite times, so robots are seen in mid-move and act
on old views. FSYNC (all robots in every round) is not used in the paper. It appears only in
the later *Encyclopedia* entry [Flocchini2016Encyclopedia].

**Memory.** Robots are **oblivious** (memory erased after every cycle) or have persistent
memory. The paper calls the weak setting $\mathrm{Limt}$ (oblivious, limited visibility) and
the strong one $\mathrm{Unlim}$ (unlimited memory and visibility).

**Task.** Let $d = L/n$ and let $d_i(t)$ be the distance from robot $s_i$ to the next robot
$s_{i+1}$. Then:

- deployment is **exact** at time $t$ if $d_i(t) = d$ for all $i$;
- it is **$\varepsilon$-approximate** at time $t$ if $|d_i(t) - d| \le \varepsilon$ for all $i$.

An algorithm **solves** a version if in every execution there is a time $t'$ after which the
condition holds *at all times*. For exact deployment this forces quiescence: once the
configuration is uniform, no robot ever moves again. Termination is therefore *implicit*. No
robot has to know that the task is done. The paper states collision-freedom ("all our
algorithms will avoid having two sensors simultaneously occupying the same point") as a property
of *its algorithms*, not as part of the problem. Our algorithm is collision-free anyway.

**What is known about $n$ and $d$.**

- Theorem 2 (exact deployment with $d$ known; protocol *Uniform Known*) assumes the robots
  know $d$, or can compute it ("e.g., both the number of sensors and the length of the ring are
  known"), and have visibility radius $2d$.
- Theorem 4 ($\varepsilon$-approximate deployment, protocol *Uniform Unknown*) assumes $d$ is
  "not known nor computable" and $v > 2d$. The protocol uses only the nearest robot on each
  side, and moves only if the gap ahead is the larger one.
- The paper is itself inconsistent about the visibility condition. The introduction says
  $v \ge 2d$ and Theorem 4 says $v > 2d$. Nothing below depends on the difference.
- Theorem 1 (impossibility without orientation) uses $n$ even, SSYNC and unlimited visibility.
  It claims unlimited memory too.

**Discrepancy in the survey data (to record).** The variant `oriented` in
`data/problems/ring-deployment.json` records `"visibility": "unlimited"`. With unlimited
visibility a robot sees all $n$ robots and all $n$ gaps, so it can compute $d$ (Proposition 1),
and the first open question becomes trivial. The paper's protocols for unknown $d$ have
*limited* visibility $v \ge 2d$; the question only makes sense there. Three further
corrections follow from this note:

- the lower bound "exact deployment without orientation, even semi-synchronous" holds for even
  $n$ only. For odd $n$ it is false under unlimited visibility (Theorem 5);
- the primer's sentence "even with full memory" is not supported by the paper's proof
  (Remark 8);
- the 2016 *Encyclopedia* entry says that knowledge of $d$ is "possibly not needed", and that
  the orientation "is needed". The second claim holds for even $n$ only.

---

## 2. Literature

Search: the paper and its 2006 technical report; the 2016 *Encyclopedia of Algorithms* entry by
Flocchini; the Semantic Scholar lists of papers citing the TCS version (77) and the ALGOSENSORS
version (25), screened by title and read where relevant; arXiv and DBLP. The full texts of
Dieudonné et al., Défago–Souissi, Flocchini et al. 2017 and Maiti et al. 2026 were read in the
parts that matter.

| Paper | Model | Result | Answers or implies? |
|---|---|---|---|
| Flocchini, Prencipe, Santoro, TCS 2008 [Flocchini2008Deployment] | Continuous ring; oblivious; ASYNC (positive results) or SSYNC (negative); visibility $v \ge 2d$ or unlimited | Without orientation, exact deployment is impossible (even $n$; SSYNC; claimed for unlimited memory). Oriented with $d$ known: exact in ASYNC. Oriented with $d$ unknown: $\varepsilon$-approximate. | Source of both questions |
| Flocchini, *Encyclopedia of Algorithms* entry, 2016 [Flocchini2016Encyclopedia] | Same | Restates both questions as open. Adds that FSYNC without orientation is open and that "no solution exists for Async" for approximate deployment. The second point disagrees with the TCS Theorem 4. | Confirms Q1 is open (as of 2016) |
| Défago & Konagaya 2002 [DK02], conjecture; proved by Dieudonné, Labbani-Igbida, Petit, TAAS 2008 [Dieudonne2008Circle] | *Uniform Transformation Problem* (UTP): robots on a circle in the plane must stay on it and form a regular $n$-gon; oblivious; SSYNC; no chirality; unlimited visibility | "There exists no deterministic oblivious algorithm solving the UTP." The proof (their Lemma 8) starts from a strict biangular configuration, so it needs $n$ even. FPS proved the same independently. | Same impossibility, valid only in the reading "no algorithm works for every $n$". **Theorem 5 shows that for every odd $n$ the UTP is solvable, even under ASYNC with non-rigid moves**, so the conjecture must not be read for each $n$ separately |
| Défago & Souissi, TCS 2008 [Defago2008NonUniform] | Plane, robots on a circle; oblivious; SSYNC; chirality assumed | Convergence to uniform spacing, not exact | No |
| Flocchini, Prencipe, Santoro, Viglietta, Distrib. Comput. 2017 [Flocchini2017Uniform] | Plane, robots may leave the circle; ASYNC; oblivious; no chirality; unlimited visibility | Exact uniform circle formation, $n \ne 4$ | Not confined to the ring; does not answer Q2 |
| **Maiti, Chakraborty, Das, Bhagat, Mukhopadhyaya, arXiv 2602.11125, Feb 2026 [Maiti2026MinSum]** (preprint) | Robots on a given circle, moving only along it; ASYNC; non-rigid; oblivious; no chirality; global visibility | *Min-sum* uniform coverage: unsolvable from starts with a line of symmetry that contains no "extremal" robot (classes I3 and I6), solvable from all others | **Implies the "if" half of our Corollary 6, conditionally.** For odd $n$, every line of symmetry contains a robot. That robot is extremal: proved for the lifted reading of their arc distance, and checked numerically (by the referee) for the shortest-arc reading. If so, every odd-$n$ start is in a solvable class, provided their long case analysis (not checked) is correct. The parity statement is not made there. Their impossibilities are for the stronger *min-sum* task and do not transfer directly to plain deployment. |
| Elor & Bruckstein, TCS 2011 [ElorBruckstein2011] | **Discrete** ring graph; ant-like agents; SSYNC according to secondary sources (full text not read); $n$ and $k$ unknown | Quiescent exact deployment impossible when an agent senses only its distances to its two neighbours; near-uniform deployment possible | Discrete version of Q1. Does not transfer: the obstruction is integrality (gaps are integers, $k \nmid n$) |
| Shibata, Kamei, Ooshita, Kakugawa, SIROCCO 2026 | Discrete ring; myopic luminous robots | Impossible without a common direction, even FSYNC; with direction and $O(1)$ colours possible in SSYNC | Discrete; does not bear on the continuous questions (the FSYNC impossibility does not carry over) |
| Shibata et al., PODC 2016 / JPDC 2018, later papers | Discrete rings; agents with memory | Need knowledge of $k$ or $n$ to terminate | No |
| Eftekhari Hesari, Flocchini, Narayanan, Opatrny, Santoro, SIROCCO 2014 / TCS 2021 | Line segment (barrier); oblivious; $r$ and $L$ known | Unoriented: FSYNC yes, SSYNC no; oriented: ASYNC yes | Line analogue of the orientation question, with the target known |
| Cohen & Peleg, TCS 2008 [Cohen2008Spreading] | Line; SSYNC | Convergence only | No |
| Monde, Yamauchi, Kijima, Yamashita, SSS 2017 / ToCT 2021 | One robot on a segment, limited visibility | Exact midpoint without knowing the length: unresolved in the arXiv version | Single-robot cousin of Q1; no |
| Di Luna, Uehara, Viglietta, Yamauchi, DISC 2020 / TCS 2025 | Circle, limited visibility angle | Gathering | No |

**Verdict.**

- **Q1 is open in the literature**, confidence about 85%. The 2016 *Encyclopedia* entry lists
  it as open, and no later paper we found addresses it.
- **Q2's parity answer appears to be new as a statement**, confidence about 70%. Its "if" half
  follows from the positive results of the unrefereed 2026 preprint [Maiti2026MinSum], so it
  is not new as a fact (conditionally, see Remark 7). If that preprint is correct, our
  contribution is a short proof, the characterisation, and the explicit refutation of the
  per-$n$ reading of the Défago–Konagaya conjecture.
- **No source notes the memory gap** in the proof of Theorem 1. The *Encyclopedia* repeats the
  claim.

**Not accessed.**

- Full texts of Elor–Bruckstein (ANTS 2010, TCS 2011): we used abstracts and secondary
  summaries.
- The SIROCCO 2026 paper: abstract only.
- The 2011 chapter "Computing by mobile robotic sensors" and the 2012 Morgan & Claypool book.
- Google Scholar forward citations: we used Semantic Scholar instead.
- The proofs in Maiti et al.: we read them only in outline.

---

## 3. Method

Mathematical arguments only. For Q1:

- we isolate what any exact algorithm must do (frozen uniform views, critical configurations);
- we test the classical indistinguishability tools (lifting to covering rings, splicing two
  rings) against the problem;
- we check the paper's own protocol with an arithmetic invariant.

For Q2 we re-parametrise a configuration by its **residues** $\rho_i = x_i - i d$. The uniform
configurations are exactly those with all residues equal. Changing the reference robot or the
orientation acts on the residues by translation or reflection. So any choice of a "common
residue" that commutes with reflection is orientation-free. For odd $n$ the **median** is such a
choice, and it is stable under moves towards it. A short exact-arithmetic simulation checks the
resulting algorithm under random ASYNC schedules (Section 5).

---

## 4. Results

### 4.1 The survey's model: unlimited visibility

**Proposition 1.** On an oriented ring with unlimited visibility, oblivious robots that are not
told $d$ solve exact deployment under ASYNC.

*Proof.* A view shows all $n$ robots and their positions along $C$. So it shows $n$ and the
$n$ gaps, whose sum is $L$, and the robot computes $d = L/n$. Both $n$ and $L$ are invariant,
so every robot computes the same $d$ in every cycle, including when it sees robots in mid-move.
Run *Uniform Known* (Theorem 2 of the paper) with this $d$. ∎

So under the survey's recorded assumptions the first question has the answer "no, $d$ is not
needed". The real question is the limited-visibility one, treated next.

### 4.2 Q1 with limited visibility: what any exact algorithm must do, and why it is hard

Setting of this subsection: oriented ring, oblivious robots, visibility radius $v$. The robots
know neither $n$ nor $L$; the algorithm must work for every $(n, L)$ with $L/n < v/2$. All
impossibility statements below use SSYNC with rigid moves, which is one admissible ASYNC
behaviour, so they hold a fortiori in ASYNC. For $g > 0$ let $U_g$ denote the view in a uniform
configuration with gap $g$.

**Lemma 2 (frozen uniform views; at most one finishing robot).** Let $A$ be correct for $(n, L)$
with $n \ge 3$, and let $d = L/n$.

(a) In the uniform configuration, every robot's move is null.

(b) In a non-uniform configuration $C$, at most one robot $r$ has the property "if $r$ alone is
activated, the result is uniform".

(c) If $r$ is such a robot and $s \ne r$ has a non-null move in $C$, then activating $\{r, s\}$
together gives a non-uniform configuration.

*Proof.*

(a) Suppose some robot's move is non-null in the uniform configuration $U$. All views in $U$
are equal, since the ring is oriented, so every robot's move is non-null. Whenever the
configuration is $U$, the adversary activates a single robot, and the result is not uniform.
Hence no suffix of the execution is uniform at all times.

(b) Suppose activating $r$ alone yields the uniform configuration $U$, and activating $r'$ alone
yields the uniform configuration $U'$, with $r' \ne r$. Both $U$ and $U'$ contain the $n - 2 \ge 1$
robots other than $r$ and $r'$, unmoved. A uniform configuration with $n$ points on a ring of
length $L$ is determined by any one of its points, so $U = U'$. Then $r$'s current position,
which lies in $U'$, and $r'$'s, which lies in $U$, are both in $U$, so $C \subseteq U$, and
$C = U$ since both have $n$ points. This contradicts non-uniformity.

(c) Both robots compute from the same snapshot, so $r$ lands on its slot of $U$ and $s$ leaves
its point of $U$. The other $n - 1 \ge 2$ robots lie on $U$: the $n - 2$ robots other than $r$
and $s$, plus $r$ after its move. So the result could only be uniform if it were $U$ itself.
That would need $s$ to land on a point of $U$. Its own point is excluded, since its move is
non-null, and every other point of $U$ is occupied, so landing there is a collision and the
result is not uniform. ∎

Call a non-uniform configuration **critical** if exactly one robot has a non-null move and
moving it alone makes the configuration uniform.

**Proposition 3 (critical configurations are necessary).** If, for some $(n, L)$ with $n \ge 3$,
an algorithm has no critical configuration, then from every non-uniform start an SSYNC adversary
with rigid moves prevents exact deployment. Hence every correct algorithm has critical
configurations for every $(n, L)$.

For the neighbour-only view $(a, b)$ = (gap behind, gap ahead) with move $\varphi(a,b)$ (forward
positive), this means: for every $d > 0$ there is a $y \ne 0$ with
$$\varphi(d, d+y) = 0, \qquad \varphi(d-y, d) = 0, \qquad \varphi(d+y, d-y) = -y.$$

*Proof.* The adversary keeps a round-robin pointer over the robots. In each round, let $r$ be
the robot at the pointer.

- If $r$'s move is null, activate $r$ alone.
- Otherwise, if moving $r$ alone does not give a uniform configuration, activate $r$ alone.
- Otherwise ($r$ alone would finish), $C$ is not critical, so some $s \ne r$ has a non-null
  move. Activate $\{r, s\}$; by Lemma 2(c) the result is non-uniform.

Advance the pointer. Every robot is activated infinitely often, and the configuration is never
uniform.

For the neighbour-only form: in a critical configuration only one robot $r$ is off its slot,
say by $-y$. Its neighbours see $(d, d+y)$ and $(d-y, d)$; all other robots see $(d, d)$. ∎

This is a necessary condition only. *Uniform Unknown* meets it (take $y < 0$). The next
statement shows that this protocol is nevertheless not exact.

**Proposition 4 (go-to-half is never exact for generic starts).** Run *Uniform Unknown* under
FSYNC or under SSYNC with rigid moves. Start from gaps $g_1, \dots, g_n$ such that
$g_1, \dots, g_n, v$ are linearly independent over $\mathbb{Q}$. If $n$ is not a power of 2,
the configuration is never uniform.

*Proof.* Every move has the form $x_i = \tfrac12(g_i - g_{i-1})$, or $0$, or a term involving
$v$ (the paper's convention when no robot is visible), so it is a
$\mathbb{Z}[\tfrac12]$-combination of the current gaps and $v$. A round changes the gaps by
$g_i' = g_i - x_i + x_{i+1}$. By induction every gap at every time is
$\sum_j c_j g_j + c\, v$ with all $c_j, c \in \mathbb{Z}[\tfrac12]$. A uniform configuration
needs every gap equal to $\tfrac1n \sum_j g_j$. Since the representation is unique (by linear
independence), this needs $c_j = 1/n$, and $1/n \notin \mathbb{Z}[\tfrac12]$. ∎

Rigid FSYNC and SSYNC executions are admissible ASYNC executions. So Proposition 4 also shows
that *Uniform Unknown* is not an exact algorithm under ASYNC: some execution never becomes
uniform.

So the paper's protocol is approximate in an essential way; any exact protocol must be
nonlinear.

**Why indistinguishability does not settle Q1.** The standard way to show that a global
quantity cannot be learnt without knowing $n$ is to find two rings whose local views coincide.
Here every version of this fails, for three precise reasons.

1. **Lifting keeps $d$.** Let $C$ be a configuration on $(n, L)$ and $C^{(q)}$ its $q$-fold
   cyclic lift on $(qn, qL)$, with $v < L/2$. Every view in $C^{(q)}$ equals the view of the
   corresponding robot in $C$. Any schedule of $C$ lifts to a schedule of $C^{(q)}$ with
   identical behaviour. But $qL/(qn) = L/n$, so covering rings have the *same* target, and no
   contradiction can arise.
2. **The target is locally checkable, and quiescence is not termination.** If every robot sees
   a uniform view $U_g$ (with $g < v/2$, so at least one robot on each side), adjacent robots
   share gaps, and all gaps are equal. So "uniform" is a local predicate. Lemma 2(a) forces only
   uniform views to be frozen, so no non-uniform configuration is forced to be frozen.

   In a spliced ring, made of a long arc copied from a ring with target $d_1$ and a long arc
   from a ring with target $d_2 \ne d_1$, the far parts may finish and freeze as in their
   source rings. But they are woken up again when the disturbance from the seams reaches them.
   The classical argument "the far part terminates before the news arrives" needs *explicit*
   termination, and here termination is implicit.
3. **Positions carry unbounded information.** A gap is an exact real number. A robot can encode
   arbitrary finite data into the split of its two gaps, since its move keeps their sum. So one
   cannot bound the information that crosses the ring.

   A token that goes round the ring twice and records the gap sequence can determine the
   average gap exactly, for every possible period. By the Fine–Wilf theorem, once it has read
   $2n$ gaps, the smallest period of what it read divides $n$, and the average over that period
   is $L/n$.

   So we see no information-theoretic barrier. A proof of necessity must exploit the scheduler
   (asynchrony and non-rigid stops). A positive answer would need a self-stabilising token
   mechanism built from positions under ASYNC. Neither is done here.

**Status of Q1 (paper's model):** open. What we can say: the survey's version is trivial
(Proposition 1); any exact algorithm meets Proposition 3; the paper's protocol is provably not
exact (Proposition 4); and the obstacles to an impossibility proof are the three points above.

### 4.3 Q2: unoriented rings with unlimited visibility — exactly the odd $n$

Setting: ring of length $L$; $n$ oblivious robots at distinct points; **no common orientation**
(each robot has its own fixed chirality); **unlimited visibility**; ASYNC with non-rigid moves.
Robots need not even share a unit: if the ring is given (as in [Maiti2026MinSum]), only the
fractions $x/L$ matter.

**Residues.** Name the robots $r_0, \dots, r_{n-1}$ in clockwise order, starting anywhere.
Lift their positions to reals $x_0 < x_1 < \dots < x_{n-1} < x_0 + L$, and set
$x_{i+n} = x_i + L$ and $d = L/n$. Define the **residue**
$$\rho_i = x_i - i\,d \qquad(\text{so } \rho_{i+n} = \rho_i).$$

- The configuration is uniform if and only if all $\rho_i$ are equal.
- *Changing the reference robot* (start at $r_k$): the residues are re-indexed and translated
  by $kd$ (minus the lift constant).
- *Reversing the orientation*: $x'_i = -x_{-i}$, so
  $\rho'_i = -x_{-i} - i d = -(x_{-i} - (-i)d) = -\rho_{-i}$. The residues are reflected.

So the multiset $M(C) = \{\rho_i\}$ is defined by the configuration up to translation and
reflection.

**Spread bound.** For $0 \le i < j \le n-1$:
$$\rho_j - \rho_i = (x_j - x_i) - (j-i)d,$$
with $0 < x_j - x_i < L$ and $d \le (j-i)d \le L - d$. Hence $|\rho_j - \rho_i| < L - d$.

**The median algorithm MED (for odd $n$).**

- Let $m$ be the median of $M(C)$. It is an element of $M(C)$ because $n$ is odd.
- The **target** of $r_i$ is $\tau_i = m + i d$, in lifted coordinates. Its signed displacement
  is $\delta_i = m - \rho_i$, with $|\delta_i| < L - d$ by the spread bound.
- Because the median commutes with translation and reflection, *every robot, in its own frame
  and with its own chirality, computes the same physical target point for every robot*. The
  targets form the uniform configuration $T(C) = \{m + id\}$.
- Everything is homogeneous of degree 1 in the unit of length. The computation uses only the
  current snapshot. So the targets are the same even if a robot's chirality and unit change
  from one cycle to the next.

*Rule for robot $r_i$:*

- If $\delta_i = 0$, stay.
- Otherwise look at the arc from $r_i$ in the direction of $\delta_i$, of length $|\delta_i|$,
  excluding $r_i$ itself but including $\tau_i$.
  - If the arc contains no robot (the path is **free**), move to $\tau_i$ along it.
  - Otherwise stay.

  Only the *first* robot in the direction of motion matters. Since $|\delta_i|$ may be close
  to $L - d$, the arc can contain many robots, but it is free exactly when the neighbour in
  that direction lies beyond $\tau_i$. The arc includes $\tau_i$, so a neighbour sitting
  exactly on $\tau_i$ blocks the move.

**Theorem 5.** For odd $n \ge 3$, MED solves exact deployment on an unoriented ring with
unlimited visibility, by oblivious robots under ASYNC with non-rigid moves, from every initial
configuration of distinct points. This holds even if each robot's chirality and unit of
length may change from cycle to cycle (variable frames). No collision occurs, the cyclic order of the robots never
changes, and the final configuration is uniform and quiescent.

*Proof.* Fix the global labelling and lift at time 0, and let $m$, $\tau_i$, $\delta_i$ be
computed from $C(0)$. Call $r_i$ *forward* if $\delta_i > 0$, *backward* if $\delta_i < 0$, and
*placed* if $\delta_i = 0$. We prove by induction over the (discrete) sequence of Look events
that the following invariants hold at all times $t$:

- **(I1)** each $x_i(t)$ lies between $x_i(0)$ and $\tau_i$, and moves monotonically towards
  $\tau_i$;
- **(I2)** $x_i(t) < x_{i+1}(t)$ for all $i$, with $x_{i+n} = x_i + L$;
- **(I3)** every Look at time $t$ computes the same targets $\tau_i$.

*(I1) and (I2) imply (I3).* By (I2) the labelling and the lift are unchanged. By (I1),
$\rho_i(t) = x_i(t) - id$ lies between $\rho_i(0)$ and $m$. So:

- residues that were $\le m$ stay $\le m$;
- residues that were $\ge m$ stay $\ge m$;
- the residues equal to $m$ (placed robots, which never move) stay at $m$.

Hence at least $(n+1)/2$ residues are $\le m$ and at least $(n+1)/2$ are $\ge m$, and $m$ is
attained. So the median is still $m$, and every robot computes the same targets $\tau_i$
(frame-independence was shown above).

*(I3) implies (I1).* Every move goes towards the robot's own fixed target and ends on the path
(non-rigid stops included). So it never passes $\tau_i$, and a robot's direction never changes.

*(I2) is preserved.* Consider neighbours $r_i$ and $r_{i+1}$. Their gap can shrink only if
$r_i$ moves forward or $r_{i+1}$ moves backward.

- **$r_i$ moves forward**, on a move decided at a Look at time $s$, when
  $(x_i(s), \tau_i]$ was free. Then $x_{i+1}(s) > \tau_i$. After $s$, $r_{i+1}$ either
  - is forward or placed, so its position never decreases and stays $> \tau_i$; or
  - is backward, so its position stays $\ge \tau_{i+1} = \tau_i + d > \tau_i$.

  Meanwhile $x_i \le \tau_i$. So the gap stays positive.
- **$r_{i+1}$ moves backward**: symmetric.

Non-adjacent robots cannot meet without a neighbour meeting first. So the order is preserved
and no two robots ever coincide.

*Progress.*

- **Some robot that is not placed has a free path.** Suppose $r_i$ is forward but its path is
  not free. The first robot on the path is $r_{i+1}$, so $x_{i+1} \le \tau_i < \tau_{i+1}$, and
  $r_{i+1}$ is forward and not at its target. Repeat. This chain cannot reach a placed robot,
  because a placed robot $r_j$ satisfies $x_j = \tau_j > \tau_{j-1}$. A placed robot exists, the
  one with residue $m$. So the chain stops at a forward robot with a free path. The backward
  case is symmetric.
- **Termination.**
  - By (I1), each robot moves monotonically, and its total travel is $|\delta_i| < L - d$.
  - Every non-null move either covers at least $\delta$ or ends on the target. So each robot
    makes finitely many non-null moves.
  - Hence there is a time after which every robot is static, in some configuration $C^*$.
  - Suppose $C^* \ne T(C(0))$. The chain argument applied to $C^*$ gives a robot with a free
    path. By fairness it Looks again after that time, sees $C^*$, and its move is non-null.
    This is a contradiction.

  So $C^* = T(C(0))$ is uniform, and by (I3) every later move is null. ∎

**Corollary 6 (parity characterisation).** On an unoriented ring with unlimited visibility,
oblivious robots, and either SSYNC or ASYNC (rigid or non-rigid moves):

- exact deployment of $n$ robots is solvable from every initial configuration **if $n$ is odd**
  (Theorem 5);
- it is not solvable from every initial configuration **if $n$ is even** (the paper's
  Theorem 1).

In particular, the Défago–Konagaya conjecture, proved by Dieudonné et al., is the statement that
no oblivious deterministic algorithm solves the Uniform Transformation Problem. It holds for
each even $n$. It fails for each odd $n$, even under ASYNC with non-rigid moves.

*Proof of the second half.* The paper's adversary starts from two interleaved regular
$(n/2)$-gons whose robots have mirrored frames. That proof is valid for oblivious robots,
because then both teams compute the same function of mirrored views, and it needs $n$ even.
Dieudonné et al. prove the same for strict biangular configurations. ∎

**Remark 7 (relation to the min-sum preprint, and why the parity is natural).**

*Why the parity is natural.*

- For even $n$, $M(C)$ has two middle values. Reflection can swap them, which is exactly the
  biangular configuration of the paper: the residues take two values, $0$ and $a - d$.
- Any orientation-free choice between the two middle values, for example their mean, moves when
  only one team moves. That is the paper's halving adversary.
- For odd $n$ the median is a single residue value and it does not move.

*Relation to [Maiti2026MinSum].*

- Their optimal assignments "fix one robot" (their Result 5). Fixing $r_i$ sends $r_k$ to
  $x_i + (k-i)d$, and $r_i$ is *extremal* if the total arc distance $D_i$ is minimal.
- If arc distance is read in the lift, $D_i = \sum_k |\rho_i - \rho_k|$. Its minimisers are
  exactly the robots with the median residue, which are the robots MED fixes.
- For the shortest-arc reading, $\min(\Delta, L - \Delta)$, this is not proved. The referee
  checked it numerically (`search/ring-deployment-unknown-d/review/extremal_check.py` and
  `extremal_grid.py`): 20,000 random mirror-symmetric starts and exhaustive grids for $n$ from
  3 to 9 found no start where the axis robot is not extremal.
- For odd $n$, a line of symmetry passes through exactly one robot $r_0$, because the other
  robots come in mirror pairs. Reflecting about it maps the residues by $\rho \mapsto -\rho$
  around $\rho_0 = 0$, using $r_0$ as reference. So $M(C)$ is symmetric about $\rho_0$, and its
  median is $\rho_0$: the robot on the axis is a median robot.
- So, in the lifted reading (proved) and in the shortest-arc reading (checked numerically only),
  odd-$n$ configurations never fall into their unsolvable classes I3 and I6. Those classes
  require a line of symmetry without an extremal robot.
- **Conditional implication.** If the shortest-arc case holds in general and their long proofs
  are correct, their positive results give the "if" half too, by a longer route. We did not
  check those proofs.

**Remark 8 (Theorem 1 and persistent memory).** The paper, and the 2016 *Encyclopedia*, state
the impossibility "even if the sensors have unlimited persistent memory". The proof does not
show this.

*Where the proof breaks.* Claim 1(1)–(2) use that, in the configuration $Y(\alpha)$, the two
teams $S_1$ and $S_2$ would make mirror-image moves. With memory this needs equal internal
states. The adversary (Algorithm 1) activates $S_1$ alone and then $S_2$ alone, so the states
diverge after the first step.

*A rule that defeats this adversary.* Consider the following rule, applied in configurations of
type $Y(\alpha)$. Write $\Delta$ for the move that equalises the gaps when the robot's team
moves alone, and $\Delta/2$ for the move that does so when both teams move.

- On a first activation, record the configuration and do not move.
- Later, if the configuration changed since my last Look and I did not move then, I become a
  *follower*. I store this in a persistent flag. Once the flag is set, I stay at every later
  activation.
- If I moved last time and the configuration is exactly what my team's move alone produced, I
  am a *leader*: move $\Delta$.
- Otherwise move $\Delta/2$.

Against Algorithm 1 (whole-team activations) this goes:

1. $S_1$ alone records the configuration.
2. $S_2$ alone records the configuration.
3. $S_1$ alone moves $\Delta/2$.
4. $S_2$ alone becomes a follower (flag set) and stays.
5. Now activating $S_1$ alone would finish, since $S_1$ is a leader and moves $\Delta$. So the
   adversary activates both teams.
   - $S_2$'s new Look sees no change since its last Look. Without the flag it would fall into
     the "otherwise" case and move $\Delta/2$. This is why the flag is needed (referee, §3.3).
   - With the flag, $S_2$ stays, $S_1$ moves $\Delta$, and the configuration becomes uniform. If instead the
adversary activates both teams at a $\Delta/2$ step, they finish at once.

This does not prove that memory suffices: a general algorithm must also handle activations of
part of a team and all other configurations. It shows only that the memory claim is unproven.
With oblivious robots Theorem 1 stands.

**Remark 9 (FSYNC, rigid moves).** The *Encyclopedia* lists FSYNC without orientation as open.
In FPS's synchronous model a cycle is an instantaneous event between clock ticks. In that
model, with unlimited visibility and *rigid* moves, it is easy for every $n$: all robots read the same
snapshot and move to the targets given by the *mean* residue, $\delta_i = \bar\rho - \rho_i$,
which is orientation-free. After one round the configuration is uniform.

If instead moves take time and speeds differ, a forward $r_i$ whose target lies beyond
$x_{i+1}$ could overtake a slow $r_{i+1}$ in mid-move. The remark then needs collisions to be
judged only at snapshots. For odd $n$, MED avoids the issue in any case. With non-rigid FSYNC,
or with limited visibility, this argument does not apply, and we leave those cases open.

### 4.4 A map of capabilities (unoriented, exact, as far as settled)

| Capabilities | Even $n$ | Odd $n$ |
|---|---|---|
| Oblivious, unlimited visibility, SSYNC/ASYNC | impossible [Flocchini2008Deployment, Thm 1] | **possible**, ASYNC with non-rigid moves (Theorem 5) |
| + chirality (oriented ring), $d$ known or computable | possible (*Uniform Known*) | possible |
| Persistent memory or lights, unlimited visibility, SSYNC/ASYNC | **open**: the published impossibility proof does not cover it (Remark 8) | possible (already without memory) |
| FSYNC, unlimited visibility, rigid moves | possible (Remark 9) | possible |
| FSYNC, non-rigid moves; or limited visibility, any scheduler | open (FSYNC); impossible in SSYNC (Thm 1) | open |

---

## 5. Computer checks

`search/ring-deployment-unknown-d/median_sim.py` runs MED in exact rational arithmetic.

- Each robot has a random private chirality and computes its move *in its own frame*: positions
  are taken relative to itself and mirrored if its chirality is $-1$.
- An ASYNC scheduler interleaves Look events and partial Move steps at random, so robots are
  seen in mid-move. Moves may be stopped early once they have covered $\delta$.
- The script checks three things:
  - no two robots coincide and the cyclic order never changes;
  - the global target set computed at every Look equals the initial one;
  - the run ends in an exact uniform configuration in which every move is null.

Results:

| Starts | Cases | Outcome |
|---|---|---|
| Random, $n \in \{3, 5, 7, 9, 11\}$ | 40 runs each | all uniform |
| Random, $n \in \{3, 5, 7, 9, 11, 13\}$, with the target check (`random_target_tests`) | 100 runs each | all uniform |
| Symmetric (a single line of symmetry through a robot; rotational symmetry of order $p \mid n$), $n \in \{3, 5, 7, 9, 15\}$ (`symmetric_tests`) | 20–60 runs each (20, 20, 20, 40, 60) | all uniform |

All three rows come from one run of `python median_sim.py 40`, which now calls every test
quoted here. Both `run` and `run_from` check the cyclic order of the robots after every
partial move, not only coincident points. The target check in `run_from` recomputes targets in
a fixed global frame; frame independence is exercised through `local_move`, in which every
robot computes in its own frame. Total CPU time is about 8 seconds.

The referee's independent simulation (`search/ring-deployment-unknown-d/review/`) adds five
adversarial schedulers and frames re-drawn at every Look. It completed 1470 runs with no
violation, and mutation tests show that its checks do catch broken variants.

The simulations are sanity checks, not part of the proof.

---

## 6. Caveats

- **Visibility model.** Theorem 5 uses unlimited visibility, as in the survey's model entry and
  in [Maiti2026MinSum], not the paper's radius $v$. With radius $v$ and no orientation, odd $n$
  is open.
- **Model details of the impossibility side.** Corollary 6's "only if" relies on the paper's
  Theorem 1, which we re-checked for oblivious robots: its adversary is valid when the two teams
  have equal (empty) states.
- **Collisions.** MED never lets robots meet. If an algorithm *may* let robots pass each other,
  nothing in Theorem 5 changes.
- **Priority.** The "if" half of Corollary 6 is implied, conditionally, by the positive half of
  an unrefereed 2026 preprint (Remark 7). The conditions are that its proofs are correct and
  that the shortest-arc extremality holds in general. We did not check its proofs. Our proof is
  independent and short.
- **Q1.** Propositions 3 and 4 are rigorous but partial. Section 4.2's "why indistinguishability
  fails" is an explanation of the barrier, not a theorem that no impossibility proof exists.
- **A disagreement in the sources.** The *Encyclopedia* says no ASYNC approximate algorithm
  exists, which contradicts the TCS Theorem 4 (ASYNC). We did not check the ASYNC proof of
  Theorem 4.

## 7. What remains open

1. **Q1 proper:** oriented ring, oblivious, ASYNC, radius $v \ge 2d$, $d$ unknown. Is exact
   deployment possible? We lean towards "possible in principle" (Section 4.2, point 3), but
   have no algorithm. The natural sub-questions are:
   - neighbour-only views under SSYNC;
   - whether knowing $L$ alone, e.g. from the curvature of a circular rim, already suffices.
     Then the admissible values of $d$ form the discrete set $\{L/m\}$.
2. **Even $n$ without orientation:** do persistent memory, or lights, give exact deployment
   under SSYNC or ASYNC with unlimited visibility? The median framework reduces this to choosing
   one of the two middle residues stably.
3. **Odd $n$ without orientation and with limited visibility** (with $d$ known or not).
4. **FSYNC with non-rigid moves**, without orientation, even $n$.
5. **Per-configuration solvability for plain (not min-sum) deployment** with even $n$: which
   starts with a robot-free line of symmetry are solvable?

**Suggested survey-data corrections** (for the maintainers; we did not edit the data):

- `visibility: unlimited` → limited ($v \ge 2d$) for the `oriented` variant;
- the lower bound "impossible without orientation" → "for even $n$; possible for odd $n$ with
  unlimited visibility";
- drop "even with full memory" from the primer, or mark it unproven.
