# Mutual visibility with two colours under non-rigid SSYNC: the algorithm *Shrink* collides; two colours suffice by another algorithm

Survey entry: `problems/mutual-visibility.json`, variant **lights-ssync-nonrigid** ("Lights, SSYNC,
non-rigid"). Its open question:

> Does the 2-colour algorithm work in non-rigid SSYNC without knowing $\delta$ [DiLuna2017Mutual]?

## Corrections applied

The referee report `proof/mutual-visibility-nonrigid-review.md` asked for corrections C1–C11, and
all of them are applied here:
- **C1:** the memory model is named in the survey's terms (internal light, FSTA).
- **C2:** the literature confidence is lowered to *medium*, and the weaknesses of
  Bhagat–Mukhopadhyaya's proofs are disclosed.
- **C3:** we explain why local termination matches the model.
- **C4:** the scope of the refutation is stated, and §4.2 is called a *refinement* of line 22.
- **C5:** §2.2 of Di Luna et al. is quoted in full, with "of robots with the same color".
- **C6:** the referee's aftermath is added. All four robots terminate with two robots on one point,
  so Mutual Visibility fails.
- **C7:** line 19 read literally is unsafe even in rigid SSYNC. We adopt the intended reading
  "closest to $v$", and §4.3 is fixed accordingly.
- **C8:** §4.4 relies only on the invariants of §3.2.1.
- **C9:** two facts used by §4.3 are now stated.
- **C10:** the SIROCCO 2019 paper assumes $n$ known.
- **C11:** the survey entry has no non-rigid movement assumption.

The referee's scripts are in `search/mutual-visibility-nonrigid/review/`: `replay.py`,
`aftermath.py` and `rigid_tie.py`.

## 0. Status (short)

- **The algorithm as written: no.** Algorithm 1 (*Shrink*) of Di Luna et al. does not solve Mutual
  Visibility under a non-rigid SSYNC scheduler.
  - Section 4.1 gives an explicit execution with four robots, verified in exact rational
    arithmetic. A single interrupted move makes two robots occupy the same point. Two rounds later
    all four robots have **terminated**, with two of them still on one point. So the task fails,
    whichever collisions one counts. The referee's `aftermath.py` checks this.
  - The execution works for every $\delta > 0$, because the configuration can be scaled. So
    knowing $\delta$ would not help the unchanged algorithm.
- **Scope of the refutation.** It refutes the conjecture of Di Luna et al. (Section 7) that Shrink
  "can be applied with no changes also to Non-Rigid SSynch robots" for Algorithm 1 as written,
  with "any edge" (line 22) resolved in one of two ways:
  - by the robot's local view, under a frame chosen by the adversary;
  - by the nearest-midpoint rule, which is the rule the same paper uses in its Algorithm 2.

  It does not refute the reading "*some* resolution of 'any edge' works". The refinement of
  Section 4.2 is a candidate for that reading.
- **A refinement of line 22 removes this collision.** It forbids one edge choice (Section 4.2).
  With line 19 read as intended ("closest to $v$"; see C7 and Section 1), the refined algorithm
  keeps every safety invariant of the rigid proof under non-rigid moves with $\delta$ unknown (proof
  sketch, Section 4.3).
- **Liveness of the refined algorithm is open.** We reduce it to one statement (Section 4.4). We
  ran 120-digit simulations with an adversary that interrupts every move as early as allowed. They
  found no execution that fails to terminate (Section 5).
- **The colour question is answered by the literature, positively.** The answer is that 2 colours
  suffice in non-rigid SSYNC with $\delta$ unknown and $n$ unknown. Two sources:
  - Bhagat and Mukhopadhyaya (FAW 2019; arXiv 1708.02825) solve terminating, collision-free mutual
    visibility in exactly this model. Their robots have **1 bit of internal persistent memory**
    (FSTATE) and no visible light. In the survey's terms, this is a 2-colour *internal light*
    (FSTA) algorithm whose initial value is 0 everywhere, matching all lights *Off*. It is
    therefore also a 2-colour full-light algorithm, since in Di Luna's model a robot sees its own
    light. So 2 colours suffice.
  - Their proofs are thin in places (Section 6), so our confidence in this source is *medium*.
  - Sharma, Busch and Mukhopadhyay (ALGOSENSORS 2015) claim 2 colours for SSYNC and ASYNC, rigid
    and non-rigid. We could read only the abstract, so whether their robots know $\delta$ is not
    confirmed.

  The survey entry's summary ("3 colours suffice in SSYNC, and 2 if $\delta$ or $n$ is known") is
  therefore out of date.

Confidence:
- The collision and the failure of the task: **high**. It is an explicit exact computation, checked
  by hand below and replayed independently by the referee.
- The refinement's safety: **medium–high**. It is a proof sketch that reuses Di Luna et al.'s
  invariants, under the intended reading of line 19.
- The literature verdict: **medium** for Bhagat–Mukhopadhyaya. We read the full text of arXiv v1,
  but their proofs have gaps (Section 6). **Low** for the exact model of Sharma et al. 2015, of
  which we read only the abstract.

## 1. The model

These definitions follow Di Luna, Flocchini, Gan Chaudhuri, Poloni, Santoro and Viglietta,
*Mutual visibility by luminous robots without collisions*, Information and Computation 254 (2017),
Sections 2.1–2.2.

- **Robots:** $n$ anonymous point robots in $\mathbb{R}^2$. Each has its own local frame: origin at
  itself, and its own orientation, unit and handedness. The adversary chooses the frames and may
  change them between cycles. There is no chirality and no axis agreement. The robots do not know
  $n$.
- **Visibility:** unlimited range, but **obstructed**. Robot $r$ sees $s$ if and only if no third
  robot lies on the closed segment $rs$.
- **Lights:** each robot has a persistent light with $c$ colours, visible to every robot that sees
  it, and to itself. Initially all lights show the same colour (*Off*). Apart from the light, the
  robots are oblivious.
- **Scheduler:** SSYNC. In each round the adversary activates a non-empty subset of the robots,
  fairly. The active robots Look at the same instant, compute, set their lights and Move, all
  before the next round.
- **Non-rigid moves:** there is a constant $\delta > 0$, chosen by the adversary once and for all
  and **not known** to the robots. A moving robot travels straight towards its destination. The
  adversary may stop it anywhere on the segment, provided it has travelled at least
  $\min(\delta, \text{length of the segment})$. The model with $\delta$ known is discussed separately
  (Section 6.4 of Di Luna et al.).
- **Task (Mutual Visibility):** from any configuration of distinct points, reach in finite time a
  configuration with $n$ distinct positions and no three robots collinear, and then **terminate**.
  This must hold whatever the adversary does: activations, frames and $\delta$.
- **Collisions.** Section 2.2 says, in full: "collision avoidance of robots with the same color is a
  requirement for any solution protocol". The title, the abstract and Theorems 1.1/1.2 claim
  solutions "without collisions", with no qualifier. The execution of Section 4.1 violates the
  theorems' standard. Its continuation makes the qualifier irrelevant, because the robots terminate
  with two of them on one point.
- **Initial configuration:** arbitrary, with distinct positions, chosen by the adversary.

**Algorithm 1 (*Shrink*), as published** (colours *Off* and *Vertex*). We use $r^*$ for the active
robot, $V$ for the set of robots it sees (itself included), and $H$ for the convex hull of $V$.
- Line 4: if $|V| = 3$ and $H$ is a segment, move orthogonally to $H$ by any positive amount.
- Lines 7–21: if $r^*$ is a (strict) vertex of $H$:
  - set its light to *Vertex*;
  - if every robot in $V$ shows *Vertex*, terminate;
  - otherwise, if $|V| > 2$, let $a$ and $b$ be its ccw and cw neighbours on $H$, in its own frame
    with $r^*$ at the origin. Start with $u = a/2$ and $\gamma = 1/2$.
  - For every other visible robot $r = \alpha a + \beta b$: if $\alpha+\beta < \gamma$, then
    $u \leftarrow r$ and $\gamma \leftarrow \alpha+\beta$. Else, if $\alpha+\beta = \gamma$ and $r$
    is closer to $b$ than $u$, then $u \leftarrow r$ (line 19; see the note below).
  - Then $v = \gamma b$, and the robot moves to $(u+v)/2$.
- Line 22: if every other robot in $V$ shows *Vertex* and $r^*$ is in the interior of $H$, move to
  "the midpoint of **any** edge of $H$".

**Note on line 19 (C7).** Read literally, with Euclidean distance to $b$, line 19 is unsafe even in
rigid SSYNC. The referee's `rigid_tie.py` builds the counterexample:
- $p=(0,0)$, $a=(10,0)$, $b=(4,4)$;
- two internal robots at level $1/4$: $u_1$, the foot of the perpendicular from $b$ to that level
  line, and $w=(u_1+v)/2$.

Activate only $p$, with a rigid move. Under the literal rule, $u=u_1$ and $p$ lands on $w$. The
triangle $pab$ is obtuse at $b$, so Euclidean distance to $b$ is not monotone along the
level-$\gamma$ line.

The intended reading, as in Fig. 1(a), is "closest to $v=\gamma b$ along the level-$\gamma$ line".
Under it, no robot at level $\gamma$ lies strictly between $u$ and $v$, and this collision
disappears. We regard the literal reading as a typo-level flaw of the paper, and **adopt the
intended reading** for Sections 4.2–4.4. The counterexample of Section 4.1 holds under both
readings: there $Q_1$ lies between $a/2$ and $b/2$ at parameter $4/5$.

We call $\alpha+\beta$ the *level* of a point with respect to the vertex $r^*$. The level-$1/2$
segment from $a/2$ to $b/2$ is the edge of $r^*$'s *movement region*, the grey triangle with
vertices $r^*$, $a/2$ and $b/2$ (Fig. 2 of the paper). The movement region contains the relative
interior of that edge.

## 2. The literature

### 2.1 Table

The last column says whether the paper answers the question or implies an answer, and why.

| Paper | Model | Result | Answers or implies? |
|---|---|---|---|
| Di Luna, Flocchini, Gan Chaudhuri, Poloni, Santoro, Viglietta, Inf. Comput. 254 (2017) 392–418 [DiLuna2017Mutual] (full text, local copy) | Points, obstructed visibility, lights, no chirality, $n$ unknown, collision-free, terminating | Thm 1.1: 2 colours in rigid SSYNC (*Shrink*), 3 in rigid ASYNC. Thm 1.2: non-rigid SSYNC with 3 colours (*Contain*); 2 colours if $\delta$ is known (§6.4, a *modified* Shrink in which the lone internal robot waits until the hull diameter is $<\delta$); 0 colours if $\delta$ and $n$ are known; 2 colours if $n$ is known (§6.5). Non-rigid ASYNC: 3 colours with one-axis agreement. §7 conjectures that Shrink works unchanged under non-rigid SSYNC. | It poses the question. Section 4 here shows the conjecture fails as stated. |
| Di Luna, Flocchini, Gan Chaudhuri, Santoro, Viglietta, SSS 2014 [DiLuna2014Robots] | Same | First announcement (6 colours SSYNC, 10 ASYNC) | Superseded by the journal version |
| Sharma, Busch, Mukhopadhyay, *Bounds on mutual visibility algorithms*, CCCG 2015 (full text, local copy) | FSYNC, rigid | Contain is $\Theta(n)$ rounds; Shrink is $\Omega(n^2)$; *Modified Shrink* with 3 colours is $O(n\log n)$ | No: FSYNC only |
| **Sharma, Busch, Mukhopadhyay, *Mutual visibility with an optimal number of colors*, ALGOSENSORS 2015, LNCS 9536, 196–210** (abstract only: LSU repository page; Springer full text inaccessible) | "semi-synchronous and asynchronous robots under both rigid and non-rigid moves", $n$ unknown, collision-free | Claims a **2-colour** algorithm, different from Shrink: "moves all the interior robots first to the boundary of the initial convex hull and then the robots in the boundary … to outside of the hull until all robots eventually become corners". | **Would answer the colour question** (2 colours in non-rigid SSYNC, even ASYNC) **if** $\delta$ is unknown there. Not verifiable: the abstract does not say whether $\delta$ is known, or whether there is axis agreement. Bhagat–Mukhopadhyaya (below) describe the result as "2 colors for semi-synchronous robots and for asynchronous robots under one axis agreement", which conflicts with the abstract's ASYNC claim. Silent on Shrink. |
| **Bhagat, Mukhopadhyaya, *Mutual visibility by robots with persistent memory*, FAW 2019, LNCS 11458** (arXiv 1708.02825, full text read) | Points, opaque, unlimited range, **SSYNC**, **non-rigid with $\delta$ unknown**, $n$ unknown, no axis agreement, no chirality, **1 bit of internal persistent memory (FSTATE)**, no visible light, collision-free, each robot terminates | Theorem 1: mutual visibility solved. A robot that is not strictly between two collinear robots ("terminal") terminates. Only the others move, by bounded amounts that create no new collinearity. The bit alternates two kinds of move, to break cyclic dependencies between lines of collinearity. | **Answers the colour question, yes (medium confidence).** A 1-bit FSTATE algorithm is a 2-colour internal-light (FSTA) algorithm, and hence a 2-colour full-light algorithm. The other robots' lights are never read. Same scheduler, the same non-rigidity with $\delta$ unknown, $n$ unknown, no chirality, collisions forbidden, termination required. The problem of Section 4.1 cannot arise there: a robot that is not between two collinear robots never moves. Silent on Shrink. The proofs are thin (Section 6). We read only arXiv v1, and the LNCS volume (11458) is not confirmed. |
| Bhagat, Mukhopadhyaya, SSS 2017, LNCS 10616 (abstract) | ASYNC, constrained mutual visibility (few moves per robot) | 7 colours | No |
| Bhagat, WALCOM 2020, *Optimum algorithm for the mutual visibility problem* (abstract via search) | Synchronous, 1 bit of persistent memory | 2 rounds | No: synchronous |
| Bhagat, Gan Chaudhuri, Mukhopadhyaya, SIROCCO 2019, *Mutual visibility for asynchronous robots* (search summary only) | ASYNC, FSTATE, apparently **$n$ known** | — | No: it assumes knowledge of $n$, according to the summary. Not verified, because the Springer page needs a login. |
| Sharma, Vaidyanathan, Trahan, Busch, Rai, SSS 2016; Sharma, Vaidyanathan, Trahan, Algorithms 14 (2021) | SSYNC rigid, 12 colours, $O(1)$ rounds; ASYNC, 47 colours, $O(1)$ epochs | Time-optimal, many colours | No |
| Aljohani, Sharma 2018; Poudel, Aljohani, Sharma, TCS 850 (2021) | Faults, compass or one axis | 3 colours | No |
| Alsaedi et al. (arXiv 2206.14423); Bose et al. (arXiv 2206.07416) | Fat robots | — | No; the first lists "non-rigid, SSYNC/ASYNC" as future work |
| Shukla, Maiti et al., arXiv 2610.04402 (2026) | SSYNC, non-rigid, $\delta$ unknown, common reference point, mobility faults | 12 colours | No: extra beacon; its related work only says Sharma et al. obtained "color-efficient solutions" |

Forward citations of Sharma et al. 2015: Semantic Scholar lists 44, and we scanned all their titles.
Those with arXiv versions were checked by full-text search for how they describe the paper. None
analyses Shrink under non-rigid moves, and none says whether Sharma et al. 2015 assume $\delta$
known.

### 2.2 Verdict

- **"Are two colours enough in non-rigid SSYNC with $\delta$ unknown?"** Yes, by Bhagat and
  Mukhopadhyaya (FAW 2019). Their model matches exactly, with 1 bit of internal memory: a 2-colour
  internal light, which is weaker than a 2-colour full light. Sharma et al. (ALGOSENSORS 2015) claim
  it as well. Confidence: **medium**. The reduction from bit to light is immediate, but their proofs
  have the gaps listed in Section 6.
- **"Does *the* 2-colour algorithm (Shrink) work unchanged?"** No paper addresses it. This report
  answers it negatively (Section 4.1).

### 2.3 What we could not access

- The full text of Sharma–Busch–Mukhopadhyay, ALGOSENSORS 2015. Springer is paywalled, the LSU
  repository has the abstract only, and there is no arXiv version.
- The full texts of Bhagat–Mukhopadhyaya SSS 2017, Bhagat WALCOM 2020 and Bhagat–Gan
  Chaudhuri–Mukhopadhyaya SIROCCO 2019.

## 3. The method

1. We read Shrink and its rigid correctness proof (Section 3 of Di Luna et al.). For each step of
   the proof we asked whether it uses that a move reaches its destination. Only two places do:
   - the progress argument ("a non-default move creates a new external robot");
   - line 22, the lone internal robot jumping onto an edge.

   In the rigid proof, line 22 is safe because the edge midpoint lies in no movement region. Under
   non-rigid moves, the internal robot can be stopped *on its way*. Its path may run along the edge
   of a vertex's movement region, which belongs to the region.
2. This suggests a tie. The internal robot $Q$ lies at level exactly $1/2$ with respect to a vertex
   $C$, and heads for the midpoint of an edge at $C$, along the level-$1/2$ segment. $C$'s own
   destination lies on that segment. We built such a configuration, reachable from a start with
   all lights *Off*, and checked it in exact rational arithmetic (`collision.py`).
3. For the patched algorithm, we re-ran the safety invariants under non-rigid moves (Section 4.3)
   and isolated what liveness needs (Section 4.4).
4. We simulated Shrink, as published with random edge choices, under several non-rigid
   adversaries. This gives evidence on liveness and exposes artefacts of floating-point arithmetic
   (Section 5).

## 4. The result

### 4.1 Theorem (Shrink does not solve Mutual Visibility under non-rigid SSYNC)

For every $\delta > 0$ there is an execution of Algorithm 1, under a non-rigid SSYNC scheduler with
that $\delta$, in which:
- two robots collide;
- all robots then terminate while two of them still share a point.

The execution has four robots, with all lights *Off* and distinct positions initially. The internal
robot's "any edge" choice is resolved through its local frame, or by the rule "nearest edge
midpoint". The adversary interrupts exactly one move.

*Proof (explicit execution).* Start with
$$C=(0,0),\quad A=(10,0),\quad B=(3,9),\quad Q=\tfrac38 C+\tfrac{11}{40}A+\tfrac{7}{20}B=\bigl(\tfrac{19}{5},\tfrac{63}{20}\bigr).$$

**Round 0.** The adversary activates $C$, $A$ and $B$, and does not interrupt them.
- Each of them is a strict vertex, sets *Vertex*, and sees $Q$ (*Off*), so it does not terminate.
- The level of $Q$ is
  - $1-\tfrac38=\tfrac58$ with respect to $C$;
  - $1-\tfrac{11}{40}=\tfrac{29}{40}$ with respect to $A$;
  - $1-\tfrac{7}{20}=\tfrac{13}{20}$ with respect to $B$.

  All three exceed $1/2$, so each vertex makes the default move to $(2P+P'+P'')/4$. This gives
  $$C_1=\bigl(\tfrac{13}{4},\tfrac94\bigr),\quad A_1=\bigl(\tfrac{23}{4},\tfrac94\bigr),\quad B_1=\bigl(4,\tfrac92\bigr),\quad Q_1=Q.$$
- In the new triangle, $Q_1 = \tfrac12 C_1+\tfrac1{10}A_1+\tfrac25 B_1$. So $Q_1$ is interior: it is
  the lone internal robot, and all the others show *Vertex*.

**Round 1.** The adversary activates $C_1$ and $Q_1$.
- **$Q_1$** executes line 22 and heads for the midpoint of edge $C_1B_1$:
  $$M=\bigl(\tfrac{29}{8},\tfrac{27}{8}\bigr).$$
  This edge is chosen when $Q$'s local frame makes it the "any edge" selected. It is also the
  nearest edge midpoint: the squared distances from $Q_1$ to the three midpoints are
  $\tfrac{13}{160}$, $\tfrac{193}{160}$ and $\tfrac{13}{10}$.
- **$C_1$:** the adversary gives $C_1$ the handedness in which $a=A_1-C_1=(\tfrac52,0)$ (ccw) and
  $b=B_1-C_1=(\tfrac34,\tfrac94)$ (cw). Then $Q_1-C_1=(\tfrac{11}{20},\tfrac{9}{10})=\tfrac1{10}a+\tfrac25 b$,
  so its level is exactly $\tfrac12=\gamma$. Line 16 does not fire, and line 19 does:
  $$|Q_1-B_1|^2=\tfrac{149}{80} < \tfrac{85}{16}=|(A_1+C_1)/2-B_1|^2.$$
  So $u=Q_1$ and $v=b/2$, that is, the point $M$. The destination of $C_1$ is
  $$\tfrac{u+v}{2}=\tfrac{Q_1+M}{2}=\bigl(\tfrac{297}{80},\tfrac{261}{80}\bigr).$$
- The adversary does not interrupt $C_1$. It interrupts $Q_1$ after half of its path, also at
  $(Q_1+M)/2$. This is legal whenever $\delta\le |Q_1M|/2=\sqrt{13/640}\approx 0.1425$.

At the start of round 2, $C$ and $Q$ occupy the same point $(\tfrac{297}{80},\tfrac{261}{80})$.

**Aftermath (C6; the referee's `aftermath.py`).**
- **Round 2:** the adversary activates $Q$ alone. $Q$ is now at a hull vertex, the point it shares
  with $C$. It sets *Vertex*, sees only *Vertex* lights, and terminates.
- **Round 3:** the adversary activates $C$, $A$ and $B$. Each of them sees only *Vertex* lights and
  terminates.

All four robots have terminated with only three distinct positions. Mutual Visibility requires $n$
distinct positions, so it is not solved. This holds whether or not a robot sees a robot on its own
point, and whether or not collisions between robots of different colours are tolerated.

**Any $\delta$.** Algorithm 1 is invariant under similarities: it uses only levels, the tie rule's
comparison of distances, and midpoints. So multiplying all initial coordinates by
$\max(1,\delta/0.1425)$ gives the same execution, scaled, for any $\delta$. $\square$

**Remarks.**
- In the rigid model the same rounds are harmless: $Q$ lands at $M$ and $C$ at $(Q_1+M)/2 \neq M$.
  The collision exists only because $Q$'s path runs along the opposite edge of $C$'s movement
  region. That edge belongs to the region (Section 3.2.1 of the paper), and a non-rigid scheduler
  can stop $Q$ on it.
- The two robots that collide have different colours (*Vertex* and *Off*). The qualifier "of robots
  with the same color" in §2.2 of the paper does not rescue the algorithm, because of the aftermath
  above.
- **Scope (C4).** Line 22 is a designer's choice: the model is deterministic, and the rigid proof
  holds for every choice. The theorem refutes the conjecture for Algorithm 1 with line 22 resolved
  by the robot's local view, under an adversarial frame, or by the nearest-midpoint rule. The
  nearest-midpoint rule is the one the paper uses in Algorithm 2 (line 41; p. 26). The theorem does
  not refute the reading "some resolution of line 22 works". The refinement of Section 4.2 is such a
  resolution.
- The adversary needs the handedness of $C_1$ stated above. With the other handedness, $Q$ would
  have to head for $\mathrm{mid}(C_1A_1)$ instead.
- The tie rule is not essential. If $Q$ lies on the level-$1/2$ segment and is *not* closer to $b$
  than $a/2$, then $u=a/2$. $C$ then heads for the midpoint of the level-$1/2$ segment, which lies
  on $Q$'s path whenever $Q$ is on the $a$-side of it. The same collision follows.
- **Knowing $\delta$ does not help the unchanged algorithm**, since the algorithm never reads
  $\delta$. Di Luna et al.'s Section 6.4 algorithm avoids this collision because it *changes*
  line 22: the robot waits until the hull diameter is below $\delta$.

### 4.2 A refinement of line 22 ("the patch")

This is a *refinement* of line 22, a particular resolution of "any edge", not a change of
Algorithm 1. If its liveness were proved, the conjecture would hold in the reading "some
resolution of line 22 works" (C4).

Resolve line 22 as follows: move to the midpoint of an edge $e$ of $H$ such that no endpoint $c$ of $e$ has
$r^*$ on its *level-$1/2$ segment*. That segment joins the midpoints of $c$'s two hull edges, and
is computed from $c$'s two hull neighbours.

**Such an edge always exists.**
- The movement regions of distinct vertices are disjoint (Section 3.2.1 of the paper).
- Each region contains the relative interior of its level-$1/2$ segment.
- An interior point $r^*$ lies on no endpoint of such a segment, because those endpoints are edge
  midpoints on the boundary.

So $r^*$ lies on the level-$1/2$ segment of **at most one** vertex $c$. The hull has at least three
vertices, so at least one edge is not incident to $c$. The test is local: $r^*$ sees all vertices,
because it is the lone internal robot.

### 4.3 Safety of the refined algorithm under non-rigid SSYNC, $\delta$ unknown (proof sketch)

**Standing assumption (C7).** Line 19 is read as intended: among the robots at the minimum level
$\gamma$, $u$ is the one closest to $v=\gamma b$ along the level-$\gamma$ line. Hence **no robot at
level $\gamma$ lies strictly between $u$ and $v$**. Under the literal Euclidean reading even the rigid
proof fails (Section 1, note on line 19). Items 2–4 below use this assumption.

**Two facts used throughout (C9).**
- **Line 22 fires only for a unique internal robot, visible to every vertex.** By "*Vertex* ⇒ strict
  vertex" (items 2–3), a second internal robot, or a robot on an edge, would show *Off* and be
  visible to an internal robot. So line 22 could not fire.
- **Only end-of-round positions matter in SSYNC** (§2.1 of the paper: moves are atomic and
  instantaneous). Crossing paths are not collisions; only coinciding endpoints are.

We go through the invariants of Section 3.2.1 of the paper. Each one rested on the *destination*
lying in the robot's movement region. Each holds for every point of the path, because the path is a
segment from the robot to its destination, and both lie in the convex movement region.

1. **The collinear phase (line 4)** moves a robot "by any positive amount". An interrupted move is
   such a move.
2. **A vertex stays a vertex.** Let a vertex $p$ stop at level $\lambda\le\gamma$. If
   $\lambda<\gamma$, every other robot is at level $\ge\gamma>\lambda$, or lies in another
   (disjoint) movement region at level $>1/2$, so $p$ is strictly separated from them. If
   $\lambda=\gamma$, the move was complete, and $p$ lands strictly between $u$ and $v$ on the
   level-$\gamma$ line. By the standing assumption, no other robot lies on the open segment from $p$
   to $v$, and none lies below the line. So $p$ is a strict vertex. This is the rigid argument, which
   needs the intended reading of line 19.
3. **The hull never grows, vertex moves never collide, and the cyclic order is kept.** All
   positions stay in the disjoint movement regions, as in the rigid case. Within its own region, a
   vertex's endpoint never coincides with an internal robot at level $\gamma$: when $\lambda<\gamma$ it
   is below every such robot, and when $\lambda=\gamma$ it lies strictly between $u$ and $v$, where by
   the standing assumption no robot is. Under the literal reading this fails (`rigid_tie.py`).
4. **The lone internal robot $Q$ (line 22) collides with no vertex robot $c$.** Let $\gamma_c$ be
   $c$'s minimum level. $Q$ is visible to $c$, so $\mathrm{level}_c(Q) \ge \gamma_c$. Every point of
   $c$'s path has level $\le\gamma_c$, with equality only at its destination $d_c$. Every point of
   $Q$'s path has level between $\mathrm{level}_c(Q)$ and $\mathrm{level}_c(m)$, where $m$ is the
   chosen edge midpoint. Also $\mathrm{level}_c(m)\ge 1/2$, and $\mathrm{level}_c(m)\ge 1$ unless the
   edge is incident to $c$. So the two paths can meet only at level $\gamma_c$. There are three
   cases:
   - **$Q$'s path has level exactly $\gamma_c$ only at $Q$ itself.** Then $d_c\neq Q$. If $u=Q$,
     then $d_c$ is the midpoint of $Q$ and $v$, and $v\ne Q$ because $Q$ is interior. If $u\ne Q$, then
     $Q$ is at level $\gamma_c$ but not strictly between $u$ and $v$ (standing assumption), while $d_c$
     is strictly between them.
   - **The whole path has level $\gamma_c$.** This requires
     $\mathrm{level}_c(Q)=\mathrm{level}_c(m)=\gamma_c=1/2$, with the edge incident to $c$. That is
     exactly the case the patch excludes.
   - **$\gamma_c = 1/2$, and $Q$ is at level $>1/2$ and heads to an edge incident to $c$.** Then the
     path reaches level $1/2$ only at $m$. $d_c$ is not $m$: it is the midpoint between $u$, at
     level $1/2$, and the point $b/2$, which is $m$ itself.
5. **No premature termination.** A vertex robot terminates only if every robot it sees shows
   *Vertex*. By items 2 and 3, a robot showing *Vertex* is a strict hull vertex, so it hides
   nothing (Section 3.2 of the paper).

### 4.4 What liveness needs (refined algorithm)

Suppose an execution never terminates. As in the rigid proof (Theorem 3.1 of the paper):
- The set $M$ of vertex robots eventually stops growing. All of them show *Vertex* from some time
  $T$ on.
- After $T$, no robot becomes external. The adjacency argument uses only that a vertex leaves its
  edge line, which any positive move does.
- If two or more robots are internal, none of them moves.

**If only finitely many moves are interrupted**, then a suffix of the execution is a rigid SSYNC
execution of the refined algorithm from a configuration satisfying the invariants. The rigid proof
then gives termination.

Theorem 3.1 is stated from a start with all lights *Off*. But its proof uses only the invariants of
§3.2.1, together with "*Vertex* ⇒ strict vertex" and the monotone growth of the vertex set. All of
these hold at the start of the suffix (C8). The refinement does not affect that proof, because the
rigid proof allows any edge at line 22.

So **non-termination forces infinitely many interrupted moves**, each of length $\ge\delta$, all
with $M$ and the internal robots fixed. Two kinds of interrupted move are possible:
- **interrupted default moves**;
- **interrupted non-default moves** towards an internal robot $c$, which pull the vertex towards
  the line through $c$ parallel to $ab$ by a factor at least $1-\delta/D$, where $D$ is the hull
  diameter.

**Interrupted default moves alone cannot recur forever.** Let $\Phi=\sum_i |p_i-p_{i+1}|^2$, summed
over the cyclic order of $M$. A simultaneous set of default moves $p_i\mapsto p_i+\lambda_i g_i/4$,
with $g_i=p_{i-1}+p_{i+1}-2p_i$ and $\lambda_i\in(0,1]$, changes $\Phi$ by at most
$-\sum_i\lambda_i|g_i|^2/4$. An interrupted move has $\lambda_i|g_i|/4\ge\delta$, so it lowers
$\Phi$ by at least $4\delta^2$.

Non-default moves can raise $\Phi$, and we have not found a potential that also controls them. A
complete liveness proof therefore needs to rule out an infinite interleaving of interrupted
non-default moves with the default moves of the neighbours. We believe this is true, but it is
**open**. The simulations in Section 5 support it.

## 5. Computer checks

Code: `search/mutual-visibility-nonrigid/`. The total CPU time was
about 6 minutes on one core.

- **`collision.py`** reproduces the execution of Section 4.1 with the simulator's own
  implementation of Shrink, in exact `Fraction` arithmetic. It prints `COLLISION: True` at the point
  $(297/80, 261/80)$.
- **`shrink_sim.py`** is Shrink as published, with random edge choice at line 22, random
  handedness, and random positive amounts at line 4. It runs under:
  - two activation patterns: a random subset each round, or every robot each round;
  - three movement adversaries: rigid; "early" (every move longer than $\delta$ is stopped at
    exactly $\delta$); "random" (stopped uniformly in $[\delta, L]$).

  Each round it checks for collisions, for a *Vertex* robot that is not a strict hull vertex, and
  for a robot that terminates while the configuration is not mutually visible.
  - **Families of starts:** random; collinear; grid points, which give many collinearities;
    centrally symmetric with a centre robot, which exercises line 22; triangles with many internal
    robots.
  - **Size:** $n=3$ to $8$, with $\delta$ from $10^{-3}$ to $1$.
- **Floating point** (EPS $=10^{-9}$, seeds 1 and 2): all rigid and "random" runs terminate. Under
  "early", the only failures are:
  - timeouts at $\delta=10^{-3}$, from slow progress. Every timed-out run we re-ran with a longer
    budget terminated: for example 5325, 2881 and 2798 rounds under full activation.
  - a few "violations" in near-degenerate configurations. All of them disappear in 120-digit
    arithmetic (`repro.py`, `hiprec.py`, `trace.py`). They came from the hull flattening to
    within $10^{-9}$ of a segment.
- **120-digit arithmetic (mpmath, EPS $=10^{-90}$):**
  - `hp_sweep.py`: 720 runs (5 families, $n=3,\dots,8$, two adversaries, two activation patterns,
    $\delta\in\{0.05,0.01\}$). **All terminate** with no safety violation. The "early" adversary
    took at most 248 rounds at $\delta=0.05$ and at most 1219 at $\delta=0.01$, which scales like
    $D/\delta$.
  - `hiprec.py`: 62 more runs (seeds 3 and 4) with an adversary that sends the lone internal robot towards the
    *farthest* edge midpoint and interrupts every move. All terminate.
- **Why the random simulations never collide.** The collision of Section 4.1 needs an exact tie,
  where $Q$ lies on a level-$1/2$ segment. Random runs hit such a tie with probability 0, which
  shows how the published proof's gap could go unnoticed.

## 6. Caveats

- **"Any edge".** Line 22 leaves the edge choice open, and the rigid proof is valid for every
  choice. Our collision needs a choice that can select an edge incident to the "tie" vertex. That
  holds for frame-dependent choices, where the adversary controls the frame, and for the rule
  "nearest midpoint". A similarity-invariant rule that never selects such an edge is exactly the
  patch of Section 4.2. Whether a fixed, natural rule such as "the longest edge" can always be
  trapped, we did not check.
- **The refinement's safety (Section 4.3)** is a proof sketch built on Di Luna et al.'s invariants.
  It assumes the intended reading of line 19: "closest to $v$". Under the literal reading, line 19
  is unsafe even in rigid SSYNC (C7). The refinement's liveness is open.
- **Bhagat–Mukhopadhyaya: unresolved points (C2).** We read arXiv v1 only. We could not access
  the FAW 2019 text, which may contain fuller proofs, and we could not confirm the LNCS volume
  (11458) independently. The referee found these weaknesses:
  - **Randomness.** Type-1 moves "randomly choose" a line of collinearity and a direction
    (§III.D). In the survey's deterministic model this must be read as an arbitrary choice, made by
    the adversary or through the frame. The proof of Lemma 2 does not use probability, so this
    reading is plausible, but it is a reading.
  - **Lemma 1, Case 1, is wrong as written.** It claims that the distance $d^k_{ij}$ decreases by at
    most $\tfrac{3}{34}d^k_{ij}$. But moving $r_i$ pivots the line $L_{ij}$, so $d^k_{ij}$ can change
    by about $\varepsilon|jk|/|ij|$. It is repairable through the area of the triangle: since
    $\sigma_i\le d^i_{jk}/34$, each robot changes the area by at most $1/34$ of it, and the quadratic
    term is at most $4/1156$ of the area.
  - **Lemma 1, Case 2** (triples that are not mutually visible) argues through a "contained
    triangle", but containment is not preserved once that triangle's vertices move.
  - **Lemma 2** (liveness, cycles of lines of collinearity) is informal.
  - **Our own check.** A moving robot might create a collinearity through a robot hidden behind a
    visible one. For one level of occlusion, a triangle-inequality argument shows that the bound on
    the displacement prevents this. We did not check deeper occlusions.

  Hence the confidence is *medium*.
- **Termination in Bhagat–Mukhopadhyaya matches the model (C3).** Their termination is local: a robot
  terminates when it is terminal, that is, not strictly between two collinear robots (§III.E). Di
  Luna's definition allows this: terminated robots stay still forever, and the configuration must
  have distinct positions and no three robots collinear. If every robot is terminal, no three are
  collinear, because the middle robot of a collinear triple is non-terminal.
- **The lower bound of 2 colours.** The survey cites Di Luna et al., Section 7, for "one colour does
  not suffice when $n$ is unknown and robots must terminate". That argument is informal (a footnote
  and a paragraph). A rule like Bhagat–Mukhopadhyaya's local termination shows that a robot need
  not *know* that the whole task is solved before it terminates. We did not re-examine whether one
  colour can be ruled out rigorously. This does not affect the answers here, which are upper bounds
  and a counterexample.

## 7. What remains open

1. **Liveness of patched Shrink** under non-rigid SSYNC with $\delta$ unknown (Section 4.4): rule
   out infinitely many interrupted non-default moves.
2. **The exact model of Sharma–Busch–Mukhopadhyay 2015**, which needs the full text. If it really
   covers non-rigid ASYNC with $\delta$ unknown and no axis agreement, it would also answer the
   survey's other open question, in variant `lights-async-one-axis`.
3. **Whether one colour suffices**, that is, whether the lower bound of 2 holds rigorously when
   termination is local.

**Suggested survey update** (for whoever edits the survey data; we did not edit it). In
`lights-ssync-nonrigid`:
- replace the summary by "2 colours suffice even with $\delta$ unknown [Bhagat–Mukhopadhyaya,
  FAW 2019, 1 bit of internal memory]; Shrink itself may collide under non-rigid moves";
- answer the open question: no for the algorithm as written, by the collision of Section 4.1;
- add [Sharma2015Optimal] as "claimed, model not verified";
- add the missing movement assumption `movement: non-rigid` (C11). The sibling variants list
  `movement: rigid`, but this one lists no movement assumption at all.
