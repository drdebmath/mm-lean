# Two luminous robots, common chirality, visibility 2: perpetual grid exploration under ASYNC

Survey problem `exploration-luminous`, variant `grid-async-perpetual-chirality-phi2`. The survey's open
question:

> Can two luminous robots with common chirality and $\varphi = 2$ explore a finite grid perpetually
> under ASYNC (or SSYNC)?

## Corrections applied

The referee report is `proof/grid-two-luminous-async-review.md`. All three claims hold, and every
requested change has been applied:
1. **Claim (0).** The TCS 2026 journal version is now cited, from the author copy
   (`https://sancy.iut.uca.fr/~durand/docs/TCS26.pdf`). Its Table 1 still has the transposed row
   (Sections 2 and 6). The fix to the survey's `optimality.agents` note is added (Section 7, item 4).
2. **Claim (A).** Step 1 of Theorem A is now an induction invariant ("positions have not changed since
   X's Look"). It also notes that the follower never changes colour (Section 4.1).
3. **Claim (B).** Theorem B (Section 4.2) has these fixes:
   - B1: the adversary's rule when no robot is enabled, and the equal-colour case in Lemma 1;
   - B2: a near-wall band of fixed width $D$, with the complete list of exits;
   - B3: explicit margins $R$ and $c_1$;
   - B4: crossings are horizontal or vertical, and what is visited before the first crossing.
4. **B5.** Section 7, item 1 is now restricted to crossings during which the robots stay within
   distance 2: Lemma 1 needs cohesion.

## 0. Status

- **The question as posed: yes, two robots with three colours.** The literature already contains this
  answer, as a sketch.
  - Bramas, Lafourcade and Devismes (TCS 2023), Section 7.2, turn their two-robot, three-colour algorithm
    $V^{one}_{32}$ into an ASYNC algorithm with $\varphi = 2$.
  - The survey's entry comes from Table 1 of Bramas et al. (SSS 2024). There the row "chirality yes,
    $\varphi = 2$, 3 robots, 2 colours, [6]" swaps the robot and colour counts of [6]. [6] has only one
    asynchronous algorithm, the variant of $V^{one}_{32}$, which uses **2 robots and 3 colours**
    (Section 2).
  - Nagahama, Ooshita and Inoue (IJNC 2022, Section 1.1) read [6] the same way: "two robots with
    $\varphi = 2$ ... in the SSYNC and ASYNC models".
- **Our verification (Theorem A).** The sketch in [6] is three sentences long. We wrote out an explicit
  sequential version: 2 robots, colours F, L and R, $\varphi = 2$, common chirality, exclusive.
  - It is model-checked exhaustively under ASYNC, with every interleaving of Look, Compute and Move,
    stale snapshots, every locally defined start and fair schedules. This covers every $m \times n$
    grid with $3 \le m, n \le 14$.
  - A proof covers all grids with at least 3 rows and 3 columns.
  - Confidence: high.
- **Colours (new, partial; Theorem B).** Two colours do not suffice under SSYNC, hence under ASYNC,
  for any algorithm in which the two robots never lose sight of each other ("cohesive" algorithms).
  This holds for exclusive robots, with $\varphi = 2$ and common chirality.
  - All known two-robot algorithms, ours included, are cohesive.
  - So for cohesive algorithms, three colours is exactly optimal.
  - Under FSYNC two colours do suffice ($V^{two}_{22}$ of [6]). The difference is the scheduler: an
    SSYNC adversary can serialise the robots in free space, and this erases the one bit that
    $V^{two}_{22}$ keeps in the distance between the robots.
  - Confidence: medium-high (the referee's rating; B1–B4 are now written out, but the rewritten near-wall argument has not been re-refereed).
- **Still open:** two robots with two colours, $\varphi = 2$, SSYNC or ASYNC, chirality, for
  algorithms that let the robots separate. One robot would serve as a marker at a wall while the
  other walks to a corner and back (Section 7).

## 1. Model

This is the model of Bramas et al. ([6] = TCS 2023, Section 2; [B24] = SSS 2024 / HAL hal-04620468,
Section 2), which is the model of the survey variant.

- **Grid.** A finite grid with $L$ lines and $C$ columns. Robots do not know $L$ or $C$. The papers
  require $L, C \ge n$, where $n$ is the number of robots.
- **Robots.** Robots are anonymous and run the same algorithm. Each has a light with a finite set
  $Cl$ of colours, and the light is its only persistent memory. Robots are *myopic*: a Look returns
  the subgraph induced by the nodes within distance $\varphi$, with the state of each node (empty, or
  the colour of the robot on it). Missing nodes beyond the boundary are visible as a *wall*.
  - In [6] the robots are also opaque; this is irrelevant for two robots.
  - [B24]'s two-robot discussion does not assume opacity.
- **Chirality.** With common chirality, the local view is the global view transformed by a rotation
  by a multiple of $\pi/2$ (no mirroring).
  - Robots are *self-inconsistent*: the rotation can differ at each Look.
  - A *well-defined* algorithm gives the same global move whatever the rotation. Impossibility
    results must also cover algorithms that are not well-defined; ours do (Section 4.2).
- **Exclusivity.** Two robots never occupy the same node. In [B24] an algorithm that allows this is
  "not well-defined". Algorithms are also required not to swap robots.
  - Nagahama et al. instead allow towers, with multiplicity visible (Section 6).
- **ASYNC ([B24], Section 2).** Each Look, Compute and Move is atomic, and at most one robot performs a
  phase at each instant.
  - The colour changes at the end of Compute. The move happens at Move, possibly long after the
    Look, so it may be based on a stale snapshot.
  - Moves are instantaneous, so **a robot is never seen on an edge**.
  - Schedules are fair: every robot is activated infinitely often.
  - SSYNC: a nonempty subset of robots performs a full atomic cycle. FSYNC: all robots do.
- **Initial configuration.** $Init(G)$ is chosen by the algorithm. A set of starts is *locally defined*
  if it contains every placement of a fixed local pattern. For $V^{one}_{32}$ the pattern is two
  adjacent robots: follower F, and leader L or R.
- **Perpetual exploration.** Every node is occupied infinitely often, in every fair execution from
  every initial configuration in $Init(G)$, on every grid that is large enough.

## 2. Literature

Sources read in full:
- [6]: HAL author version of TCS 977 (2023) 114162;
- [B24]: HAL hal-04620468, SSS 2024;
- Nagahama et al. 2022: IJNC 12(1).

Search: web search (extended mode) and Semantic Scholar forward citations of [6] (ICDCN 2021 DOI) and of
[B24], up to October 2026.

| paper | model | result | answers / implies? |
|---|---|---|---|
| Bramas, Lafourcade, Devismes, TCS 2023 [6] (ICDCN 2021) | FSYNC, exclusive, opaque, chirality | $V^{one}_{32}$: 2 robots, 3 colours, $\varphi=1$. $V^{two}_{22}$: 2 robots, 2 colours, $\varphi=2$. $V^{two}_{13}$. Lower bounds: 1 robot never suffices; 2 robots with 1 colour fail for any $\varphi$; at $\varphi=1$, 2 robots with 2 colours fail, and so do 3 robots with 1 colour. **Section 7.2**: "$V^{one}_{32}$ can be easily modified to work in the asynchronous model, yet using visibility range two. The leader moves iff the follower was its neighbour in its previous Look; the follower moves iff it sees the leader at distance two ... each move of the synchronous algorithm is emulated with exactly two moves." | **Answers the question: yes (2 robots, 3 colours, ASYNC, $\varphi=2$), as a sketch without proof.** |
| Bramas, Devismes, Durand, Lafourcade, Lamani, SSS 2024 [B24] | ASYNC, exclusive | No algorithm at $\varphi=1$ (any number of robots and colours). 3 oblivious robots fail at $\varphi=2$, even with chirality. $A_1$: 4 oblivious robots, chirality. $A_2$: 3 robots, 2 colours, no chirality. $A_3$: 3 oblivious robots, $\varphi=3$. Table 1 lists "[6]: chirality, $\varphi=2$, **3 robots, 2 colours**". | The Table 1 row transposes [6]'s 2 robots and 3 colours. This is the source of the survey's open question. |
| same authors, TCS 1082 (2026) 116072, journal version of [B24] (author copy `https://sancy.iut.uca.fr/~durand/docs/TCS26.pdf`; ScienceDirect refused access, and the referee read the author copy) | ASYNC | Same results as [B24]. Table 1 still lists "Yes, 2, **3 robots, 2 colours**, [12]", where [12] = [6], and the introduction repeats the sentence. No two-robot result is added. | **The transposition persists in the journal version.** |
| Nagahama, Ooshita, Inoue, IJNC 2022 | terminating, towers allowed, FSYNC/SSYNC/ASYNC | SSYNC/ASYNC, $\varphi=2$, chirality: 2 robots with 3 colours (Section 4.3.1), 3 robots with 2 colours (Section 4.3.3). The intro says [5]=[6] gives "two robots with $\varphi=2$ and six colors in the SSYNC and ASYNC models" (terminating). The lower bound for 2 colours is 2 robots. | Confirms that [6] contains a two-robot ASYNC algorithm with $\varphi=2$. Its terminating algorithm uses towers, so it does not answer the exclusive perpetual question. |
| Rauch et al., NETYS 2021 | FSYNC, no chirality | 2 robots never suffice without chirality | not about chirality; not read (no open copy) |
| Bramas, Devismes, Lafourcade, DAM 2025; "77 Shades of Grey" FUN 2026; ICDCN 2025 (triangular grids); ICDCS 2026 (obstacle avoidance); JPDC 2026 (luminous UCF); TCS 2026 (gathering of two-state robots); CANDARW 2025 (crash rings) | various | forward citations of [6]/[B24] | Titles, and for FUN 2026 the full text, show other problems (infinite grids, FSYNC 3D grids, triangular grids, gathering, rings). None addresses two robots under ASYNC on square grids. |

**Verdict.**
- The question as posed is answered positively by [6], Section 7.2: two robots, three colours, sketch
  only. Confidence high: the text is explicit, and Nagahama et al. read it the same way.
- The survey's "3 robots and 2 colours" comes from a transposition in [B24]'s Table 1, which is still
  present in the TCS 2026 journal version.
- We found no published result on **two robots with two colours** under SSYNC or ASYNC with
  $\varphi = 2$ and chirality, either positive or negative. Theorem B below is new as far as we can
  tell.
- We could not access Rauch et al. 2021. The TCS 2026 version was read by the referee: its Table 1
  and its introduction.

## 3. Method

- **Upper bound.**
  - We wrote the follower/leader caterpillar of [6] Section 7.2 as an explicit, rotation-equivariant
    rule function (`search/grid-async2/alg.py`).
  - We model-checked it with an exhaustive ASYNC model checker (`check.py`). A state has positions,
    colours, a phase per robot (ready / looked / computed) and the pending decision. Look, Compute and
    Move are separate atomic steps, one robot per step.
  - Perpetual exploration is checked by fair-cycle detection. For every node $u$ there must be no
    reachable strongly connected component that avoids $u$ and contains an action of each robot. A
    Look with a null decision counts as an action (a self-loop).
  - Then a proof for all grids.
- **Lower bound.** We use an adversary that runs the robots one at a time in free space. The free-space
  dynamics then has a unique translation cycle (a "star" argument on the three possible shapes of a
  visible pair at $\varphi = 2$). After that, an equivariance and finiteness argument near walls, in the
  style of [6] Theorem 3, with the gaps made explicit.

## 4. Results

### 4.1 Theorem A: two robots, three colours, $\varphi = 2$, ASYNC, chirality

**Algorithm $\mathcal{C}_3$.**
- Colours: F (follower), and L or R (leader).
- Start: any placement of a follower F adjacent to a leader coloured L or R (locally defined).
- Notation: $g$ is the leader's heading (from the follower to the leader). $\mathrm{side}(L,g)$ is
  $g$ turned left by a quarter turn, and $\mathrm{side}(R,g)$ is $g$ turned right. $\bar c$ is the
  other leader colour.

**Leader rules.** The leader acts only when the follower is adjacent. Let $s = \mathrm{side}(c,g)$, and
apply the first rule that matches:

| rule | condition | action |
|---|---|---|
| P | the node at $-s$ is missing (a wall on the non-turn side) | move $s$, colour $\bar c$ |
| S | the node at $g$ exists | move $g$ |
| T | the node at $g$ is missing, the node at $s$ exists | move $s$ |
| C | the nodes at $g$ and $s$ are missing (corner) | move $-s$, colour $\bar c$ |

**Follower rule.** The follower never changes colour. It acts only when it sees the leader at
distance 2, and it moves onto the leader's previous node:
- **Straight.** If the leader is at $2g$, move $g$.
- **Diagonal.** If the leader is at $a+b$ ($a \perp b$, unit vectors), move $g \in \{a, b\}$, where $g$
  is the unique ordering $(g, o)$ such that either
  - $\mathrm{side}(k,g) = o$ and the node at $2g$ is missing (after T or C), or
  - $\mathrm{side}(\bar k,g) = o$ and the node at $-o$ is missing (after P),

  where $k$ is the leader's colour.

The rules use only relative vectors and quarter turns, so the algorithm is well-defined
(rotation-equivariant). This is also re-checked on every reachable view.

**Theorem A.** On every grid with at least 3 rows and 3 columns, from every start in which the leader
(colour L or R) is adjacent to the follower (colour F), every fair ASYNC execution of
$\mathcal{C}_3$:
- is exclusive (no two robots on one node, and no swap);
- visits every node infinitely often.

The same holds under SSYNC and FSYNC, which are special cases. $\mathcal{C}_3$ uses 2 robots and 3
colours. Two robots are necessary ([6] Theorem 1), and with two colours see Theorem B.

*Proof.*

**Step 1 (ASYNC reduces to the sequential execution).**
- Invariant: the robots are at distance 1 or 2.
- The leader's decision is non-null only when the follower is adjacent. The follower's decision is
  non-null only when the leader is at distance 2. So at most one robot is enabled in any configuration.
- **Colours.** Only the leader changes colour (rules P and C), and it does so while the follower is
  adjacent; an adjacent follower is idle whatever the leader's colour. The follower never changes
  colour, so a leader with the follower at distance 2 is idle whatever the follower's state.
- **Induction invariant.** At every time:
  - (I1) at most one robot has a pending non-null decision;
  - (I2) if robot X has one, then the positions have not changed since X's Look. The colours are the
    same as at X's Look, except possibly X's own colour (changed at X's Compute).
  - (I3) every pending decision of the other robot Y is null.
- **Base.** Initially no decision is pending.
- **Step.** Take the next atomic action.
  - *A Look by Y while X's decision is pending.* By (I2) Y sees the positions of X's Look, so X is
    enabled there. By the colour remark, Y's decision is null, so (I3) is kept.
  - *A Look when no non-null decision is pending.* The positions are those of a configuration with at
    most one enabled robot. So at most one new non-null decision is created, and (I1) and (I2) hold for
    it. Any other robot's earlier pending decision was null when taken; null decisions have no effect,
    so they cannot break (I1).
  - *X's Compute.* It changes only X's colour, so (I2) holds.
  - *X's Move.* It is applied to exactly the positions X saw. After it, no non-null decision is pending.
  - *Any action of Y.* It is null, by (I3).
- Hence every ASYNC execution is the deterministic sequential execution with stuttering, and fairness
  makes it progress. The referee's checker confirms (I1) under three colour-timing semantics: no
  reachable state, intermediate phases included, has both robots enabled.
- This is the argument of [B24] Theorem 1. Their "seq-enabled" condition is not needed in full here,
  because the robot that is not acting is idle whatever the actor's colour.

**Step 2 (the sequential execution sweeps the grid).** Call a configuration with an adjacent follower
behind the leader a *rest*. Write a rest as $(p, g, c)$ with $s = \mathrm{side}(c,g)$, and call it
*normal* if the node $p - s$ exists.

(a) *Normal rest, wall not ahead.*
- S moves the leader to $p+g$, and the follower steps onto $p$.
- The next rest $(p+g, g, c)$ is normal, since its line is the same.
- So the pair runs along its line to the wall, and the leader visits every node of the line.

(b) *Normal rest at the wall, the line $\ell + s$ exists.*
- T, then the follower (diagonal case "after T", where the node at $2g$ is missing).
- This gives the rest $(p+s, s, c)$. For it, $-\mathrm{side}(c,s) = g$ is a wall, so P fires: the
  leader moves $-g$ and takes colour $\bar c$. The follower follows (case "after P").
- Result: the normal rest $(p+s-g, -g, \bar c)$ with $\mathrm{side}(\bar c,-g) = s$.
- So the pair has moved to the next line $\ell + s$ and reversed. The sweep direction $s$ is
  unchanged, and the end node $p+s$ of the new line has been visited.

(c) *Normal rest at a corner (the line $\ell+s$ does not exist).*
- C: the leader moves $-s$ and takes colour $\bar c$, and the follower follows.
- In the rest $(p-s, -s, \bar c)$, the node at $g$ is a wall and $g = -\mathrm{side}(\bar c, -s)$, so P
  fires: move $-g$, colour back to $c$.
- Result: the normal rest $(p-s-g, -g, c)$ with $\mathrm{side}(c,-g) = -s$.
- So the pair has moved to line $\ell - s$, reversed, and **reversed the sweep direction**.

(d) *Non-normal rest.* This can occur only in the start.
- P fires at once, the follower follows, and the result is a normal rest: the new line is
  perpendicular to the old one, and the node $p-s$ now lies on the old line.

From any start, after at most one application of (d), the pair sweeps the parallel lines
$\ell_0, \ell_1, \dots, \ell_k$ one by one in direction $s$. Each line is run from wall to wall, by (a)
and (b). At the last line it reverses by (c) and sweeps back down to $\ell_0$, where (c) reverses
again. Every node is on some line, so every node is visited in every sweep, infinitely often.

**Well-definedness of the follower rule.** In each of (a) to (d), exactly one ordering in the diagonal
rule is consistent, provided the grid has at least 3 rows and 3 columns. With 2 rows or 2 columns,
both conditions can hold at once; the checker reports such a view. Uniqueness is what the model
checker's ambiguity test certifies on every reachable view. Each condition depends only on the walls
within distance 2, so the views on $3..14 \times 3..14$ grids include every view that occurs on larger
grids. $\square$

**Remark.** Every adjacent (F, L/R) placement already lies on a cycle of the sequential dynamics
(pre-period 0, `seqtrace.py`). There are four cycles: row sweeps and column sweeps, each in two
orientations.

### 4.2 Theorem B: two colours are not enough under SSYNC for cohesive algorithms

**Definition.** A two-robot algorithm is *cohesive* if in every SSYNC execution, on every grid, the
two robots are always within distance $\varphi$ of each other. Then they always see each other.

**Theorem B.** Let $\varphi = 2$ and assume common chirality, exclusivity, and two colours. No
cohesive two-robot algorithm explores every large grid perpetually under SSYNC. Hence none does under
ASYNC either.
- Moreover, the scheduler has an execution in which some node is **never** visited. So terminating
  exploration fails too.
- The theorem holds whatever $Init(G)$ is, and for algorithms that are not well-defined.

*Proof.*

**The adversary $P$.**
1. *Transformations.* For a view $V$ with trivial rotational stabiliser, $P$ picks the rotation that
   maps $V$ to a fixed canonical representative. The effective rule is then rotation-equivariant.
   Every view here contains the other robot at a nonzero offset (exclusive, cohesive), so every
   stabiliser is trivial.
2. *Free configurations.* Call a configuration *free* if neither robot sees a wall. There:
   - if the two robots have the same colour, activate both;
   - if no robot is enabled, activate both (two null cycles, which is fair);
   - if exactly one robot is enabled, activate both (the other performs a null cycle);
   - if both are enabled, activate only one: the robot of colour A if the pair is adjacent, the robot
     of colour B otherwise.
3. *All other configurations.* Activate both (an FSYNC step).

$P$ is deterministic and fair, and it commutes with rotations and translations of the configuration
together with the walls, because it depends only on views, colours and the shape of the pair.

**Lemma 1 (free dynamics).** Up to translation and rotation, a free configuration with one robot of
each colour is one of three shapes, by cohesion and exclusivity: *adj* (offset (1,0)), *diag* (1,1)
and *str2* (2,0).
- Each shape with distinct colours has trivial symmetry, so each has a canonical frame (A at the
  origin).
- A single move changes the offset by a unit vector and must keep the distance in $\{1, 2\}$. So the
  only transitions are adj–diag and adj–str2: a **star centred at adj**.
- Under $P$, in free configurations with **distinct** colours, every step is a move or a colour
  change by a single robot (or a null step). With **equal** colours, $P$ activates both robots; this
  case is (i) below.

Suppose the pair is free and *deep*: every node within distance 3 of the midpoint is at distance at
least 2 from the boundary. Then exactly one of the following holds.
- (i) A colour change happens. The colours become equal, the configuration is symmetric under the
  rotation by $\pi$ about the midpoint, and under $P$ it stays symmetric. The midpoint is fixed and
  both robots stay within distance 1 of it, so they never see a wall again: the execution is bounded
  forever.
- (ii) The pair runs a two-step cycle adj $\to X \to$ adj. Both $X$ and the two moves are fixed in
  adj's canonical frame (equivariance), so the composite is a fixed rigid motion $\rho$.
  - If $\rho$ is not a translation, or is the zero translation, the pair is bounded forever: four
    rotated copies of a translation sum to zero.
  - Otherwise the displacement and the colours are restored. Then both robots moved by the same unit
    vector $u$, fixed in adj's frame.
- (iii) A deadlock (no robot enabled): bounded forever.

So a deep free pair either stays in a bounded region forever, or travels straight in direction $u$
by one node every two steps. In the second case the pair carries **no information** beyond its
position: the shape, the colours and the direction relative to the frame are all fixed.

*Contrast with FSYNC.* Under FSYNC, $V^{two}_{22}$ travels with shape adj or str2. Each of these is a
one-shape cycle, and the choice between them is the bit.

**Arrivals.** Fix a large grid. A node is *deep* if it is at distance at least 6 from every wall. By
cohesion, a robot on a deep node belongs to a deep free pair.

A *crossing* is a maximal stretch of a straight free run (case (ii)) that contains a deep node.
- It ends when a robot first sees the wall ahead. Side walls are not in view: otherwise the pair
  would not be free.
- The configuration at that moment, the *arrival*, is the same for every crossing, up to rotation (by
  which wall) and translation along the wall. The reason: the run has period 2, advances one node per
  period, and the first moment the wall enters the view is a fixed phase at a fixed distance.

**Near walls (band of fixed width; B2).**
- Fix $D = 8$. The *band* of a wall $W$ is the set of configurations in which both robots are within
  distance $D$ of $W$.
- Let $\Sigma_W$ be the set of band configurations whose two robots are at distance more than $R$ from
  every other wall, taken up to translation along $W$. It is finite, by cohesion: an offset of size at
  most 2, two colours, and depths at most $D$.
- Under $P$, the dynamics inside $\Sigma_W$ is deterministic, with a translation along $W$ at each
  step. It is the same for every wall up to rotation (equivariance).
- Since $D \ge 6$, every configuration that contains a deep node is outside every band.

From the arrival (a fixed element $\alpha \in \Sigma_W$), follow the orbit while it stays in
$\Sigma_W$. Exactly one of the following happens.
- **(a) The orbit leaves the band.** Some robot gets farther than $D$ from $W$, while still at
  distance more than $R$ from the other walls. The pair is then free and at distance at least $D-2$
  from $W$.
  - If, in the orbit from that moment, the pair runs a translating free cycle (Lemma 1, (ii)) *away
    from $W$*, this is a crossing. It starts after a fixed number $k^* \le |\Sigma_W|$ of steps, at a
    fixed lateral shift $s^*$, and its direction is perpendicular to $W$.
  - Otherwise the free pair is bounded (Lemma 1 (i), (iii), or (ii) with a non-translation $\rho$),
    possibly just outside the band. It stays forever within constant distance of where it left: case
    (b).
  - Or it is a translating run *towards* $W$: it re-enters the band within 2 steps. Such short
    excursions to depth at most $D+2$ are simply part of the orbit. Let $\Sigma_W^+$ be the finite set
    of configurations with both robots within depth $D+2$, up to translation; we apply (b) and (c)
    to orbits in $\Sigma_W^+$.
  - Or it is a translating run *parallel* to $W$, at a fixed depth $d \le D + 2$: treat it as case (c).
    The run is free, but it stays within constant distance of $W$ and keeps the same lateral motion.
- **(b) The orbit is eventually periodic with drift $T_1 = 0$** (period $p_1$, pre-period at most
  $|\Sigma_W|$; free bounded orbits just outside the band count here). The pair stays forever within
  lateral distance $E := |\Sigma_W| + 2$ of $\alpha$, and exploration fails.
- **(c) The orbit is eventually periodic with drift $T_1 \neq 0$**, including free runs parallel to $W$.
  The pair moves along $W$ until it comes within $R$ of a side wall, a *corner region*. In the
  pre-period it moves at most $E$ laterally.

The states form a finite set, so in the free part as well: an orbit that never repeats must leave the
band (case (a)). Hence (a), (b) and (c) are exhaustive.

**Corner regions.**
- The configurations whose robots are within $R$ of two adjacent walls form a finite set $\Sigma_K$, up
  to the rotations that exchange corners. Its size depends on the algorithm and not on the grid.
- An entry from case (c) happens in at most $p_1 |T_1|$ phases (the side length modulo the period).
- From a corner region, the orbit either:
  - starts a crossing within lateral distance $c_0$ of the corner, with $c_0 \le R + |\Sigma_K|$;
  - enters a band orbit as above, at lateral offset at most $R + |\Sigma_K|$ from the corner;
  - or is bounded.

**Margins (B3).**
- Let $R := E + |s^*| + D + 10$. An arrival is *generic* if its lateral distance to both side walls
  exceeds $R$. Then the whole transient of at most $E$ lateral steps, and the departing crossing at
  shift $s^*$, stay at distance more than $D$ from the side walls, so the half-plane analysis applies
  verbatim.
- A non-generic arrival is within $R$ of a corner and is handled as a corner-region state.
- Set $c_0 := R + |\Sigma_K| + E$ and $c_1 := c_0 + |s^*| + D + 3$. Both are constants of the
  algorithm, independent of $m$ and $n$.

**Putting it together.**
- If the arrival on the right wall is at row $y$, the response (a) departs along row $y + s^*$ (with
  $s^*$ measured to the left of the incoming direction) back to the left wall.
- There the arrival is the rotation of the right-wall arrival by $\pi$, so the response shifts by
  $s^*$ to the left of the incoming direction, which is now $-s^*$ in global coordinates.
- So the rows alternate $y,\ y+s^*,\ y,\ \dots$. A crossing parallel to $W$, or a response of type (c),
  leads to crossings at offsets at most $c_0 + |s^*| + 6$ from some wall.

**Final count (B4).**
- Crossings are straight runs along a unit vector, so every crossing line is a row or a column.
- The crossing lines of the whole execution are:
  - the line $y_0$ of the first crossing, which depends on the initial configuration;
  - the line $y_0 + s^*$, which is parallel to $y_0$, so in the orientation of the first crossing;
  - lines, horizontal or vertical, within distance $c_1$ of a wall.

  The first two exist only while generic arrivals keep alternating. Any non-generic step leads to the
  third kind for ever after.
- **Before the first crossing**, the pair is either:
  - in some band or corner region, where every node is within distance $D + R$ of a wall; or
  - free and not deep: within distance 6 of a wall; or
  - free and deep but not translating, hence bounded forever (Lemma 1), within distance 3 of its
    initial midpoint.

  A pair that travels through deep nodes is, by definition, in a crossing.
- Each crossing covers a strip at most 3 nodes wide around its line.

Suppose both sides of the grid exceed $2(c_1 + D + R) + 20$. Choose a deep node $v$ such that:
- $v$ is at distance more than $c_1 + D + R + 3$ from every wall;
- $v$ is off the (at most two) strips around $y_0$ and $y_0 + s^*$;
- $v$ is at distance more than 3 from the initial midpoint.

Such a node exists, since these are a constant number of rows or columns and one ball. Then $v$ is
never visited. This rules out perpetual exploration, and terminating exploration as well. $\square$

**Remarks.**
- Cohesion is used in two places:
  - in Lemma 1, to restrict free shapes to the three of distance at most 2 and to keep a symmetric pair
    together;
  - in the finiteness of $\Sigma_W$ (the pair cannot split into a marker and a walker).
- The argument also needs exclusivity, or an additional rule for towers. A free tower has a view with
  full rotational stabiliser.
  - For well-defined algorithms a free tower can only change colours: it is stuck.
  - For algorithms that are not well-defined, $P$ sends the leaving robot back to the node it came
    from, which makes the cycle adj $\to$ tower $\to$ adj bounded.

  We have not written out the tower version in full (Section 6).
- With **three** colours, the free classes include adj{F,L}, adj{F,R}, ..., so two distinct free
  cycles exist. This is exactly how $\mathcal{C}_3$ carries its turn bit (the leader's colour).

## 5. Computer checks

Code is in `search/grid-async2/`; total CPU time was about 6 minutes on
one core.

- `alg.py` is the algorithm $\mathcal{C}_3$.
- `check.py lo hi` is the exhaustive ASYNC model checker. Results:
  - All $m \times n$ grids with $3 \le m, n \le 14$ (144 grids): no collision, no move off the grid,
    every reachable view rotation-equivariant, and no fair cycle avoiding a node. Start set: every
    adjacent (F, L/R) placement, in all orientations. State counts go from 288 (3×3) to 8736 (14×14).
  - Spot checks 15×16, 17×13 and 20×20 also pass (up to 18 240 states). `seqtrace.py` on 20×20,
    20×21 and 21×21 gives the same picture (4 covering cycles, pre-period 0).
  - $m = 2$ or $n = 2$: an ambiguous follower view is reported. The algorithm needs at least 3 rows
    and 3 columns.
- `mutant_test.py` checks that the checker is not vacuous. Two broken variants are rejected with
  unvisited nodes on 4×5 and 5×6: one without the corner rule C, and one where the leader also moves
  at distance 2.
- `seqtrace.py` checks the sequential dynamics on $3..9 \times 3..9$:
  - exactly one robot is enabled at every step;
  - there are 4 cycles, each visiting every node;
  - the pre-period is 0.
- Theorem B is a proof, not a computation. A small grid cannot test it, because its whole content is
  about deep nodes on large grids.

## 6. Caveats

- Theorem A needs at least 3 rows and 3 columns. [6] and [B24] state their algorithms for grids with
  at least $n = 2$ lines and columns; 2-wide grids would need special rules, as in [6] Fig. 22. This
  is not needed to answer the question.
- Our $\mathcal{C}_3$ follows the description in [6], Sections 4 and 7.2, but it is our own
  reconstruction. We did not check rule by rule that it coincides with the authors' animation.
- Theorem B is limited to cohesive algorithms, which includes every algorithm in the literature, and
  to the exclusive model. The tower variant (Nagahama et al.'s model) is sketched only.
- The 2026 TCS journal version of [B24] (author copy, read by the referee) keeps the transposed
  Table 1 row and adds no two-robot result.
- Theorem B has been refereed (`proof/grid-two-luminous-async-review.md`): proved in substance, and the
  presentation fixes B1–B4 are applied above. The corner step uses the finiteness of corner states up
  to the residue of the side length; the referee checked it.

## 7. What remains open

1. **Two colours, non-cohesive algorithms (SSYNC/ASYNC, $\varphi = 2$, chirality).**
   - Lemma 1 uses cohesion: a non-cohesive pair can move from str2 to distance 3, where each robot has
     an empty, fully symmetric view.
   - What Lemma 1 does show is limited to crossings during which the two robots stay within distance
     2. Such crossings carry no turn bit, for any two-colour algorithm.
   - A non-cohesive two-colour algorithm must therefore either cross free space with the robots
     separated, or recompute the bit at each wall from the global geometry.
   - The only mechanism we see: one robot stays as a marker near the wall while the other walks along
     the wall to a corner and back, measuring residues (for example the lateral position modulo 2, and
     the side length modulo 2).
   - Under SSYNC the separated robots cannot synchronise ("speed games" are excluded), and a lone
     robot near a wall has at most 4 distinguishable states (colour × depth 0/1). A short calculation
     shows that rules depending only on the lateral position modulo 2 fail for one parity of the side
     length. So a working scheme would need both residues within these 4 states.
   - We conjecture that two colours are impossible in general, but have no proof.
2. Two robots, two colours, $\varphi = 2$, SSYNC/ASYNC, **terminating** exploration, towers allowed
   (Nagahama et al.'s Table 1: lower bound 2, upper bound 3 robots). Theorem B settles the cohesive
   exclusive case. The general case is item 1.
3. Grids with 2 rows or 2 columns for $\mathcal{C}_3$ (special rules).
4. **Survey correction.** The `optimality` and `results` of `grid-async-perpetual-chirality-phi2` should
   record "2 robots, 3 colours [Bramas2023Chirality, Section 7.2]" instead of "3 robots, 2 colours".
   The note "as reported in Table 1 of [Bramas2026AsyncGrid]" should flag that table row (and the
   same row in the TCS 2026 version) as a transposition. The `optimality.agents` note ("two against
   three ... the exact number is open") should become "tight: two (2 robots with 3 colours,
   [Bramas2023Chirality] Section 7.2, verified)". The open question should then be restated as: can
   two colours suffice? It is answered negatively for cohesive algorithms (Theorem B).
