# Crash-tolerant terminating ring exploration: how many colours do the $f+3$ robots need?

**Question** (variant of the survey's *"Rings, FSYNC, perpetual and terminating, up to $f$
crashes"*, and §6 of `proof/crash-terminating.md`):

> With $f+3$ robots on a ring and up to $f$ crashes, how many colours are needed to achieve
> *terminating* exploration?

**Answer in short.**

- **Main result (Theorem C below).** Let $k=f+3$ robots with $\kappa$ colours solve crash-tolerant
  terminating exploration under FSYNC with $\varphi=1$. Then necessarily
  $$2\kappa+1\le f+3 \text{ is impossible}, \qquad\text{i.e.}\qquad
  \boxed{c_T(f)\ \ge\ \left\lfloor\frac{f+2}{2}\right\rfloor+1}$$
  where $c_T(f)$ is the number of colours needed with $f+3$ robots.
  In particular **two colours do not suffice for any $f\ge 2$**; three colours do not suffice for
  any $f\ge 4$; four colours do not suffice for $f\ge 6$; and so on.
- For $f=0$ this recovers Theorem B of `proof/crash-terminating.md` (one colour is not enough);
  the new content is the extension to $\kappa>1$ and the resulting lower bound that grows with $f$.
- **The survey's question is therefore answered for $f\ge 2$**: with the minimum number of robots
  ($f+3$), the number of colours for *terminating* exploration is strictly larger than the number
  needed for *perpetual* exploration with $f+2$ robots, *provided* the latter can be done with two
  colours (which is itself open). So for $f\ge2$ the "additional colour" of
  [Ooshita2024Crash] is necessary, not merely sufficient.
- **The case $f=1$ (four robots, two colours, one crash) is still open.** We isolate the exact
  residual configuration in which our argument fails (Proposition D): it must be *two adjacent
  differently-coloured pairs separated by a long gap*.

Everything below is a mathematical argument; no search is used as a proof.

---

## 1. The model

We use the model of `proof/crash-terminating.md` and `proof/crash-colours.md` (both by the same
author), which follows [Ooshita2024Crash] §2 and [Ooshita2022Ring] §2. It is restated here so that
the report is self-contained.

- **Environment.** An anonymous, unoriented ring $G=(V,E)$ with $n$ nodes. Robots cannot recognise
  a direction ("clockwise"), have no identifiers, and do not know $n$.
- **Robots.** $k$ identical robots, each with a light that can show one of $\kappa$ colours; the
  light is the robots' only memory. Visibility $\varphi$: a robot sees the multiset of colours on
  every node within distance $\varphi$, together with its own colour. We treat $\varphi=1$ and
  allow strong multiplicity detection (nothing below uses it).
- **Cycle.** Look–Compute–Move. A robot's *view* is the triple
  $(\text{colour of the node on one side},\ \text{colour of its own node},\ \text{colour of the node
  on the other side})$; because the ring is unoriented the robot cannot tell which of its two
  views is "forward". The algorithm is a deterministic table indexed by views up to reflection: a
  rule with guard $(\varnothing,(X),Y)$ prescribes a new colour and a movement, and the movement
  "$\leftarrow$" ("$\rightarrow$") means *towards the $M_{-1}$ ($M_1$) column of the guard*. This is
  the convention of [Ooshita2022Ring]; it is consistent with the statement of [Ooshita2022Ring,
  §3.1] that in a G–W pair "the robot with color G moves against the other robot, and the robot
  with color W moves toward the other robot. This implies two robots move in the same direction."
  Consequently, **a robot whose actual view is the mirror of a guard obeys the mirrored
  movement**; this "reflection consistency" is used in Lemma E below.
- **Scheduler.** FSYNC: at every instant all robots execute one full cycle. A robot whose two
  views coincide (a *symmetric* view) cannot determine a direction, and the **adversary chooses
  that direction** (independently for each robot, at each step; see [Ooshita2024Crash] §2.1:
  "the scheduler can independently decide the direction regardless of any other movements").
  An FSYNC execution is also a legal SSYNC and ASYNC execution, so FSYNC impossibilities
  transfer.
- **Crashes.** At most $f$ robots crash, at any time (a crash may happen between two consecutive
  phases). A crashed robot never moves nor changes its colour again, remains visible, and looks
  exactly like a correct robot of the same colour. In particular a crashed robot is a *landmark
  that blocks and misleads*.
- **Initial configuration.** The algorithm chooses a fixed finite pattern $P$ (positions and
  colours); the algorithm must work on every ring with $n\ge n_0$ for some $n_0$ that the
  algorithm does not know. (Remark A.3 of `proof/crash-terminating.md` removes this restriction
  for $n$-dependent starts with finitely many colours; we do not need it.)
- **Terminating exploration.** Every node is visited, and from some time on no correct robot moves
  or changes colour.
- **Adversary.** We build one execution in which the algorithm fails: either some node is never
  visited, or the robots never stop. All crashes in our executions happen at a single instant
  $T$ that depends only on the algorithm and $P$ (not on $n$).

---

## 2. The literature

Sources read locally with `pdftotext`: `Ooshita2022Ring.pdf` (Ooshita–Tixeuil, Inf. Comput. 2022),
`Ooshita2024Crash.pdf` (Ooshita et al., OPODIS 2024), `Ooshita2025Colors.pdf` (Ooshita et al.,
CANDAR-W 2025). Quotations below are verbatim.

### 2.1 What the three papers say

**[Ooshita2022Ring]** (fault-free rings, $\varphi=1$, FSYNC):

> Theorem 3. In case of $\varphi=1$ and $k=2$, Algorithm 1 solves perpetual exploration from initial
> configurations $GW$ and $WG$ for $n\ge2$ in the FSYNC model.

Algorithm 1 is the two-colour G–W pair: rules `0GW : ∅ (G) W :: G, ←` and `0WG : ∅ (W) G :: W, →`.

> Theorem 8. In case of $\varphi=1$ and $k=2$, no algorithm solves terminating exploration in the
> FSYNC model. This holds even if robots can use an infinite number of colors.

> Theorem 9. In case of $\varphi=1$ and $k=3$, Algorithm 2 solves terminating exploration from
> initial configurations $WWW$, $GWW$, $WWG$, and $GWG$ for $n\ge3$ in the FSYNC model.

Algorithm 2 is the three-robot terminating algorithm quoted in full (its rules, and the reading of
the guards, are used in §5):

```
0GW : ∅ (G) W :: G, ←        0WW : ∅ (W) W :: G, ⊥
0WG : ∅ (W) G :: W, →        GWW : G (W) W :: W, ←
                            GWG : G (W) G :: W, ← ∨ →
```

Reading of the guards (needed because the paper's typography is ambiguous): the triple is
$(\text{left neighbour},\ \text{own node},\ \text{right neighbour})$; a parenthesised entry is the
robot itself. Thus `0WW` is "I am W, alone on my node, one neighbour is empty and the other holds
a W", and the guard `GWW` is "I am W alone on my node, one neighbour holds a G, the other holds a
W". With this reading the execution of Fig. 2 of the paper is exactly: $WWW\to GWG$ (the two outer
robots turn $G$ by rule `0WW`), then the G–W pair and the third $G$ move apart (rule `GWG` gives
the middle $W$ a symmetric view, so the scheduler picks its direction), the pair walks around the
ring while the third robot stays put, the pair "reaches $r_3$" from the other side, and the
execution terminates. **The G–W pair is the only travelling unit; the third robot is a landmark
used to detect the end of the lap.**

> Theorem 11. In case of $\varphi=1$, $k=3$, and $\kappa=2$, no universal algorithm exists with
> respect to terminating exploration in the FSYNC model.

The proof of Theorem 11 is instructive for us: it shows that any algorithm that solves terminating
exploration with three robots and two colours must contain a *pairing rule* `0WGX : ∅(W)G :: X, →`
(a $W$ that moves **towards** a $G$) or `0GWX : ∅(G)W :: X, →` (a $G$ that moves **towards** a
$W$), and that such a rule is *dangerous*: from the configuration $W\,G\,W$ both $W$'s move towards
the $G$ simultaneously, the two $W$'s form a tower, the three robots then behave like two robots,
and by the argument of Theorem 8 they cannot terminate.

**[Ooshita2024Crash]** (crashes, rings, FSYNC):

> Theorem 2. If the number of robots is smaller than $f+2$, the robots cannot achieve perpetual
> exploration regardless of the number of colors when at most $f$ robots crash.

Its Algorithm 1 solves perpetual exploration with $f+2$ robots and $3f+2$ colours (forward colours
$F_0..F_f$, backward colours $B_0..B_f$, spare colours $S_1..S_f$; a crashed forward or backward
robot is replaced by a robot of the next index, which is why each role needs its own colour).

Its §5 contains the question we attack:

> What is the minimum number of robots and colors to achieve terminating exploration? It is easy to
> observe that one additional robot with one additional color is sufficient to realize terminating
> exploration. The special robot just stops as a landmark, and other robots execute perpetual
> exploration from the landmark. Then, when the robots come back to the landmark from the opposite
> direction, they stop moving. The question is whether such an additional robot and/or an
> additional color is necessary for any $f$?

**[Ooshita2025Colors]** (crashes, rings, FSYNC, *perpetual* only): it gives the trade-offs
$(6f+3,1)$, $(4f+2,2)$, $(2f+2,O(\log f))$ and lists as open: "What is the minimum number of
robots required for a given number of colors, and what is the minimum number of colors required for
a given number of robots?" Nothing in it concerns termination.

### 2.2 What the survey and our own reports already contain

| Fact | Where |
|---|---|
| $f+2$ robots cannot do crash-tolerant **terminating** exploration (any colours, any $\varphi$, any scheduler) | `proof/crash-terminating.md`, Theorem A |
| $f+3$ robots with **one** colour cannot do crash-tolerant terminating exploration ($\varphi=1$, FSYNC) | `proof/crash-terminating.md`, Theorem B |
| $f+2$ oblivious robots cannot do crash-tolerant **perpetual** exploration | `proof/crash-colours.md` |
| the depth lemma for two robots of one colour in an empty arc | `proof/crash-colours.md` (used as Lemma D in `proof/crash-terminating.md`) |

### 2.3 Our own literature check (October 2026)

- OpenAlex: the 2024 OPODIS paper (`10.4230/LIPIcs.OPODIS.2024.12`) has **0** recorded citations;
  the 2025 CANDAR-W paper also 0. A full-text search for *crash / terminating / exploration /
  luminous / ring* over 2025–2026 returns only unrelated papers. A title search for *terminating
  exploration* after 2024 returns nothing on rings with crashes.
- arXiv API: queries for *("terminating exploration" AND "crash")*, *("crash-tolerant" AND
  "exploration" AND "ring")*, *("luminous robots" AND "crash")* all return **0** hits.
- **Could not access:** DBLP (bot check by Anubis), the Semantic Scholar API (HTTP 429, as in the
  earlier report), Google Scholar (not queried directly), Springer pages (login redirect). So a very
  late-2025/2026 proceedings paper could be missing; the previous report's check (same access gaps)
  reached the same conclusion.
- **Verdict (confidence ≈ 85%).** We found nothing that answers the colour question for
  terminating exploration with crashes. Theorem C below appears to be new. It rests on our own
  depth lemma, and its proof is a modification of the proof of Theorem B, so it inherits that
  lemma's (checked, but not independently refereed) status.

---

## 3. Method: the adversary's toolkit

We reuse three tools and add two. All of them are elementary; the depth lemma is the only
non-trivial one, and it is the one already proved in `proof/crash-colours.md`.

### 3.1 Lemma C (a lone robot can be confined)

> **Lemma C.** Let $r$ be a correct robot at node $p$, let $K$ be a set of crashed robots, and let
> $H=[\min(K\cup\{p\}),\max(K\cup\{p\})]$, $R=H$ widened by $\varphi+1$ on each side. Suppose that
> from now on no robot other than $r$ and those in $K$ ever comes within distance $\varphi$ of a
> node of $R$. Then there is an adversary rule for $r$'s symmetric moves under which $r$ stays in
> $R$ forever.

*Proof (as in `proof/crash-terminating.md`).* If $K\neq\emptyset$, let $\delta(v)$ be the distance
from $v$ to $[\min K,\max K]$. When $\delta(r)\ge\varphi+1$, $r$ sees no robot, so its view is
symmetric and the adversary moves it to the neighbour with smaller $\delta$. Hence
$\delta(r)\le\max(\delta(p),\varphi+1)$ always, and $r$ never leaves $R$. If $K=\emptyset$, $r$
always sees nobody, so its view is always symmetric and the adversary makes it oscillate between
$p$ and $p+1$. $\square$

### 3.2 Lemma D (the depth lemma: two robots of *one* colour cannot travel)

This is the only place where the number of colours enters the argument, and it is worth being
explicit about it: **Lemma D applies to two robots of the same colour**, i.e. to two robots that
share one rule of the algorithm's table.

> **Lemma D (depth lemma).** Let $I$ be an arc of $\ge 9$ nodes of the ring. Suppose two correct
> robots $b,c$ **of the same colour** are outside $I$ at some time, and every other robot is
> outside $I$ at all times. Under the adversary rule
> *"a correct robot with a symmetric view that decides to move is moved one step towards the
> nearer end of $I$"* (so that its depth strictly decreases; a robot outside $I$ may enter $I$ at
> depth 1 at either end, or stay outside),
> neither $b$ nor $c$ ever reaches **depth 5** in $I$, where the depth of a node of $I$ is its
> distance to the nearer end of $I$ (nodes outside $I$ have depth 0).

*Proof.* Because $b$ and $c$ have the same colour they have the same rule, and we may write $p$
for the decision taken on the deep view `1·0·1` ($S$ = stay, $B$ = move towards the other robot,
$A$ = move away from it).

*Two facts.* (i) A robot at depth $\ge2$ sees nothing but possibly its partner: every robot other
than $b,c$ is outside $I$, hence at distance $\ge2$ from a node of depth $\ge2$; so the view is
`1·0·0` (alone), `2·0·0` (the two robots share a node) or `1·0·1` (the partner is adjacent). The
first two views are symmetric, so the adversary may always send the robot one step shallower (or it
may stay). (ii) Robots at depth $\le1$ may move arbitrarily; we over-approximate them.

*Case $p\in\{S,B\}$.* A robot at depth $\ge2$ can only move to the depth of its partner (the
partner is adjacent, at depth $d\pm1$): with $B$ it moves towards the partner, and the partner,
seeing it, also moves towards it, so the two **swap places** and the multiset of the two depths
does not change; with $S$ nothing moves. Hence the only way to increase any depth is for a robot
at depth $\le1$ to move arbitrarily, which reaches depth at most 2. The depth never exceeds 2.

*Case $p=A$.* We prove the invariant $(J)$: *at most one of $b,c$ has depth $\ge3$, and every depth
is $\le4$.* $(J)$ holds initially (both are outside $I$). Suppose it holds at some time.

1. *How a robot gets deeper than 2.* A robot first reaches depth $\ge3$ only by a **push**: it is at
   depth $d\ge2$, the other robot is at $d-1$, and it moves away to $d+1$. If $d-1\ge2$, the other
   robot also has view `1·0·1` and also moves away, to $d-2$. If $d-1=1$, the other robot ends at
   depth $\le2$. And $d\ge4$ is impossible, since it would put both robots at depth $\ge3$,
   contradicting $(J)$. So a push leaves the pusher at depth $\le4$ and the other robot at depth
   $\le2$.
2. *The shallower robot stays shallow.* While one robot has depth $\ge3$, the other, at depth
   $\le2$, cannot get deeper than 2: from depth 2 it would need a push, which needs the deeper robot
   on its shallower side (impossible, the deeper robot has depth $\ge3$), or a $B$-move (excluded,
   $p=A$).
3. *The deeper robot cannot be pushed further.* A robot at depth 3 or 4 is pushed only if the other
   robot is adjacent on its shallower side; at depth 4 that would put the other robot at depth 3,
   which item 2 excludes. At depth 3 the push leads to depth 4, which is allowed. Otherwise this
   robot is alone, so it stays or moves shallower.
4. *No deep tower.* A tower at depth $\ge3$ would put both robots at depth $\ge3$.

Hence $(J)$ holds again after the round, and by induction the depth never exceeds 4. Since $|I|\ge9$
the middle node of $I$ has depth $\ge5$ and is never visited. $\square$

*Remark.* The proof uses only that $b$ and $c$ have the *same* rule (same colour) and that the
other robots stay out of $I$; the colours of the crashed robots are irrelevant. It was verified by
hand and by the two-sided abstraction `search/terminating/depth_sides.py` (see §7).

### 3.3 Lemma E (what can travel at all)

This lemma explains exactly why the one-colour proof cannot be repeated with two colours.

> **Lemma E.**
> (i) *Two correct robots of the same colour never travel together.* If they are adjacent and
> isolated, their views are mirror images of one another; since the table is reflection-consistent
> (§1) they receive mirror-image movements, so in each round they either both stay, or they move
> towards each other and swap, or they move apart. Their distance never stays constant while both
> move.
> (ii) *An adjacent differently-coloured pair ("G–W pair") does travel.* Write the pair as $G$ at
> $p$, $W$ at $p+1$. The $G$'s view is $\varnothing(G)W$ and the $W$'s view is $G(W)\varnothing$.
> The pair translates rigidly (both move one step in the same direction, keeping distance 1) iff the
> table contains a rule making the $G$ move **away** from the $W$ (guard $\varnothing(G)W$,
> movement "$\leftarrow$") and a rule making the $W$ move **towards** the $G$ (guard
> $\varnothing(W)G$, movement "$\rightarrow$"). If instead the $G$ moves towards the $W$, the two
> swap; if the $W$ moves away from the $G$, the pair splits.

*Proof.* Immediate from the definition of a view and from reflection consistency. For (i): the
guards $\varnothing(C)C$ and $C(C)\varnothing$ are mirror images and hence are matched by the same
rule, whose movement is mirrored. $\square$

**Consequence.** With two colours, a long empty arc can be crossed by a G–W pair; Lemma D says
nothing about it, because the two robots of the pair have *different* rules. This is precisely the
gap in Theorem B of `proof/crash-terminating.md`, which states: *"Two colours. Theorem B uses only
that two correct one-colour robots cannot travel. With two colours, two robots travel as a G–W
pair [Ooshita2022Ring], and the argument stops."*

### 3.4 Lemma F (two differently-coloured robots at distance $\ge2$ can be confined)

> **Lemma F.** Let $b,c$ be two correct robots with $\operatorname{dist}(b,c)\ge2$, such that no
> other robot is within distance 1 of $b$ or of $c$, and suppose that no other robot ever comes
> within distance 1 of them. Then the adversary can keep $b$ inside a set of two consecutive nodes
> and $c$ inside another such set, the two sets at distance $\ge2$, so that neither travels.

*Proof.* Say $b$ is at $p$ and $c$ at $q\ge p+2$. The view of $b$ at $p$ is symmetric ($c$ is at
distance 2 and invisible), so the adversary moves $b$ to $p-1$; the view of $b$ at $p-1$ is again
symmetric, so it moves it to $p-2$; at $p-2$ the view is symmetric and the adversary moves it back
to $p-1$, and so on: $b$ oscillates inside $\{p-2,p-1\}$. Symmetrically $c$ oscillates inside
$\{q+1,q+2\}$. The two sets are at distance $\ge4$, so the hypothesis "no other robot within
distance 1" is preserved and the induction closes. $\square$

---

## 4. The main theorem

> **Theorem C (colour lower bound for crash-tolerant terminating ring exploration).**
> Let $f\ge0$, $\kappa\ge1$, $k=f+3$. Fix an algorithm $\mathcal A$ with $k$ robots that uses at most
> $\kappa$ colours, started from a fixed pattern $P$, and suppose $\mathcal A$ is meant to solve
> crash-tolerant **terminating** exploration under FSYNC with $\varphi=1$ on every ring with
> $n\ge n_0$.
> If
> $$2\kappa+1\ \le\ f+3,$$
> then there is $N_0$ such that on every ring with $n\ge N_0$ some node is never visited (or the
> robots never stop). The bad execution has all $f$ crashes at one instant, and that instant
> depends only on $(\mathcal A,P)$, not on $n$. The same holds under SSYNC and ASYNC.

> **Corollary C.1.** If $c_T(f)$ denotes the number of colours needed (if any) for crash-tolerant
> terminating exploration with $f+3$ robots under FSYNC, $\varphi=1$, then
> $$c_T(f)\ \ge\ \left\lfloor\frac{f+2}{2}\right\rfloor+1 .$$
> In particular: $c_T(0)\ge2$ (recovering Theorem B of `proof/crash-terminating.md`),
> $c_T(1)\ge2$, $c_T(2),c_T(3)\ge3$, $c_T(4),c_T(5)\ge4$, $c_T(6),c_T(7)\ge5$, and so on.
> **Two colours do not suffice for any $f\ge2$.**

### 4.1 Proof

The proof is the proof of Theorem A and Theorem B of `proof/crash-terminating.md` with **one**
change: instead of keeping *any* two robots on the larger side of the gap, we keep **two robots of
the same colour**. The pigeonhole principle guarantees such a pair as soon as the larger side
contains $\kappa+1$ robots.

**Step 0 (notation).** Let $L$ be the span of the initial pattern $P$ on the line, and let $E_\infty$
be the fault-free execution of $\mathcal A$ from $P$ on the infinite line $\mathbb Z$; the adversary
resolves every symmetric move by a fixed rule, say "left". For a configuration of $E_\infty$, the
*diameter* is the distance between its leftmost and rightmost robot.

**Step 1 (the ring is the line, for a long time).** *Fact 1* of `proof/crash-terminating.md`:
as long as the diameter of the line configuration is at most $N-\varphi-2$, every robot's view on
the ring of $N$ nodes equals its view on the line, symmetric views coincide, and therefore the
fault-free ring execution equals $E_\infty$ taken modulo $N$.

**Step 2 (the diameter of $E_\infty$ is unbounded).** Suppose it stayed $\le D$ forever. On every
ring with $N\ge D+\varphi+2$ the fault-free ring execution would then be $E_\infty\bmod N$ forever.
If $E_\infty$ never freezes, the ring execution never freezes either, so terminating exploration
fails. If $E_\infty$ freezes at time $T'$, the visited set is contained in $[-T',L+T']$, so on
rings with $N>L+2T'+1$ some node is never visited. Either way $\mathcal A$ fails on all large
rings. Hence the diameter is unbounded, and there is a first time $T$ at which it exceeds
$(g-1)(k-1)$, where we take $g=12$.

**Step 3 (a long gap).** At time $T$ the $k$ robots occupy at most $k$ nodes of the line, with at
most $k-1$ gaps between consecutive occupied nodes, and the sum of these gaps is the diameter
$>(g-1)(k-1)$. Hence some two consecutive occupied nodes $x<y$ satisfy
$$y-x\ \ge\ g=12,$$
and no robot lies strictly between them. Put
$$\mathcal L=\{\text{robots at positions }\le x\},\qquad \mathcal R=\{\text{robots at positions }\ge y\}.$$
Both sets are non-empty, and $|\mathcal L|+|\mathcal R|=k=f+3$.
Also, at all times $\le T$ the diameter is at most $L+2T$.

Take $N\ge N_0:=L+2T+2g+2\varphi$. By Step 1 the fault-free ring execution equals $E_\infty\bmod
N$ up to time $T$. On the ring there are two empty arcs joining $\mathcal L$ to $\mathcal R$: the
*inner* arc $J$ between $x$ and $y$ (which has $y-x-1\ge11$ empty nodes) and the *outer* arc $W$
which goes the other way round the ring (which has at least
$N-(L+2T)-1\ge 2g+2\varphi-1=25$ empty nodes).

**Step 4 (the crash; the pigeonhole).** Since $|\mathcal L|+|\mathcal R|=k$ and
$$k=f+3\ \ge\ 2\kappa+1,$$
we have $\max(|\mathcal L|,|\mathcal R|)\ge\lceil k/2\rceil\ge\kappa+1$. Assume
$|\mathcal R|\ge\kappa+1$ (the other case is symmetric). Among the $\ge\kappa+1$ robots of
$\mathcal R$, **two have the same colour** (pigeonhole). Call them $b$ and $c$.

The adversary now, **at time $T$**, keeps $b$ and $c$ correct, keeps one arbitrary robot $a\in
\mathcal L$ correct, and **crashes all other robots**. The number of crashed robots is
$k-3=(f+3)-3=f$, as allowed.

**Step 5 (confinement).**

*(i) $a$ is confined.* Apply Lemma C to $a$ with $K$ = the crashed robots of $\mathcal L$. The
region $R_a$ is the hull of $K\cup\{a\}$ widened by $\varphi+1=2$ nodes on each side; since
$hull(K\cup\{a\})\subseteq(-\infty,x]$, the region $R_a$ extends at most **2 nodes into $J$** and at
most **2 nodes into $W$**, and nothing else. (If $\mathcal L=\{a\}$, then $K=\emptyset$ and $R_a$
is effectively a pair of adjacent nodes containing $a$.)

*(ii) $b,c$ are confined.* Let $J'=J$ minus its 2 nodes nearest $\mathcal L$, and $W'=W$ minus its 2
nodes nearest $\mathcal L$. Then
$$|J'|\ \ge\ (y-x-1)-2\ \ge\ 9,\qquad |W'|\ \ge\ 25-2\ \ge\ 9 .$$
The robots $b,c$ are outside $J'$ and $W'$ at time $T$ (they are in $\mathcal R$), and no other robot
is ever inside these arcs: the crashed robots never move and none of them lies in $J$ or $W$ (those
arcs are empty at time $T$), and $a$ will be confined to $R_a$, which meets $J$ only in the two
nodes $x+1,x+2$ and $W$ only in the two nodes adjacent to $p_1$; neither of these sets meets $J'$ or
$W'$. Since $b$ and $c$ have the **same colour**, Lemma D applies to $J'$ and to $W'$ separately
(the two applications are consistent because the arcs are disjoint and the adversary rule "one step
shallower" is well defined on each). Step (iii) verifies the confinement of $a$ simultaneously with
Lemma D's hypothesis, and yields
$$\text{neither $b$ nor $c$ ever reaches depth 5 in $J'$ or in $W'.}\tag{4.1}$$

*(iii) The joint invariant.* We prove by induction over rounds the following three statements, at
time $t$:
- $(H1)$ $a\in R_a$;
- $(H2)$ **Lemma D's invariant $(J)$ holds in each of the arcs $J'$ and $W'$**: inside each of
  these arcs every depth is $\le4$, and at most one of $b,c$ has depth $\ge3$ there. (If the two
  robots are in different arcs they cannot see each other, so each is alone in its arc and simply
  moves shallower; if they are in the same arc, $(J)$ is exactly the invariant of the proof of
  Lemma D.)
- $(H3)$ each of $b,c$ lies either in the span of $\mathcal R$, or in the first four nodes of $J'$
  counted from the $\mathcal R$-end, or in the first four nodes of $W'$ counted from the
  $\mathcal R$-end.

$(H2)$ and $(H3)$ hold at time $T$ (the robots are in the span of $\mathcal R$, at depth 0) and
$(H1)$ holds because Lemma C's rule applies from time $T$. Suppose all three hold at time $t$.
Then:

- **$(H2)$ at $t+1$.** The only robots inside $J'$ (resp. $W'$) are $b$ and $c$, and no other robot
  is within distance 1 of a node of depth $\ge2$ of these arcs (the crashed robots are outside the
  arcs, and $a\in R_a$ meets $J$ only in the nodes $x+1,x+2$, which are at distance $\ge2$ from the
  depth-2 nodes of $J'$). Hence the one-round analysis of the proof of Lemma D applies and
  reproduces $(J)$ at time $t+1$. (The analysis is exactly the four items of that proof: a robot
  only gets deeper than 2 by a *push*, a push leaves the pusher at depth $\le4$ and the other robot
  at depth $\le2$, the shallower robot cannot get deeper than 2 while the other is at depth $\ge3$,
  and no tower forms at depth $\ge3$.)
- **$(H3)$ at $t+1$.** A robot in the span of $\mathcal R$ can only step into the first node of $J'$
  or of $W'$ (depth 1). A robot at depth $d\le3$ of $J'$ can only reach depth $d+1\le4$. A robot at
  depth 4 cannot step towards the $\mathcal L$-end, because that node has depth 5, which $(H2)$
  forbids. So the set $\{y-1,y-2,y-3,y-4\}$ (resp. the first four nodes of $W'$) is closed under
  the adversary's moves, and $(H3)$ is preserved. In particular $b$ and $c$ never enter
  $\mathcal L$.
- **$(H1)$ at $t+1$.** There are two ways round the ring from $R_a$ to $\{b,c\}$. On the $J$-side,
  $R_a$ reaches at most $x+2$ while $b,c$ reach at least $y-4$, a distance of at least
  $y-x-6\ge6>1=\varphi$. On the $W$-side, $R_a$ occupies the two nodes of $W$ adjacent to $p_1$
  while $b,c$ occupy at most the first four nodes of $W$ after $p_k$, a distance of at least
  $|W|-2-4\ge25-6=19$. The crashed robots outside $K$ lie in the span of $\mathcal R$, which is at
  distance $\ge10$ from $R_a$ on the $J$-side and $\ge24$ on the $W$-side. So $a$ never sees $b$ or
  $c$; Lemma C's hypothesis for $a$ holds at time $t$, and $a$ stays in $R_a$ at time $t+1$.

The induction closes.

**Step 6 (counting).** Let $p_1\le p_2\le\cdots\le p_k$ be the positions of the robots on the
line at time $T$ (so $p_1\le x<y\le p_k$, and $p_1\ge -T$, $p_k\le L+T$). Up to time $T$ the ring
execution is $E_\infty\bmod N$, so the visited set up to time $T$ is contained in the image of the
interval $[-T,L+T]$, i.e. in $L+2T+1$ consecutive nodes of the ring.

After time $T$, by Step 5 the visited nodes are contained in
* the region $R_a$, which in ring coordinates is the interval that starts at $p_1-2$ and ends at
  $x+2$ (going forward through $p_1,\dots,x$); and
* the span of $\mathcal R$ together with the first four nodes of $J$ and of $W$ adjacent to it,
  i.e. the interval that starts at $y-4$ and ends at $p_k+4$.

Both pieces lie in the cyclic interval that starts at the second node of $W$ before $p_1$ and ends
at the fourth node of $W$ after $p_k$; since $[p_1,p_k]\subseteq[-T,L+T]$ and $p_1\ge -T$, the
total visited set up to the end of the execution is contained in the cyclic interval
$[-T-2,\ L+T+4]$, which has $L+2T+7$ nodes. Because
$$L+2T+7\ <\ L+2T+2g+2\varphi\ =\ N_0\ \le\ N,$$
some node of the ring is never visited. Terminating exploration fails. $\square$

### 4.2 Discussion

- **Why the pigeonhole is the whole story.** The proof uses the colours in exactly one place: to
  find *two robots of the same colour* on one side of the long gap, which is what makes Lemma D
  (and hence confinement) applicable. Everything else — Lemma C, the separation, the counting — is
  colour-free, as in Theorem A.
- **Comparison with Theorem B.** For $\kappa=1$ the condition $2\kappa+1\le f+3$ reads $3\le f+3$,
  i.e. it holds for every $f\ge0$, and Theorem C degenerates to Theorem B of
  `proof/crash-terminating.md` (for $f=0$ it is the classical fact that oblivious robots cannot
  do crash-tolerant terminating exploration on a ring). For $\kappa=2$ it reads $5\le f+3$, i.e.
  $f\ge2$: **this is the new content.**
- **Answer to [Ooshita2024Crash]'s question.** They ask whether an additional robot and/or an
  additional colour is necessary for any $f$. We already know the additional robot is necessary
  (Theorem A of `proof/crash-terminating.md`). Theorem C shows that **with the minimum number of
  robots, the additional colour is necessary for every $f\ge2$**, in the strong sense that the
  number of colours must grow at least linearly with $f$ (slope $1/2$), whereas the perpetual
  problem with $f+2$ robots needs at most $3f+2$ colours and — if it can be done at all with two
  colours — exactly 2.
- **What we do *not* prove.** We do not prove that $\lfloor(f+2)/2\rfloor+1$ colours *suffice*. The
  known upper bound is the (unproved) $f+3$ robots with $3f+3$ colours of [Ooshita2024Crash] §5,
  whose naive instantiation is known to fail (`proof/crash-terminating.md` §2 and §6). So for
  $f\ge2$ the colour complexity with $f+3$ robots is now bracketed by
  $$\left\lfloor\frac{f+2}{2}\right\rfloor+1\ \le\ c_T(f)\ \le\ 3f+3 .$$

---

## 5. The case $f=1$: exactly what is left

For $f=1$ we have $k=4$ and the condition $2\kappa+1\le f+3$ becomes $5\le4$, which is false. The
pigeonhole no longer guarantees a same-coloured pair on one side of the gap. Nevertheless most
configurations are still covered. We give the exact residue.

> **Proposition D (the $f=1$ case, modulo one configuration).** Let $\mathcal A$ be an algorithm with
> 4 robots and 2 colours that is meant to solve crash-tolerant terminating exploration under FSYNC
> with $\varphi=1$. Let $T$, $x$, $y$, $\mathcal L$, $\mathcal R$ be as in the proof of Theorem C
> (with $g=12$). Then, unless the configuration at time $T$ has the following shape,
> $\mathcal A$ fails on all large rings:
> $$|\mathcal L|=|\mathcal R|=2,\quad\text{and on each side the two robots are adjacent and have
> different colours.}$$
> In other words, the only configuration our argument cannot handle is **two adjacent G–W pairs
> separated by a long gap**.

*Proof.* We only have to redo Step 4. Write the four robots' colours on the line; the two sides of
the long gap have sizes $(|\mathcal L|,|\mathcal R|)\in\{(1,3),(2,2),(3,1)\}$.

- **$(1,3)$ or $(3,1)$.** The side with 3 robots contains two of the same colour (2 colours, 3
  robots). Keep those two correct, keep one robot of the other side correct, crash the fourth.
  Step 5 applies verbatim (Lemma D for the same-coloured pair, Lemma C for the lone robot). ✗ for
  the algorithm.
- **$(2,2)$ and one side has two robots of the same colour.** Keep that side's two robots and one
  robot of the other side; Lemma D applies. ✗ for the algorithm.
- **$(2,2)$, both sides have two differently-coloured robots.** If the two robots of one side are
  at distance $\ge2$ (and hence cannot form a G–W pair), keep *that* side's two robots and one
  robot of the other side, and apply **Lemma F** to the two kept robots (they are invisible to
  each other and can each be confined to two nodes; the two regions are $\ge2$ apart). The lone
  robot is confined by Lemma C. The counting of Step 6 is unchanged. ✗ for the algorithm.
- **$(2,2)$, both sides have two adjacent differently-coloured robots.** This is the residue: each
  side carries a G–W pair, and by Lemma E(ii) such a pair *travels*, so Lemma D and Lemma F do
  not apply, and no confinement of the pair is available. $\square$

**Why the residue is genuinely hard.** After the crash, one G–W pair survives and travels around
the ring with a fixed direction (its chirality is fixed by the order of the two colours), while one
robot is left over on the other side of the long gap, next to the crashed robot. The traveller
eventually reaches the leftover robot; what happens then is entirely up to the algorithm's table.
Two remarks:

- The two robots of the surviving pair have *different* rules, so the adversary has no control
  over their direction; the depth lemma, which is the only confinement tool we have for robots
  inside a long empty arc, is silent about them.
- One could hope that the leftover robot and the crashed robot act as a barrier. They do not: the
  pair passes them, and the algorithm may legitimately use them as a landmark.

We do not know how to exploit the residue, and we do not claim it can be exploited. Note that the
residue is a *very* specific shape: the algorithm must, at every critical time, have exactly two
adjacent G–W pairs separated by a long gap of at least 12 nodes. A prospective positive algorithm
for $f=1$ would have to be of that shape, which is a strong structural restriction; it is the
natural starting point for a further attack.

---

## 6. Status of the survey's question

The survey's variant is *"Rings, FSYNC, perpetual and terminating, up to $f$ crashes"*; the
terminating sub-question is "what is the minimum number of robots and colours to achieve
terminating exploration?" ([Ooshita2024Crash] §5).

Let $c_T(f)$ be the minimum number of colours for crash-tolerant **terminating** exploration with
$f+3$ robots (FSYNC, $\varphi=1$), and $c_P(f)$ the minimum for crash-tolerant **perpetual**
exploration with $f+2$ robots.

| Item | Status before this report | Status now |
|---|---|---|
| Is an additional robot necessary? | Yes, for every $f$ (Theorem A of `proof/crash-terminating.md`) | unchanged |
| Robot complexity | $f+3$ necessary; [Ooshita2024Crash] claim $f+3$ suffice (unproved, and the naive construction fails) | unchanged |
| Colours, $f=0$ | $\ge2$ (Theorem B); 2 suffice ([Ooshita2022Ring] Alg. 2) | unchanged |
| Colours, $f\ge1$ | $\ge2$ (Theorem B); upper bound $\approx3f+3$ (claimed) | **$\ge\lfloor(f+2)/2\rfloor+1$** |
| **Is 2 colours enough with $f+3$ robots?** | open | **NO for $f\ge2$; still open for $f=1$** |
| Is an additional colour necessary? | open | **YES for $f\ge2$** (conditionally on $c_P(f)=2$; unconditionally, $\lfloor(f+2)/2\rfloor+1$ colours are needed with $f+3$ robots) |
| Colours for perpetual exploration with $f+2$ robots | $\in[2,3f+2]$ | unchanged ($c_P(f)=2$ is open, see `proof/crash-colours.md`) |

So: **for $f\ge2$, the colour complexity of terminating exploration with the optimal number of
robots is strictly larger than 2, and it grows at least like $f/2$.** For $f=1$ the smallest open
case remains: *can four robots with two colours terminate on a ring despite one crash?*

---

## 7. Computer checks

None were needed for the mathematics: Theorem C is a pigeonhole argument on top of the already
proved Lemma C and Lemma D, and Proposition D is a case analysis on the sizes of the two sides of
the long gap.

For completeness: the case analysis of Lemma D (the only hand-derived case analysis used) was
re-checked by running the existing two-sided abstraction

```
$ cd search/terminating && python3 depth_sides.py
...
worst over all tables: 4
```

which enumerates all 12 decision tables for the three deep views `1·0·0`, `2·0·0`, `1·0·1` of the
two same-coloured robots in an empty arc and reports the maximal depth reached as 4 (so depth 5 is
never reached, as Lemma D claims). CPU time: under 1 second, single core. We did not write any
new code and did not use any search as a proof.

---

## 8. Caveats and confidence

- **The proof is a modification of an existing proof, not an independent one.** Theorem C reuses
  Step 1–3 and Step 6 of `proof/crash-terminating.md` (itself reviewed in
  `proof/crash-terminating-review.md`, verdicts "VERIFIED" for Theorems A and B) and the depth
  lemma of `proof/crash-colours.md`. The *new* content is: (i) the pigeonhole step that finds two
  same-coloured robots on one side of the long gap, (ii) the observation that this is the only
  place where the number of colours is used, and (iii) the general bound of Corollary C.1.
- **The depth lemma is the load-bearing ingredient.** It was checked by hand and by two
  abstractions (`search/depth_abstract.py`, `search/terminating/depth_sides.py`), and it was
  independently re-checked by a referee for `proof/crash-terminating.md` (question B-2). We did not
  re-derive it from scratch here; we reproduce it in §3.2.
- **Model restrictions.** The theorem is stated for FSYNC and $\varphi=1$, with a fixed initial
  pattern $P$, and with strong multiplicity detection allowed (not used). It transfers to SSYNC and
  ASYNC because an FSYNC execution is a legal execution of those schedulers. The fixed-pattern
  assumption can be removed as in Remark A.3 of `proof/crash-terminating.md` (with the finite
  colour count). $\varphi\ge2$ is not covered: the depth lemma's constants would have to be
  redone.
- **Termination convention.** Our bad execution leaves a node unvisited, so the result does not
  depend on how termination is defined for crashed robots, nor on whether "no robot is enabled" or
  "no correct robot moves" is used.
- **Novelty.** Confidence that Theorem C is not in the literature: ≈ 85%. The search of §2.3 is
  thorough but has the access gaps listed there (DBLP behind a bot check, Semantic Scholar rate
  limited, Google Scholar not queried).
- **Confidence in the mathematics:** high for Theorem C (≈ 90%): the argument is short, mirrors a
  proof that was mechanically checked in Lean (Theorem A) and refereed (Theorems A and B), and the
  only new step is a pigeonhole argument. Lower (≈ 75%) for Proposition D, whose "only if"
  direction rests on the completeness of the case analysis of the two sides of the gap and on
  Lemma F, which is new and whose hypotheses I checked by hand but which is not machine-checked.

---

## 9. What remains open

1. **The case $f=1$, $\kappa=2$**: can four robots with two colours terminate on a ring despite
   one crash? Our Proposition D isolates the obstruction: at every critical time the configuration
   must consist of two adjacent G–W pairs separated by a long gap. Either one shows that such an
   algorithm cannot exist (e.g. by proving that a pair meeting the leftover robot and the crashed
   robot cannot terminate correctly), or one designs an algorithm of exactly that shape and proves
   it correct. We have done neither.
2. **Is $\lfloor(f+2)/2\rfloor+1$ colours enough?** Our bound is a lower bound only. The gap to
   the claimed $3f+3$ is wide, and the claimed upper bound itself is not proved (the naive
   "landmark + perpetual group" construction of [Ooshita2024Crash] §5 can stop early, see
   `proof/crash-terminating.md` §2 and §6).
3. **The perpetual counterpart.** Whether $f+2$ robots with **two** colours can explore a ring
   perpetually despite $f$ crashes is open (`proof/crash-colours.md`). If the answer is "no", then
   Theorem C is not needed to separate terminating from perpetual; if the answer is "yes", then
   Theorem C shows that terminating exploration needs strictly more colours than perpetual
   exploration once $f\ge2$.
4. **Larger visibility.** Everything here is $\varphi=1$. For $\varphi\ge2$ the depth lemma must be
   redone, and the pigeonhole threshold may change.
5. **Non-FSYNC schedulers.** The lower bound transfers, but the interesting question there is
   different (perpetual exploration already needs $3f+3$ robots for $\varphi=1$ under
   SSYNC/ASYNC).
