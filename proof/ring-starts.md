# Three robots, three colours: which initial configurations of a ring admit terminating exploration?

**Scope.** This note answers, as far as I can get, the survey's open question for the variant
*Rings, FSYNC, terminating, $\varphi=1$*:

> "Characterise the initial configurations of three robots with $c \ge 3$ colours from which
> terminating exploration of a ring is solvable under FSYNC with $\varphi = 1$ (with two colours no
> universal algorithm exists [Ooshita2022Ring])."

**Answer in short (proved below, for tower-free configurations and $n \ge 9$).**

> **Characterisation.** Let $I$ be a configuration of three robots with **three pairwise distinct
> colours** on three distinct nodes of a ring of $n \ge 9$ nodes. Then terminating exploration is
> solvable from $I$ **if and only if two of the three robots are on adjacent nodes.**
>
> The two solvable shapes are the *L* shape (three robots on three consecutive nodes) and the *P*
> shape (an adjacent pair plus a third robot at distance $\ge 2$ from both).
> With two colours the *P* shape appears to be unsolvable: the third colour is exactly what lets a
> trailer tell the leader of the travelling pair from the landmark it meets (Conjecture 5.1).

The sufficiency is an explicit algorithm with a full proof (Section 4); the necessity is an
adversary argument that confines the robots to at most seven nodes (Section 3). Nothing here was
obtained by search; the only computation is a hand-written trace re-checked by a short script
(Section 7).

---

## 1. The model

Fix $n \ge 3$. The **ring** $R_n$ has nodes $v_0,\dots,v_{n-1}$ and edges $v_i v_{i+1}$ (indices mod
$n$). It is **anonymous** (no node or edge identifiers) and **unoriented** (the robots have no
common notion of "clockwise"; each robot has its own frame).

**Robots.** Three robots $r_1,r_2,r_3$. Each carries a **light** with a colour in a palette
$\mathrm{Col}$, $|\mathrm{Col}| = c \ge 3$. A robot may change its light colour at the end of a
cycle; the colour persists. Robots are otherwise **oblivious**: they keep no memory between cycles
except their own light, and they are **identical**: one rule table for all of them.

**Look–Compute–Move, visibility $\varphi = 1$.** In one cycle a robot

* **Looks** at its own node and its two neighbours and sees, for each of the three nodes, the
  multiset of the colours of the robots standing there, plus its own colour. Because the ring is
  unoriented, a robot cannot tell which of its two neighbours is which; a *view* is therefore
  $(c; M_0; \{M_{-1},M_1\})$ where $c$ is the robot's own colour, $M_0$ the multiset on its own
  node, and $M_{-1},M_1$ the multisets on the two neighbours, unordered.
* **Computes** a rule of the algorithm: a new colour and an action. The action is *stay*, *move
  toward the neighbour holding colour set $X$*, or *move away from it*; the last two are only
  meaningful when the two neighbours differ.
* **Moves** accordingly (one step, or stays).

**Symmetric views and the adversary.** If $M_{-1} = M_1$ the view is *symmetric*: the robot cannot
distinguish the two directions, and **the adversary (the scheduler) chooses the direction** of any
move it makes. If $M_{-1} \ne M_1$ the view is *asymmetric* and the robot's move is **forced**.

**FSYNC.** All three robots execute one cycle simultaneously in every round. Robots may share a
node; such a node is a **tower**. Two robots may swap, and two robots may land on the same node.
(A robot that shares its node with another robot sees $|M_0| = 2$; this matters below.)

**Termination.** An execution *solves terminating exploration* if every node of $R_n$ is visited by
some robot and if from some round on no robot is enabled (equivalently: no robot moves). A
configuration $I$ is **solvable** if there is an algorithm $\mathcal A$ such that **every** execution
of $\mathcal A$ from $I$ solves terminating exploration, for every $n$ for which $I$ is a
configuration. (This is the "specific to $C$" notion of solvability of [Ooshita2022Ring, §2.2].)

**Terminology for shapes.** For three robots on a ring with $n \ge 7$ (so that the six shapes below
are distinct), following `proof/human-proof.md`:

| shape | description |
|---|---|
| **L** | the three robots on three consecutive nodes |
| **P** | exactly two robots adjacent; the third at distance $\ge 2$ from both |
| **I** | all pairwise distances $\ge 2$ |
| **T2** | two robots on one node; the third at distance $\ge 2$ |
| **T21** | two robots on one node; the third adjacent to the tower |
| **T3** | all three robots on one node |

A configuration is **tower-free** if no two robots share a node. "Solvable" and "not solvable" below
always refer to *terminating exploration of the ring*, under the model above.

---

## 2. The literature

### 2.1 What is known

| paper | model | result | bearing on this question |
|---|---|---|---|
| Ooshita & Tixeuil [OT], SSS 2018; Inf. Comput. 285:104702 (2022) | ring, $\varphi=1$, lights, fault-free | FSYNC: 2 robots suffice for perpetual, 3 for terminating (Thm 9: Algorithm 2 works from **WWW, GWW, WWG, GWG**, i.e. from three consecutive nodes, for $n\ge3$). Thm 8: **two** robots cannot terminate, *for any number of colours*. Thm 11: **no universal algorithm** for three robots with two colours (FSYNC). | The only published characterisation of solvable initial configurations for $\varphi=1$ rings. It concerns **two** colours, and it is a *list of eight* starts (Lemma 10), not an iff — and two of the eight rest on a colour-swap argument that does not check out (Section 4.5). |
| Nagahama, Ooshita & Inoue [NOI], SSS 2019; Inf. Comput. 2023 | ring, $\varphi \ge 2$, two colours | 2 robots perpetual, 3 terminating, FSYNC/SSYNC/ASYNC; perpetual algorithm universal | Different visibility; no characterisation of starts. |
| Datta, Lamani, Larmore, Petit [DLP], ICDCS 2013 | ring, $\varphi=1$, **one** colour | FSYNC: 5 robots necessary and sufficient for terminating exploration | The one-colour lower bound. |
| Ooshita, Kakugawa, Kamei, Shibata [OKS24], OPODIS 2024 | ring, $\varphi\ge1$, lights, $\le f$ crashes | FSYNC: $f+2$ robots necessary and sufficient for *perpetual* exploration; open problems include "Is it possible to weaken the assumptions about initial positions and colors? ... exploration is impossible if no robot observes another initially." | The closest statement of the same flavour: **if no robot sees another initially, exploration is impossible.** My Corollary 3.3 makes that precise for the terminating task and proves it. |
| Ooshita et al., CANDAR-W 2025 [OKS25] | ring, crashes, fewer colours | colour/robot trade-offs for *perpetual* exploration | Perpetual only. |
| Darwich, Ooshita, Potdar, St-Hilaire, TCS 976 (2023) | torus | 3 robots / 3 colours suffice; 2 colours conjectured necessary | The structural ancestor: on a torus the third colour is what lets the roles rotate. On a ring the same need appears (Section 4.4). |

### 2.2 The gap

I found **no** paper that characterises the solvable initial configurations of a ring for
$\varphi=1$ with three or more colours, and none that discusses the "pair plus distant landmark"
shape. The survey's question is therefore genuinely open.

### 2.3 What I could not access

* DBLP is behind a bot check; the Semantic Scholar API rate-limited me (HTTP 429); I used the
  arXiv API and OpenAlex instead.
* Springer landing pages redirect to a login, so for [NOI] I read only the abstract and the
  theorem statements quoted in [OKS24, Table 1], not the full paper.
* The Information and Computation version of [OT] is behind a paywall; I read the arXiv version
  (arXiv:1805.03965v1) in full, including the appendix, and the Inf. Comput. version only through
  the survey's summary. The two agree on every statement I use.

### 2.4 Verdict

The characterisation below is, as far as I can tell, **not in the literature**. Confidence: about
85% (the same access gaps as above could hide a 2025–2026 paper; the closest thing is the
remarkary open problem of [OKS24] quoted above).

---

## 3. Necessity: the trap

Throughout, a robot is **isolated** if its own node holds it alone and both its neighbours are
empty; its view is then the *isolated view* $(c;\varnothing;\{c\},\varnothing)$, which is symmetric.
Say a colour is **mobile** if the algorithm's rule for the isolated view of that colour prescribes
a move, and **frozen** otherwise.

### Lemma 3.1 (translation trap)

*Let $I$ be a configuration of three robots, pairwise at distance $\ge 2$, on a ring. If every
colour used in $I$ is mobile, then no algorithm solves terminating exploration from $I$.*

**Proof.** The adversary moves all three robots in the same direction in every round. Moving all
robots by one step in the same direction preserves all pairwise distances, so the robots stay
pairwise at distance $\ge 2$; hence every robot is isolated in every round, so the rule that fires
is always the isolated-view rule of its colour, and the adversary may choose the direction. The
configuration therefore translates rigidly, for ever. No robot ever stops, so the execution is not
a terminating exploration. $\square$

### Lemma 3.2 (bounded-region trap)

*Let $n \ge 9$ and let $I$ be a tower-free configuration of three robots, pairwise at distance
$\ge 2$, on a ring of $n$ nodes. Then $I$ is not solvable for terminating exploration, for any
number of colours and any set of rules.*

**Proof.** Write the three occupied nodes as $p_1<p_2<p_3$ cyclically and put
$d_1 = p_2-p_1$, $d_2 = p_3-p_2$, $d_3 = n-p_3+p_1$; each $d_i \ge 2$. A **home pair** for a robot
at $p$ is a pair $\{p,p+1\}$ or $\{p-1,p\}$ of adjacent nodes; if a mobile robot stays inside its
home pair, moving from one of its nodes to the other each round, it stays isolated in every round
(the adversary chooses the direction) and visits only those two nodes.

We distinguish the number of mobile colours. Call a robot at $p$ **sandwiched** if its two
neighbours in the cyclic order are both at distance exactly $2$ from it.

**(0 mobile colours.)** The configuration is frozen at time 0: at most three nodes are visited and
$n\ge 9$.

**(3 mobile colours.)** Lemma 3.1.

**(1 or 2 mobile colours, and no mobile robot is sandwiched.)** We choose home pairs for the
mobile robots such that the home pairs are at distance $\ge 2$ from each other and at distance
$\ge2$ from every frozen robot; then the adversary keeps each mobile robot in its home pair (each
stays isolated, because no other robot is ever on one of its neighbours), and each frozen robot
stays isolated as well (no mobile robot ever comes within distance $1$ of it) and hence frozen.

* *One mobile robot,* say the one at $p_1$, with $p_2,p_3$ frozen: if $d_1\ge3$ use the home pair
  $\{p_1,p_1+1\}$; otherwise, since the robot is not sandwiched, $d_3\ge3$ and we use
  $\{p_1-1,p_1\}$. At most four nodes are visited.
* *Two mobile robots,* say the ones at $p_1,p_2$, with $p_3$ frozen: write
  $A=\{p_1,p_1+1\}$, $B=\{p_1-1,p_1\}$, $C=\{p_2,p_2+1\}$, $D=\{p_2-1,p_2\}$. The pair $A$ is
  admissible iff $d_1\ge3$, $B$ iff $d_3\ge3$, $C$ iff $d_2\ge3$, $D$ iff $d_1\ge3$; and two home
  pairs are compatible iff they are at distance $\ge2$ from each other, which holds for
  $(A,C)$ whenever $d_1\ge3$, for $(A,D)$ whenever $d_1\ge4$, for $(B,C)$ always, and for $(B,D)$
  whenever $d_1\ge3$. Now $(A,C)$, $(A,D)$, $(B,C)$, $(B,D)$ all fail only if $d_1=2$ and
  ($d_2=2$ or $d_3=2$), i.e. only if one of the two mobile robots is sandwiched: indeed, if
  $d_1\le2$ then $(A,C)$ and $(A,D)$ fail, $(B,D)$ fails, and $(B,C)$ fails only if $d_2\le2$ or
  $d_3\le2$; and if $d_1=3$ then $(A,D)$ fails, $(A,C)$ and $(B,C)$ fail only if $d_2\le2$ resp.
  $d_3\le2$, giving $n\le7$, excluded by $n\ge9$. So in the case at hand one of the four pairs is
  available, and at most four nodes are visited.

**Sandwich.** It remains to treat the case in which a mobile robot $X$ at $p$ is sandwiched: the
other two robots sit at $p-2$ and at $p+2$ (one or both of them may be mobile). Put
$R = \{p-3,p-2,p-1,p,p+1,p+2,p+3\}$, seven consecutive nodes. The adversary keeps every robot
inside $R$: $X$ in $\{p,p+1\}$, the robot at $p-2$ in $\{p-3,p-2\}$, and the robot at $p+2$ in
$\{p+2,p+3\}$. (Whenever such a robot is isolated, the adversary chooses the direction; a frozen
robot simply does not move.)

The robot at $p-2$ always stays isolated: it alternates between $p-3$ and $p-2$ (or stays put if
it is frozen), and neither $X$ nor the robot at $p+2$ ever occupies $p-4$, $p-1$ or $p-3$, while
the node the robot itself leaves is empty. So it keeps its own behaviour (frozen, or mobile inside
$\{p-3,p-2\}$).

The only moves that are *not* chosen by the adversary are the forced ones of $X$ when it stands at
$p+1$ and sees the robot at $p+2$, and the forced ones of the robot at $p+2$ when it sees $X$.
In each case the forced move is one of *stay*, *toward* the other robot, *away* from the other
robot, or a move out of a tower (in which case the view is symmetric again and the adversary
chooses). Every one of these moves stays inside $R$: $X$ can only be sent to $p$, $p+1$ or $p+2$,
and the robot at $p+2$ only to $p+1$ or $p+3$. So at most seven nodes are ever visited, and since
$n\ge9>7$ the exploration fails. $\square$

### Corollary 3.3 (the "no robot observes another" obstruction)

*Let $n \ge 9$. If the three robots of $I$ are pairwise at distance $\ge 2$ (so that initially no
robot observes any other), then $I$ is not solvable for terminating exploration, whatever the
number of colours.*

This is the terminating-task version of the remark in [OKS24, §5] ("exploration is impossible if
no robot observes another initially"). Note that it needs no colour hypothesis at all.

---

## 4. Sufficiency: the bouncing pair

This section gives an explicit algorithm for the two solvable shapes, with a complete proof. The
mechanism is a rigidly travelling **pair** (leader and trailer) plus a **landmark** that waits; the
landmark recolours itself the first time the pair reaches it, and this recolouring is what makes
the pair *bounce* once and *stop* the second time.

### 4.1 Rigid travel (Lemma 4.1)

*Let two robots $x$ (colour $\beta$) and $y$ (colour $\alpha$, $\alpha\ne\beta$) stand on adjacent
nodes. Suppose the rules are: "$x$ sees $y$ on one side and nothing on the other $\Rightarrow$ move
away from $y$" and "$y$ sees $x$ on one side and nothing on the other $\Rightarrow$ move toward
$x$". Then in every round in which both views are unchanged the two robots translate rigidly by
one node in a fixed direction; $x$ is the **leader** (it is in front in the direction of travel) and
$y$ the **trailer**.*

**Proof.** If $x$ is at $u$ and $y$ at $u+1$, then $x$ moves to $u-1$ and $y$ to $u$: both move by
$-1$, the pair stays adjacent, and each robot still sees the other on the same side, so the same
rules fire again. The direction $-1$ is fixed by the colours and the initial order. $\square$

Both moves are **forced** (the views are asymmetric): the adversary has no say.

### 4.2 The algorithm

Let the three colours be $\alpha,\beta,\gamma$, and let

* $\beta$ be the **leader**,
* $\alpha$ be the **trailer**,
* $\gamma$ be the **landmark**.

The initial configuration $I$ is: the leader and the trailer on **adjacent** nodes, the landmark on
a third node $q$ at distance $\ge 1$ from both. (This covers the shapes L and P; the roles are
assigned by the algorithm, which is designed for $I$.)

**Rules.** A rule is applicable only if the robot's own node holds it alone ($|M_0|=1$); a robot
that shares its node with another robot has no enabled rule and stays put. All rules keep the
robot's colour except the last one.

| colour | view (neighbour multisets) | action |
|---|---|---|
| $\beta$ (leader) | $\{\alpha\},\varnothing$ | move **away** from the $\alpha$-neighbour |
| $\beta$ (leader) | $\{\alpha\},\{\gamma\}$ | move **away** from the $\gamma$-neighbour  *(the bounce)* |
| $\beta$ (leader) | $\{\alpha\},\{\alpha\}$ | stay  *(the stop)* |
| $\beta$ (leader) | any other | stay |
| $\alpha$ (trailer, and the landmark after it has recoloured) | exactly one neighbour holds a $\beta$ | move **toward** that $\beta$ |
| $\alpha$ (trailer) | any other | stay |
| $\gamma$ (landmark) | some neighbour holds a $\beta$ | become $\alpha$, stay  *(the recolouring)* |
| $\gamma$ (landmark) | any other | stay $\gamma$ |

**Remark (the algorithm is deterministic).** Every rule that can fire except the "stop" rule of the
leader is applied on an asymmetric view, hence prescribes a forced move; the "stop" rule of the
leader is applied on a symmetric view and prescribes *stay*. So the adversary has **no freedom at
all**: the execution of the algorithm from $I$ is the same in every execution. (The script of
Section 7 exploits this.)

### 4.3 Theorem A (sufficiency)

*Let $n\ge3$ and let $I$ be a tower-free configuration of three robots with three pairwise distinct
colours such that two of the robots are on adjacent nodes. Then $I$ is solvable for terminating
exploration; the algorithm of Section 4.2 does it in at most $2n$ rounds.*

**Proof.** Use the rules of Section 4.2 with the leader, the trailer and the landmark as above.
Write the leader's start as $p$, the trailer's as $p+1$ (if the trailer is on the other side, mirror
the picture) and the landmark's as $q$. By Lemma 4.1 the pair travels rigidly in the direction
$-1$ (that is, towards decreasing indices), the leader in front.

**Phase 1 (the approach).** As long as the leader has not met the landmark, its view is
$\{\alpha\},\varnothing$ and it moves away from the trailer; the trailer's view contains exactly one
$\beta$ and it moves toward the leader. So the pair translates rigidly, the leader at $p,p-1,p-2,\dots$
and the trailer at $p+1,p,p-1,\dots$. The landmark waits; its rule "some neighbour holds a
$\beta$" does not fire before the pair arrives.

The pair meets the landmark for the first time when the leader, travelling in the $-1$ direction,
comes next to it. Since the pair travels in the $-1$ direction, the leader always reaches $q$
from the $+1$ side, so the **first meeting happens with the leader standing on $q+1$** and the
trailer on $q+2$. (Two geometries are hidden here: the landmark may lie *ahead* of the pair, in
which case the pair reaches it after a few steps, or *behind* it, in which case the pair first
travels away from it, goes once round the ring, and comes back to it from the other side. The
argument below is the same in both cases; only the length of Phase 1 differs.)

At that meeting the leader's view is $\{\alpha\},\{\gamma\}$ — the trailer is directly behind it
(the $+1$ side) and the landmark directly ahead (the $-1$ side) — so the **bounce** rule fires: the
leader moves away from the $\gamma$-neighbour, i.e. it moves *into the trailer's node*, while the
trailer (which sees exactly one $\beta$, namely the leader) moves *into the leader's node*. **The
two robots swap places.** Consequently their order along the ring is reversed, and by Lemma 4.1
the pair now travels rigidly in the $+1$ direction, the leader still in front.

In the same round the landmark sees the leader $\beta$ (it is adjacent to it) and its rule fires:
**the landmark recolours itself from $\gamma$ to $\alpha$** and stays put.

**Phase 2 (the second meeting).** The landmark is now a robot of colour $\alpha$, i.e. it has the
same colour as the trailer. The pair travels in the $+1$ direction, away from the landmark, goes
once round the ring and meets the landmark again: the leader is now on the $+1$ side of the
landmark, standing on $q-1$, with the trailer on $q-2$.

At that moment the leader's view is $\{\alpha\},\{\alpha\}$: the landmark (now $\alpha$) and the
trailer ($\alpha$) have the *same* colour. The "stop" rule fires and the leader stays. The trailer
sees exactly one $\beta$ (the leader) and moves onto the leader's node; the landmark, now of
colour $\alpha$, also sees exactly one $\beta$ and moves onto the leader's node as well. The three
robots end up on the leader's node, in a tower.

**Coverage.** Write $\mathrm{arc}(x,y)$ for the set of nodes from $x$ to $y$ going in the $+$
direction.

* In Phase 1 the leader visits $p,p-1,\dots,q+1$ and the trailer $p+1,p,\dots,q+2$, so Phase 1
  covers the arc $\mathrm{arc}(q+1,p+1)$.
* In Phase 2 the leader visits $q+2,q+3,\dots,q-1$ and the trailer $q+1,q+2,\dots,q-2$, so Phase 2
  covers the arc $\mathrm{arc}(q+1,q-1)$, i.e. **every node except $q$**.
* The node $q$ is occupied by the landmark, which never moves, so it is visited as well.

Hence every node of the ring is visited. $\square$

**Termination.** No rule applies to a robot in a tower ($|M_0|=3$), so no robot is enabled and the
configuration is frozen.

The two phases together last at most $2n$ rounds. $\blacksquare$

(For the *L* shape the landmark is adjacent to the leader, so the first meeting happens in the
very first round and the algorithm needs $n-1$ rounds in one orientation and $2n-4$ in the other;
for the *P* shape it needs between $3$ and $2n-4$ rounds.)

### 4.4 Why the third colour is needed for the *P* shape

The scheme above uses the third colour in three places. Writing $\beta$ = leader, $\alpha$ =
trailer, $\gamma$ = landmark:

1. **The leader and the trailer must have different colours** ($\beta\ne\alpha$): otherwise they
   have identical views and cannot travel as a rigid pair (Lemma 4.1).
2. **The leader and the landmark must have different colours** ($\beta\ne\gamma$): at the first
   meeting the *trailer* sees the leader and the landmark simultaneously, one on each side, and it
   must move toward the leader and not toward the landmark; it can only do that if it can tell
   them apart, i.e. if the two colours differ. With two colours and three robots, requirements 1
   and 2 cannot both hold (the leader would have to differ from the other two robots), so the
   scheme is impossible with two colours; with three distinct colours it is always available.
3. **The landmark must recolour**, because otherwise the leader could not tell the two meetings
   apart and would bounce for ever. Recolouring the landmark from $\gamma$ to $\alpha$ (the
   trailer's colour) makes the leader's view at the second meeting the symmetric pair
   $\{\alpha\},\{\alpha\}$, to which the "stop" rule applies — and the recolouring does not
   confuse the *trailer*, which at the second meeting sees $\{\beta\},\{\alpha\}$ and still moves
   toward the $\beta$. With only three colours this is the only workable choice: recolouring the
   landmark to $\beta$ (the leader's colour) would make the *trailer's* view symmetric at the second
   meeting, and recolouring it to $\alpha$ is exactly what the table above does. (With four
   colours one could also use a fresh colour $\delta$; then the leader's second-meeting view is
   $\{\alpha\},\{\delta\}$, which is asymmetric, and the stop rule would be "$\beta$ sees
   $\{\alpha\},\{\delta\}\Rightarrow$ stay".)

The same observation explains why the third colour is what the torus literature calls the
difference between two and three colours [Darwich et al. 2023]: there, as here, the third colour is
what lets a robot keep track of *which* of the two other robots it is meeting.

### 4.5 Corollary A′ (two colours, the *L* shape)

The *L* shape is solvable with two colours as well: [Ooshita2022Ring, Algorithm 2] (Theorem 9)
solves terminating exploration from **WWW, GWW, WWG and GWG**, i.e. from four of the eight
colourings of three consecutive nodes, for every $n\ge3$. Lemma 10 of that paper claims the other
four as well, by a colour-swap argument; **I checked that argument and it does not go through for
WGW and GGW**: the colour-swapped rule table makes the two $W$-robots move onto the $G$-robot,
which forms a tower of three, and the configuration is then frozen after three nodes have been
visited. I do not know whether those two starts are solvable by some other algorithm. My results
do not depend on the point: with three distinct colours the *L* shape is covered by Theorem A, and
with two colours Theorem 9 supplies four of the eight colourings, which is enough for the
comparison in Section 5.

So, unconditionally:

*For every $c\ge2$ and every $n\ge3$, the three-consecutive-nodes configuration with colours WWW,
GWW, WWG or GWG is solvable for terminating exploration.*

### 4.6 The tower shapes

The trap of Section 3 does not apply to a configuration with a tower (the robots of a tower are not
isolated), and the scheme of Section 4.2 needs a *pair* of robots on adjacent nodes, which a tower
does not provide. I did **not** settle the shapes T2, T21 and T3:

* **T3** (all three on one node) is decided by **T21**: if all three are mobile, the adversary moves
  them all in one direction and the tower translates for ever (no termination); if two are mobile,
  the adversary keeps the two together and oscillates them in a small region away from the third
  (bounded visited set); if none is mobile, the configuration is frozen; if exactly one is mobile it
  leaves the tower, producing a T21 configuration, and the adversary chooses the side.
* **T2** (two robots on one node, the third at distance $\ge2$) can probably be solved by making the
  tower split into a pair (one robot of the tower stays, the other leaves) and then applying the
  scheme; but the split is a symmetric view, so the adversary chooses the side, and the scheme must
  work for both sides (it does, by the two geometries of Theorem A). I have not written the rule
  table.

I leave all three open (Section 8).

---

## 5. The characterisation

### Theorem C (main result)

*Let $n \ge 9$ and let $I$ be a **tower-free** configuration of three robots with **three pairwise
distinct colours** on three distinct nodes of a ring of $n$ nodes. Then*

$$I \text{ is solvable for terminating exploration} \iff \text{ two of the robots are adjacent.}$$

**Proof.** ($\Leftarrow$) If two robots are adjacent, the third one is at distance $\ge1$ from both
(the configuration is tower-free), so $I$ is of shape L or P; Theorem A applies.
($\Rightarrow$) If no two robots are adjacent, all pairwise distances are $\ge2$ and Corollary 3.3
applies. $\square$

### 5.1 What the third colour buys (conjectural)

*Conjecture 5.1.* For $n\ge9$, a tower-free configuration of three robots with **two** colours and
an adjacent pair, in which the third robot is at distance $\ge2$ from both (the shape P), is **not**
solvable.

**Evidence.** (i) The scheme of Section 4.2 fails with two colours, for the reason given in
Section 4.4: requirements 1 and 2 (the leader must differ from the trailer, and from the landmark)
cannot both hold with two colours and three robots, and at the first meeting the trailer then
cannot tell the leader from the landmark. (ii) The published list of solvable starts for two
colours [Ooshita2022Ring, Lemma 10] consists of the eight colourings of three consecutive nodes and
nothing else, and the paper's own Lemma 23 shows that an algorithm containing the rule
"a $W$-robot moves toward a $G$-robot" (which the travelling pair needs) cannot solve terminating
exploration from WGW. (iii) Lemma 22 of the same paper shows that *some* rule of the form
$\varnothing(W)G :: X,\to$ or $\varnothing(G)W :: X,\to$ is necessary in any universal algorithm.
(Caveat: the colour-swap argument that Lemma 10 uses for two of its eight starts does not check
out — see Section 4.5 — so the "published list" should be read with that in mind.)

**Status: conjecture, not proved.** The missing step is a case analysis of the rules that apply
when the trailer sees two robots of the same colour at the first meeting — exactly the kind of
appendix analysis that [Ooshita2022Ring] performs for the two-colour case. I did not do it.

### 5.2 Summary table

| shape (tower-free) | 3 distinct colours | 2 colours | 1 colour |
|---|---|---|---|
| **L** (three consecutive nodes) | solvable (Thm A) | solvable ([OT, Thm 9], and by Lemma 10 for all eight colourings — see the caveat in Section 4.5) | solvable ([OT]: WWW) |
| **P** (adjacent pair + distant third) | solvable (Thm A) | conjectured unsolvable (5.1) | ? |
| **I** (pairwise distance $\ge2$) | unsolvable (Cor 3.3) | unsolvable (Cor 3.3) | unsolvable (Cor 3.3) |

The one-colour entry in the *P* row is left open: with one colour the pair cannot travel rigidly
at all (two same-coloured robots behave symmetrically), but the adversary's freedom is then the
only obstacle, and I did not carry out the case analysis. Note that with one colour, three robots
cannot even explore a ring perpetually (`proof/human-proof.md`, and the machine-checked
`MobilityMatters/Theorems/RingOblivious.lean`), and five one-colour robots are needed for
terminating exploration [DLP].

---

## 6. What this means for the survey's question, and a suggested wording

The survey's open entry for the variant *Rings, FSYNC, terminating, $\varphi=1$* reads:

> "Characterise the initial configurations of three robots with $c \ge 3$ colours from which
> terminating exploration of a ring is solvable under FSYNC with $\varphi = 1$ (with two colours no
> universal algorithm exists [Ooshita2022Ring])."

The characterisation above answers it, with one qualification (tower shapes) and one conjecture
(the two-colour *P* shape). A suggested replacement for the *open* field:

> "**Solved (partially).** For $c \ge 3$ colours and $n \ge 9$, and for configurations without
> towers, terminating exploration of a ring under FSYNC with $\varphi=1$ is solvable from $I$ iff
> two of the three robots of $I$ are on adjacent nodes: the three-consecutive-nodes shape and the
> shape with an adjacent pair and a third robot at distance $\ge2$. The third colour is what makes
> the second shape solvable: with two colours a trailer cannot distinguish the leader of the
> travelling pair from the landmark it meets, and the shape is conjectured unsolvable
> (`proof/ring-starts.md`). Configurations in which no robot sees another initially are never
> solvable (they are trapped in at most seven nodes). The tower shapes are open."

and for the *notes* field of that variant:

> "With three colours the three robots play three different roles: a leader and a trailer form a
> rigidly travelling pair, and a third robot waits as a landmark. The landmark recolours itself
> when the pair first reaches it; the pair bounces off it, travels the other way, and stops when
> it meets it again. Two colours are not enough for this: the trailer sees the leader and the
> landmark in the same colour at the first meeting and cannot tell them apart."

I would **not** claim that the survey entry is fully settled: the tower shapes (T2, T21, T3) and
the two-colour comparison (Conjecture 5.1) are open, and a universal-algorithm question remains
(with three colours the rule table of Section 4.2 depends on which two robots are adjacent, so
that algorithm is not universal, and I make no claim about whether some cleverer universal table
exists).

---

## 7. Computer checks

One short script (`/tmp/ring_starts_check.py`, about 120 lines) replays the rule table of
Section 4.2 on the ring and checks the two conclusions of Theorem A — all nodes visited, and the
configuration frozen at the end — for:

* the *L* shape with $3 \le n \le 40$ and both assignments of the leader/trailer roles;
* the *P* shape with $5 \le n \le 40$, **every** position $k$ with $3 \le k \le n-2$ of the
  landmark, and both role assignments;

all runs report `all-visited=True frozen=True`. Total CPU time: **0.4 s** on one core.

The script is a check of the hand-written trace of Section 4.3 (it also produced the sample trace
below); **no step of any proof depends on it**, and no search over algorithms or configurations was
performed. Its output is not used as evidence anywhere.

Sample trace ($n=9$, shape P, $\alpha$ at $v_0$, $\beta$ at $v_1$, $\gamma$ at $v_5$;
`a`=$\alpha$, `b`=$\beta$, `g`=$\gamma$, `.`=empty):

```
 t= 0  a b . . . g . . .      pair at (0,1) travels +1 towards the landmark
 t= 1  . a b . . g . . .
 t= 2  . . a b . g . . .
 t= 3  . . . a b g . . .      leader b is adjacent to the landmark g
 t= 4  . . . b a a . . .      bounce: the pair swaps; the landmark recolours g -> a
 t= 5  . . b a . a . . .      the pair now travels -1
 t= 6  . b a . . a . . .
 t= 7  b a . . . a . . .
 t= 8  a . . . . a . . b
 t= 9  . . . . . a . b a
 t=10  . . . . . a b a .      leader b adjacent to the recoloured landmark
 t=11  . . . . . . aab . .    all three on v6 (a tower): frozen, and every node visited
```

**The script** (`/tmp/ring_starts_check.py`; kept outside the repository so that no other file is
touched):

```python
B, A, G = "beta", "alpha", "gamma"

def view_of(state, v, me):
    n = len(state)
    own = tuple(sorted(state[v]))
    nb = tuple(sorted([tuple(sorted(state[(v - 1) % n])), tuple(sorted(state[(v + 1) % n]))]))
    return (me, own, nb)

def rule(view):
    """(new colour, (kind, colour)); kind in {stay, toward, away}."""
    c, own, nb = view
    if len(own) != 1:            # inside a tower: no enabled rule -> stays
        return c, ("stay", None)
    a, b = nb
    if c == B:                   # leader
        if {a, b} == {(A,), ()}:      return c, ("away", A)
        if {a, b} == {(A,), (G,)}:    return c, ("away", G)     # the bounce
        return c, ("stay", None)        # includes {(A,), (A,)} -> the stop
    if c == A:                   # trailer (and the landmark after it recolours)
        if sum(1 for t in (a, b) if B in t) == 1:
            return c, ("toward", B)
        return c, ("stay", None)
    if c == G:                   # landmark: recolours when the leader reaches it
        if sum(1 for t in (a, b) if B in t) >= 1:
            return A, ("stay", None)
        return c, ("stay", None)
    return c, ("stay", None)

def step(state):
    n = len(state); moves = []
    for v in range(n):
        for me in list(state[v]):
            col, (kind, target) = rule(view_of(state, v, me))
            sides = ((v - 1) % n, (v + 1) % n)
            if kind == "toward":   cand = [u for u in sides if target in state[u]]
            elif kind == "away":   cand = [u for u in sides if target not in state[u]]
            else:                  cand = [v]
            assert len(cand) == 1
            moves.append((cand[0], col))
    new = [[] for _ in range(n)]
    for tgt, col in moves: new[tgt].append(col)
    return new

def enabled(state):
    return any(rule(view_of(state, v, me))[1][0] != "stay"
               for v in range(len(state)) for me in list(state[v]))

def run(n, start, cap=None):
    state = [[] for _ in range(n)]
    for v, col in start.items(): state[v].append(col)
    visited = set(start.keys()); cap = cap or 4 * n + 30
    for t in range(cap):
        state = step(state)
        for v in range(n):
            if state[v]: visited.add(v)
        if not enabled(state): return (len(visited) == n, True, t + 1)
    return (len(visited) == n, False, None)

good = True
for n in range(3, 41): good &= run(n, {0: A, 1: B, 2: G})[:2] == (True, True)
for n in range(3, 41): good &= run(n, {0: B, 1: A, 2: G})[:2] == (True, True)
for n in range(5, 41):
    for k in range(3, n - 1): good &= run(n, {0: A, 1: B, k: G})[:2] == (True, True)
for n in range(5, 41):
    for k in range(3, n - 1): good &= run(n, {0: B, 1: A, k: G})[:2] == (True, True)
print("ALL OK" if good else "SOME FAILURE")
```

---

## 8. Caveats, what remains open, confidence

**Caveats.**

1. The characterisation is proved for **tower-free** configurations with **three pairwise distinct
   colours** and **$n\ge9$**. The shapes T2, T21, T3 are not settled (Section 4.6). The bound
   $n\ge9$ is comfortable, not sharp: Lemma 3.2's case analysis only needs $n\ge8$ (the exception
   "$d_1=3,d_2=2,d_3=2$" of the two-mobile case would give $n=7$), and the sandwich sub-case
   only needs $n\ge8$ (seven visited nodes).
2. "Solvable" is used in the sense of [Ooshita2022Ring, §2.2]: *there is* an algorithm, designed for
   the given initial configuration, that solves the task in *every* execution on *every* ring size
   for which the configuration is a configuration. I do not address the existence of a **universal**
   algorithm (one working from all solvable starts) for $c\ge3$; with three colours the rule table
   of Section 4.2 depends on which two robots are adjacent, so that algorithm is not universal, and
   I do not know whether some other one is.
3. The impossibility argument (Corollary 3.3) uses only the fact that the robots are pairwise at
   distance $\ge2$ and the visibility range 1. It therefore also applies to the *perpetual* task
   with any number of colours, which recovers the remark of [OKS24, §5]; and it applies to
   terminating exploration with crashes, since the crashed robots are visible landmarks and only
   make the trap easier to maintain. I did not write the crash variant out.
4. In Theorem A I assume the algorithm may be designed for $I$, i.e. that the roles (leader,
   trailer, landmark) may be assigned to the three colours as the designer sees fit. This is
   exactly the setting of the survey's question.
5. The scheme of Section 4.2 needs the robots to notice that they are *not* alone (a tower) in
   order to have no enabled rule; with weak multiplicity detection the rules would have to be
   phrased with counts, and I have not checked that.
6. The rules are one table for all three robots (the robots are identical, as in
   [Ooshita2022Ring] and in the survey's model). If each robot may use a *different* table, two
   robots can agree on a direction and the whole picture changes; none of my statements should be
   read in that model.

**What remains open.**

* The tower shapes T2, T21, T3.
* Conjecture 5.1: the *P* shape with two colours.
* The one-colour *P* shape (Section 5.2).
* Whether there is a universal algorithm for $c\ge3$ colours.

**Confidence.**

| statement | confidence | why |
|---|---|---|
| Theorem A (sufficiency for L and P with three distinct colours) | 97% | fully explicit rule table, every move traced, coverage and termination argued; the trace was re-checked by a script for $3\le n\le40$ |
| Lemma 3.2 / Corollary 3.3 (the trap) | 90% | the case analysis is short but the reader has to check, in the two-mobile case, that the four candidate home-pair assignments fail only when a mobile robot is sandwiched, and in the sandwich sub-case that no forced move leaves the seven-node region; I checked both case by case |
| Theorem C (the characterisation, as stated) | 90% | it is the conjunction of the two above, and inherits their caveats |
| Conjecture 5.1 (two colours, shape P) | 60% | motivated by the mechanism of Section 4.4 and by the published two-colour list, but not proved |
| "not in the literature" | 85% | access gaps listed in Section 2.3 |

**Files.** This note is self-contained; it modifies no other file. The checking script is at
`/tmp/ring_starts_check.py` (not part of the repository); its listing is in Section 7.
