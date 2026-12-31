# Crash-tolerant terminating ring exploration with one crash: four robots and two colours suffice

**Question** (the smallest open case of §5 of [Ooshita2024Crash]; the residue left open in
`proof/crash-terminating-colours-f1.md`):

> With $f+3=4$ robots, two colours, FSYNC, visibility $\varphi=1$, and at most $f=1$ crash, can
> the robots perform *terminating* exploration of every large ring?

## 0. Status

**Refereed and accepted** (`proof/crash-terminating-f1-two-colours-review.md`, 22 October 2026;
corrections E1–E4 applied, see §8).

**Solved: yes.** Four robots with two colours suffice, so $c_T(1)=2$. Theorem B of
`proof/crash-terminating.md` shows that one colour is not enough, so two colours is optimal.

The algorithm is very simple. It has three rules, and **no robot ever changes its colour**. It is
the sub-table {`0GW`, `0WG`, `GWW`} of Algorithm 2 of [Ooshita2022Ring], started from the pattern
$G\,W\,W\,G$ on four consecutive nodes.

The two other rules of Algorithm 2 (`0WW` and `GWG`) are never enabled from this start, even with
a crash. So **Algorithm 2 of [Ooshita2022Ring] itself, unchanged and started from $GWWG$,
tolerates one crash.**

| Item | Statement | Confidence |
|---|---|---|
| **Theorem 1** | Algorithm PAIRS (below), with 4 robots and 2 colours started from $GWWG$, solves terminating exploration on every ring with $n\ge4$ under FSYNC and $\varphi=1$, with at most one crash at any time. "Terminating" means that every node is visited and that from some time on no correct robot is enabled. Termination comes within $\lfloor n/2\rfloor+1$ rounds when there is no crash and within $n+1$ rounds when there is one. | high (≈95%). Hand proof for $n\ge 6$; exhaustive simulation of every crash choice for $4\le n\le200$. |
| **Theorem 1′** | Adding one rule, R4 $=(W,(G),\{G,W\})::G,\leftarrow$, gives a final configuration in which **no robot at all, crashed robots included, is enabled**. This is Definition 2 of [Ooshita2022Ring] read literally. | high (≈90%). Hand argument in §4.4; exhaustive simulation for $4\le n\le 200$. |
| **Correction** | In `proof/crash-terminating-colours-f1.md` the following are **false**: Theorem F; Lemma I (its statement "covered everything except the gap arc" and its counting); Consequences I.1 and I.2; Corollary F.1, items 2 and 3; Remark F.3; Corollary F.2; the requirements (a)–(d) of its header; and its §6 (the table row on Theorem F, and items 2 and 3 of the list). PAIRS meets all three hypotheses of Theorem F. The faulty step is in its §4.5 ("Counting") and in the last paragraph of the proof of Theorem F. There the gap arc between the two G–W pairs at the critical time $T$ is asserted never to have been visited, but the two pairs themselves swept it before $T$. | certain (PAIRS is an explicit counterexample) |

Consequences for [Ooshita2024Crash] §5 ("is an additional robot and/or colour necessary for any
$f$?"):

- An additional **robot** is necessary for every $f$ (`proof/crash-terminating.md`, Theorem A).
- An additional **colour** is not necessary for $f=0$ (three robots, two colours, [Ooshita2022Ring])
  and not for $f=1$ (this report). With $f+3$ robots, two colours fail for every $f\ge2$
  (`proof/crash-terminating-colours.md`, Theorem C, $c_T(f)\ge\lfloor (f+2)/2\rfloor+1$).
- For comparison, the perpetual problem with $f+2=3$ robots and $f=1$ uses $3f+2=5$ colours in
  [Ooshita2024Crash]. Terminating exploration with one more robot needs only 2.

---

## 1. The model

The model is that of [Ooshita2024Crash] §2, which takes the model of [Ooshita2022Ring] and adds
crashes. It is the same as in `proof/crash-terminating*.md`.

- **The ring.** An anonymous, unoriented ring of $n$ nodes. The robots have no common chirality and
  do not know $n$.
- **The robots.** $k=4$ identical robots, each with a light of one of $\kappa=2$ colours, $G$ and
  $W$. The light is the robot's only memory.
- **The view.** With $\varphi=1$, a robot on node $v_i$ sees $(M_{i-1},\,c_r,\,M_i,\,M_{i+1})$. Here
  $M_j$ is the multiset of colours on node $v_j$, which gives strong multiplicity detection, and
  $c_r$ is the robot's own colour. The robot cannot tell its forward view from its backward view.
- **The table.** A rule's guard $(L,(X)S,R)$ means: the robot has colour $X$, the other robots on its
  node have colours $S$, and its neighbouring nodes hold exactly $L$ and $R$. The movement "←"
  ("→") means "towards the side that holds $L$ ($R$)". A view that is the mirror image of a guard
  triggers the mirrored movement. A view that matches no guard means that the robot does nothing.
  If a robot's two views coincide and its rule moves it, the adversary picks the direction. **No
  rule of PAIRS moves a robot whose view is symmetric**, so all of its executions are
  deterministic.
- **Towers.** Several robots may share a node. Following the guard convention of [Ooshita2022Ring]
  §2.4, a guard with a single colour in its middle column matches only a robot that is alone on its
  node.
- **The scheduler.** FSYNC: at every round, every robot that has not crashed executes
  Look–Compute–Move.
- **Crashes.** At most $f=1$ robot crashes, at any time, possibly "between two consecutive phases"
  ([Ooshita2024Crash] §2.1). A crashed robot never moves or changes colour again, stays visible, and
  looks exactly like a correct robot of its colour.
  - PAIRS never changes a colour, so a crash between Compute and Move is the same as a crash at
    the start of that round.
  - "Robot $r$ crashes at time $c$" therefore means that $r$ executes rounds $0,\dots,c-1$ and
    nothing afterwards, for some $c\ge0$.
- **The start.** The algorithm chooses it, as in [Ooshita2022Ring] and [Ooshita2024Crash].
- **The goal.** Terminating exploration:
  1. every node is visited by some robot; and
  2. from some time on no **correct** robot is enabled.

  For condition 2 we also give the literal reading of [Ooshita2022Ring] Def. 2, in which no robot
  at all, crashed robots included, is enabled (Theorem 1′). [Ooshita2024Crash] does not define
  terminating exploration with crashes. The task brief for this project uses "all correct robots
  eventually stop forever", which is condition 2.

## 2. The literature

Read locally with `pdftotext`: [Ooshita2022Ring] (Ooshita–Tixeuil, *Ring exploration with myopic
luminous robots*, Inf. Comput. 2022, and arXiv 1805.03965), [Ooshita2024Crash] (Ooshita, Kitamura,
Kakugawa, Kamei, Shibata, Sudo, OPODIS 2024, LIPIcs 12) and [Ooshita2025Colors] (CANDAR-W 2025).
Earlier literature checks: §2.3 of `proof/crash-terminating-colours-f1.md` and of
`proof/crash-terminating-colours.md`. They covered OpenAlex, forward citations and the arXiv API.

| Paper | Model | Result | Bearing on our question |
|---|---|---|---|
| [Ooshita2022Ring] Thm 8, 9, 11 | Ring, $\varphi=1$, FSYNC, no faults | Terminating exploration: 2 robots impossible; 3 robots with 2 colours suffice (Algorithm 2); no universal algorithm with 3 robots and 2 colours | Supplies the rules we reuse. Says nothing about crashes. |
| [Ooshita2024Crash] Thm 2, Alg. 1, §5 | Ring, FSYNC, $\varphi\ge1$, $f$ crashes | Perpetual exploration: $f+2$ robots are necessary and sufficient, the latter with $3f+2$ colours. §5 asks the terminating question and says that one extra robot and one extra colour "is sufficient" (no proof). | Poses the question; does not answer it. |
| [Ooshita2025Colors] | Same, perpetual | Trade-offs $(6f+3,1)$, $(4f+2,2)$, $(2f+2,O(\log f))$ | Perpetual only. No termination. |
| `proof/crash-terminating.md` (ours) | Same, terminating | $f+2$ robots impossible; $f+3$ robots with 1 colour impossible | Gives the lower bound $c_T(1)\ge2$ that we match. |
| `proof/crash-terminating-colours.md` (ours) | Same | $c_T(f)\ge\lfloor (f+2)/2\rfloor+1$; residue for $f=1$ (Prop. D) | The residue shape (two G–W pairs on either side of a long gap) is exactly the shape of PAIRS. |
| `proof/crash-terminating-colours-f1.md` (ours) | Same | Claims Theorem F | Refuted here (§4.6). |

**Search this session (22 October 2026).** One extended web search, "crash-tolerant terminating
exploration myopic luminous robots ring two colors 2025 2026". It returned only the OPODIS 2024
paper, the CANDAR-W 2025 paper ([IEEE Xplore 11318901](https://ieeexplore.ieee.org/document/11318901/),
perpetual) and the fault-free ring papers
([arXiv 1805.03965](https://arxiv.org/pdf/1805.03965);
[Inf. Comput. 2023, visibility more than one](https://www.sciencedirect.com/science/article/abs/pii/S0890540123000378)).
No paper on terminating exploration with crashes was found.

**Verdict.** We know of no published answer. Confidence that the result is new: about 85%. The
access gaps are the same as in the earlier reports: DBLP behind a bot check, the Semantic Scholar
API rate-limited, Google Scholar not queried directly. A late-2026 proceedings paper could
therefore be missing.

The construction is so close to Algorithm 2 that the authors of [Ooshita2024Crash] may know it
informally. Their §5 nonetheless states the question as open.

## 3. Method

The previous report's Theorem F said that a table containing (R1) and (R2) but no blocked-leader
rule and no tower rule must fail. We recomputed its counting step and found the error (§4.6).
Removing it leaves the most naive table as a candidate, so we simulated that table on every crash
choice. It never failed. The proof below is by hand. The simulation is a cross-check and is not a
step of the proof.

A SAT search, which the brief suggested, was not needed once an explicit algorithm was found.

## 4. The result

### 4.1 Algorithm PAIRS

| name | guard | action | meaning |
|---|---|---|---|
| R1 (`0GW`) | $(\varnothing,(G),\{W\})$ | $G$, ← | a lone $G$ with a $W$ on one side and nothing on the other steps away from the $W$ |
| R2 (`0WG`) | $(\varnothing,(W),\{G\})$ | $W$, → | a lone $W$ steps onto its $G$ neighbour's node |
| R3 (`GWW`) | $(\{G\},(W),\{W\})$ | $W$, ← | a $W$ between a $G$ and a $W$ steps towards the $G$ |

**Initial configuration:** $G,W,W,G$ on nodes $0,1,2,3$, one robot per node. Name the robots
$a=G@0$, $a'=W@1$, $b'=W@2$ and $b=G@3$. Call $A=\{a,a'\}$ and $B=\{b,b'\}$ the two **teams**.

The reflection $x\mapsto 3-x$ maps the pattern to itself and exchanges $a\leftrightarrow b$ and
$a'\leftrightarrow b'$. Because the table is reflection-consistent, a crash of a robot of $B$ is the
mirror image of a crash of the corresponding robot of $A$.

**Two facts used throughout.**

- **(T) Tower freeze.** Every guard has a single robot in its middle column. So a robot that shares
  its node with another robot is never enabled.
- **(L) Lone freeze.** A robot with two empty neighbouring nodes is not enabled. If a lone robot
  sees exactly one occupied neighbouring node, it is enabled only in two cases: it is a $G$ that
  sees a single $W$ (R1), or a $W$ that sees a single $G$ (R2).

### 4.2 The fault-free execution

Write $d(t)=n-2t-4$. While $d(t)\ge0$, the configuration at time $t$ is

$$a@{-t},\quad a'@{-t+1},\quad b'@{t+2},\quad b@{t+3}\qquad(\text{mod }n).\tag{F}$$

The arc from $b$ to $a$ that avoids the other robots (the **far arc**) then has exactly $d(t)$
empty nodes.

*Proof of (F) by induction on $t$.*

- **Time 0** is the initial pattern.
- **Round 0** (the inner robots are adjacent). $a'$ sees $(\{G\},(W),\{W\})$, so R3 moves it to node
  $0$. Symmetrically $b'$ moves to $3$.
- **Rounds $t\ge1$** (the inner $W$'s are at distance $2t+1\ge3$). $a'$ sees $(\varnothing,(W),\{G\})$,
  so R2 moves it to $-t$.
- **The leaders, round $t\ge0$** (needs $d(t)\ge2$). $a$ sees $(\varnothing,(G),\{W\})$, because its
  outer neighbour $-t-1$ is empty when $d(t)\ge1$. So R1 moves it to $-t-1$. The same holds for
  $b$, and the two leaders land on different nodes when $d(t)\ge2$.

**Meeting.** $d$ decreases by 2 per round.

- **$n$ even.** $d$ reaches $0$ at $t_0=(n-4)/2$. The configuration is
  $W\,G\,G\,W$ on consecutive nodes.
  1. Each $G$ sees $(\{W\},(G),\{G\})$, which matches no guard. Each $W$ sees
     $(\varnothing,(W),\{G\})$, so R2 moves it onto its $G$.
  2. The result is two adjacent towers $\{G,W\}\{G,W\}$, which are frozen by (T).
- **$n$ odd.** $d$ reaches $1$ at $t_1=(n-5)/2$.
  1. Both $G$'s apply R1 and move into the single middle node $m$. Both $W$'s follow by R2.
  2. The result is $W,\{G,G\},W$. Each $W$ sees $(\varnothing,(W),\{G,G\})$, which matches no guard
     because the side column must be exactly $\{G\}$. The two $G$'s are frozen by (T).

**Coverage.** $A$ swept $[-t,1]$ and $B$ swept $[2,t+3]$. These two arcs together with the far arc
make up the ring, and the far arc has been swept at the meeting. So every node is visited.

**Termination time.** Termination comes at time $t_0+1=n/2-1$ or $t_1+1=(n-3)/2$, and no robot is
enabled afterwards, crashed or not. The formulas need $t_0\ge1$ and $t_1\ge1$, i.e. $n\ge6$. The
cases $n=4,5$ are checked by computer (§5).

### 4.3 One crash

By the reflection symmetry, let the crashed robot belong to $A$, and let it crash at time $c$. If $c$
is at or after the fault-free termination time, the crash changes nothing. So assume $d(c)\ge0$:
the configuration at time $c$ is (F) and every node outside the far arc has been visited.

**Lemma T (a travelling team).** Suppose that at time $s$ the team $B$ is $b'@y$, $b@y+1$, that
nodes $y-1$ and $y+2$ are empty, and that each of the two robots is alone. Then $b'$ sees
$(\varnothing,(W),\{G\})$ and $b$ sees $(\{W\},(G),\varnothing)$. So both move $+1$ (R2 and
mirrored R1), and the team keeps its shape.

**Lemma S (a team stops at an obstacle).** Suppose that $b'@y$, $b@y+1$, node $y-1$ is empty, and
node $y+2$ is occupied.

1. $b$ sees $(\{W\},(G),M_{y+2})$ with $M_{y+2}\ne\varnothing$. Under PAIRS this matches no guard,
   since the only guards with own colour $G$ are R1 and its mirror. So $b$ stays.
2. $b'$ sees $(\varnothing,(W),\{G\})$, so R2 moves it onto $b$.
3. From then on both are frozen by (T).

**Case A1: the leader $a$ crashes at time $c$.**

- *Round $c$.* $a'$ is next to $a$. Its view is $(\{G\},(W),\{W\})$ if $c=0$ and
  $(\{G\},(W),\varnothing)$ if $c\ge1$. Either way it moves onto $a$'s node $-c$ (R3 or R2). From
  then on $\{a,a'\}$ is a tower at $-c$: $a$ is crashed and $a'$ is frozen by (T).
- *Team $B$ in round $c$.*
  - If $d(c)\ge1$, $b$'s outer neighbour $c+4$ is empty and $B$ moves to $b'@c+3$, $b@c+4$.
  - If $d(c)=0$, $b$ is adjacent to $a$ and Lemma S applies at once.
- *Afterwards.*
  1. Node $c+2$, behind $b'$, is empty. It cannot be $-c$, since $d(c)\ge0$ gives $n\ge 2c+4$.
  2. By Lemma T, $B$ travels in the $+$ direction until $b$ reaches $-c-1$, next to the tower.
  3. Lemma S then freezes $B$ as a second tower $\{G,W\}$ at $-c-1$.
- *Termination.* All four robots are in towers, so no robot is enabled, crashed or not.
- *Coverage.* $B$ swept every node from $c+3$ to $-c-1$ in the $+$ direction, i.e. the far arc, and
  every other node was visited before time $c$.
- *The extreme case $d(c)=1$* ($n$ odd, $c=t_1$). $b$ moves into the middle node $m=-c-1$ in round
  $c$, which visits it, and Lemma S applies in the next round.

**Case A2: the trailer $a'$ crashes at time $c$.**

- **$d(c)\ge3$.**
  - *Round $c$.* $a$ sees $(\varnothing,(G),\{W\})$ and R1 moves it to $-c-1$. $B$ moves to
    $b'@c+3$, $b@c+4$. Here $b'$ moves by R2 if $c\ge1$, and by mirrored R3 if $c=0$, because then the
    crashed $a'$ is adjacent to it. Lemma T is used only from round $c+1$ on.
  - *After the round.*
    - $a$ is alone with two empty neighbours. Node $-c$ is empty, and node $-c-2\ne c+4$ because
      $d(c)\ge3$. So $a$ is frozen by (L) as long as nothing comes next to it.
    - The crashed $a'@{-c+1}$ also has two empty neighbours.
    - $B$ travels in the $+$ direction (Lemma T) and stays at distance at least $2$ from $a'$,
      since $B$ moves away from it and returns only from the other side, where $a$ blocks it.
  - *Arrival.* While $b$ is at distance $\ge2$ from $a$, $a$ sees nothing. When $b$ reaches $-c-2$:
    1. $b$ sees $(\{W\},(G),\{G\})$, which matches no guard, and $b'$ merges onto $b$ by R2
       (Lemma S).
    2. From then on $a$ sees $(\{G,W\},(G),\varnothing)$, which also matches no guard.
  - *Termination.* Every robot is frozen, and the crashed $a'$ sees $(\varnothing,(W),\varnothing)$
    and is not enabled.
  - *Coverage.* As in A1, plus node $-c-1$, which $a$ visited.
- **$d(c)=2$.** After round $c$, $a@{-c-1}$ and $b@c+4=-c-2$ are adjacent. Lemma S applies to $B$,
  and $a$ ends with the view $(\{G,W\},(G),\varnothing)$. Every robot is frozen and every node is
  visited.
- **$d(c)=1$** ($n$ odd, $c=t_1$).
  1. In round $c$ both $G$'s apply R1 and enter the middle node $m$, and $b'$ follows by R2.
  2. The result is $b'@m-1$, $\{a,b\}@m$, node $m+1$ empty, and the crashed $a'@m+2$.
  3. $b'$ sees $(\varnothing,(W),\{G,G\})$, which matches no guard. The $G$'s are frozen by (T).
     $a'$ sees $(\varnothing,(W),\varnothing)$ and is not enabled.
  4. Node $m$ is now visited. So the exploration terminates with no robot enabled.
- **$d(c)=0$** ($n$ even, $c=t_0$, configuration $b'\,b\,a\,a'$ on consecutive nodes, $a'$ crashed).
  1. $a$ sees $(\{G\},(G),\{W\})$ and $b$ sees $(\{W\},(G),\{G\})$. Neither matches a guard.
  2. $b'$ merges onto $b$ by R2.
  3. After that no correct robot is enabled and every node is visited. The crashed $a'$, however,
     sees $(\varnothing,(W),\{G\})$, which *would* trigger R2.
  4. Termination therefore holds in the sense of the model (no **correct** robot is enabled), but
     not in the literal sense of Def. 2. This is the only such case, and Theorem 1′ removes it.

All cases are covered: the crashed robot is $a$ or $a'$, every value of $d(c)\ge0$ is treated, and
crashes in $B$ are the mirror images. The number of rounds after the crash is at most the length of
the far arc plus 2, so termination comes within $n+1$ rounds. $\square$

**Theorem 1.** For every $n\ge4$, PAIRS from $GWWG$ solves terminating exploration of the
$n$-node ring under FSYNC with $\varphi=1$, with four robots and two colours, despite at most one
crash. Here termination means that from some time on no correct robot is enabled. For $n\ge6$
this follows from §4.2–4.3. For $n\in\{4,5\}$ it follows from the exhaustive check of §5, and that
check also covers $n\le200$.

**Corollary.** $c_T(1)=2$. The lower bound is Theorem B of `proof/crash-terminating.md`.
Equivalently, with $f+3=4$ robots no additional colour is needed for $f=1$.

**Corollary (Algorithm 2 itself).** Started from $GWWG$, the five-rule Algorithm 2 of
[Ooshita2022Ring] has exactly the executions of PAIRS. Its rules `0WW` $(\varnothing,(W),\{W\})$ and
`GWG` $(\{G\},(W),\{G\})$ are never enabled.

*Proof.* A $W$ in either view would have to be alone with a neighbour that is a lone $W$ (for `0WW`)
or lone $G$'s on both sides (for `GWG`). The case analysis above lists every view that occurs, and
neither of these occurs. The machine check in §5 confirms this, including crashes between Compute
and Move. $\square$

### 4.4 Theorem 1′: the literal Definition 2

Add the rule

$$\text{R4: } (\{W\},(G),\{G,W\})::G,\leftarrow .$$

A lone $G$ with a single $W$ on one side and a $\{G,W\}$ tower on the other steps onto the $W$'s
node. This view occurs in only two situations in the executions of §4.3 (items 1 and 2). Item 3 is a remark
about a case where it does not occur.

1. **Case A2, $d(c)=0$, after $b'$ merges.** $a$ sees $(\{W\},(G),\{G,W\})$ and moves onto the
   crashed $a'$, forming a tower. Every robot is now in a tower, so no robot is enabled.
2. **Case A1 with $d(c)\ge1$, when $b$ arrives next to the tower $\{a,a'\}$.**
   1. $b$ moves back onto $b'$'s node while $b'$ moves forward by R2, so the two swap.
   2. $b'$ now sees $(\{G\},(W),\{G,W\})$, which matches no guard. $b$ sees
      $(\varnothing,(G),\{W\})$ and R1 moves it one step back.
   3. After that, $b'$ sees $(\varnothing,(W),\{G,W\})$ and $b$ is a lone $G$ with empty
      neighbours. Neither matches a guard, and the robots in the tower are frozen.
   4. The far arc was swept before the swap. So every node is visited and no robot is enabled.
3. *Remark:* **Case A1 with $d(c)=0$.** This case does *not* produce the R4 view. $b$ sees
   $(\{W\},(G),\{G\})$ in the round in which $a'$ merges, and afterwards $b$ is in a tower.

In every other case the views are as listed in §4.3, and none of them is R4's view or its mirror.
The other rules see the same views as before.

**Theorem 1′.** PAIRS+R4 solves terminating exploration in the strict sense: from some time on no
robot, crashed or correct, is enabled. Exhaustive check: §5.

### 4.5 Why the algorithm survives, in one sentence

Both teams sweep the ring in opposite directions from a common origin, so the unvisited part is
always the single far arc between the two leaders. If a crash kills one team, its survivor freezes
at once (Lemma S, (L), (T)) and serves as the landmark. The other team then sweeps the whole
remaining far arc and stops on reaching that landmark.

This is the "landmark" idea of [Ooshita2024Crash] §5, but here **either team can become the
landmark, after the fact**. That is why no extra colour is needed.

### 4.6 The error in `proof/crash-terminating-colours-f1.md`

PAIRS satisfies all three hypotheses of Theorem F of that report:

1. it contains (R1) and (R2);
2. it has no rule for a blocked-leader view (R3 is a rule for a $W$); and
3. it has no rule for a tower view.

Its residue at the critical time is antiparallel, as Lemma H requires. Theorem F is therefore false.

The faulty step is the claim in Lemma I and §4.5 that the gap arc $[p_2+1,p_3-1]$ "was never
visited by anybody" (and in the proof of Theorem F, that it is not among "the nodes visited before
time $T$"). In the line execution the robots at $p_2$ and $p_3$ start inside the initial pattern of
span $L$. They reach $p_2$ and $p_3$ by unit steps, so they sweep every node of the gap outside the
pattern. With a pattern like $GWWG$, where every node is occupied, the whole gap is visited.

"Without argument" is the precise flaw. The proof of Theorem F lists "the nodes visited before time
$T$" among the visited nodes, then asserts that the gap arc is "in none of these". In general at
most the empty nodes of the initial pattern, i.e. at most $L-4$ nodes, can be unvisited. The same false
claim is in the statement of Lemma I.

The following fall with it:
- Consequence I.1 (the pair "must not stop at the first passage");
- Consequence I.2 (the pair "must survive the first passage"): PAIRS's pair is frozen at the first
  passage, and the algorithm succeeds;
- Corollary F.1, items 2 and 3: a successful table need not match a blocked-leader view or a tower
  view, and PAIRS matches neither;
- Remark F.3 and Corollary F.2;
- the requirements (a)–(d) in the paragraph after that report's header table;
- its §6: the table row "our Theorem F shows that the obvious candidate tables fail", and items 2
  and 3 of the list;
- its §9, wherever it builds on these statements.

Lemma I's direction claim (the survivor travels away from the region and laps the ring) and Lemma K
(the shape of the passage) remain correct as descriptions. Lemma H (parallel residues fail) and Theorem C of `proof/crash-terminating-colours.md`
(whose Step 6 counts the visited set correctly) are not affected.

## 5. Computer checks

Code is in `search/crash-f1-two/`. It is pure Python, ran on one core,
and took about 25 s of CPU in total.

- `sim.py` is an exhaustive simulator of PAIRS. For every $n\in[4,200]$ it runs:
  - the crash-free execution, and
  - every single crash (each of the 4 robots, each crash time $c$ from $0$ to the crash-free
    termination time $+2$).

  It checks that a configuration with no correct robot enabled is reached (a repeated state would
  count as a failure) and that every node is visited.

  **Result: 0 failures.** In 198 runs the only remark is the one predicted in §4.3, Case A2 with
  $d(c)=0$: for even $n$, when a trailer $W$ crashes at $t_0$, the crashed robot is left "enabled".
  The option `--weak` (multiplicity seen as a set) gives the same outcome.
- `try_r4.py` runs the same check for PAIRS+R4. **Result: 0 failures and strict termination in
  every run** (no robot enabled at the end).
- `alg2.py` runs the five rules of Algorithm 2 of [Ooshita2022Ring] from $GWWG$. It searches the
  state space depth-first, with every adversary choice for the symmetric rule `GWG` and every crash
  option, including a crash after Compute and before Move, for $n\in[4,60]$. **Result:** no frozen
  configuration has an unvisited node, and the rules `0WW` and `GWG` are **never enabled**. So the
  executions are those of PAIRS.
- `trace.py n r c [--r4]` prints an execution.

**The referee's independent check** (`search/crash-f1-two/review/`, written from scratch from the
papers). It searches every crash time, every crash phase (before Look, or between Compute and Move)
and every adversary direction, and detects cycles. For PAIRS, PAIRS+R4, Algorithm 2 and
Algorithm 2+R4, $4\le n\le60$, it found **0 failures**.
- A crashed robot is left enabled only for PAIRS and Algorithm 2, in 2 runs per even $n$ (exactly
  Case A2 with $d(c)=0$ and its mirror).
- The time bounds hold exactly for $4\le n\le200$, and weak multiplicity gives 0 failures.
- Deleting `GWW` or `0WG` makes the check fail, so it does detect failures.
- `0WW` and `GWG` are never enabled.
- Theorem F's own adversary, run on PAIRS ($T=16$, $N_0=62$): all 32 gap nodes were visited before
  $T$, and every ring with $62\le n\le201$ is fully explored and terminates.

## 6. Caveats

- **Termination with crashes.** In Theorem 1 the final configuration may contain a crashed robot
  whose view matches a rule. Theorem 1′ removes this at the cost of one rule. We regard condition 2
  of §1 as the intended definition, because a crashed robot never acts.
- **Model specifics.** The algorithm relies on two points of the model.
  - The guard convention: a guard matches only a robot that is alone on its node, as in
    [Ooshita2022Ring] §2.4. Under this convention the towers freeze.
  - The algorithm-chosen start, as in all of these papers.

  Strong multiplicity detection is not needed (the `--weak` check). Exclusivity is not respected:
  towers are formed, as in Algorithm 2.
- **Schedulers.** The result is for FSYNC. Under SSYNC the two robots of a team can be separated,
  and [Ooshita2024Crash] shows that robot counts grow there, so nothing transfers.
- **Hand proof versus check.** The hand proof covers $n\ge6$, and the small cases rest on the
  simulation. The simulation is exhaustive for $n\le200$, and the dynamics do not depend on $n$
  beyond the parity of the meeting.

## 7. What remains open

1. For $f\ge2$ with $f+3$ robots, $\lfloor (f+2)/2\rfloor+1\le c_T(f)\le 3f+3$, and the upper bound
   is still the unproved remark of [Ooshita2024Crash].
   - PAIRS does not generalise directly. With two crashes, killing one robot in each team at time 0
     stops all exploration.
   - Natural next question: can $f=2$ be done with 5 robots and 3 colours?
2. Whether the trade-off changes with more robots. For example, can $f+4$ robots use two colours
   for some $f\ge2$?
3. $\varphi\ge2$, and SSYNC/ASYNC versions of the terminating problem with crashes.
4. Our own reports need correcting: `proof/crash-terminating-colours-f1.md` (Theorem F and its
   corollaries) and the files that state the old status: `AGENTS.md` (which lists $f=1$ with two colours as open),
   `README.md` (line 187), `verify/survey/NEW-RESULTS.md` (line 13), and the site page built from
   `crash-terminating-colours-f1`.
   Those files belong to the main session and were not edited here.

## 8. Corrections applied (after refereeing)

- **E1.** Completed the list of refuted statements of `crash-terminating-colours-f1.md` (§0 and §4.6):
  Consequence I.2, Corollary F.1 items 2–3, the header requirements (a)–(d), and §6 items 2–3. Located
  the faulty step as the referee does: §4.5 "Counting", the last paragraph of the proof of Theorem F,
  and the statement of Lemma I. Listed `README.md` and `verify/survey/NEW-RESULTS.md` in §7.
- **E2.** The §0 table now says "hand proof for $n\ge6$", consistent with §4.2 and Theorem 1.
- **E3.** §4.3, Case A2 with $c=0$: $b'$ moves by mirrored R3, not by R2.
- **E4.** §4.4: "two situations"; item 3 is now a remark.
- Added the referee's independent simulator results to §5.
