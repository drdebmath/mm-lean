# Dispersion on rectangular oriented grids: rooted dispersion in $O(\sqrt k + k/W)$ rounds

Survey entry: `problems/dispersion.json`, variant `grid-oriented`, first `open` item:

> "Rectangular $W \times H$ oriented grids with $W \le H$: from a corner at most $W(t+1)$ nodes
> are reachable in $t$ rounds, so $\lceil k/W\rceil - 1$ rounds are needed; an algorithm matching
> a bound that depends on $W$ and $H$, with local communication and no knowledge of $W$ and $H$,
> is open [Kumar2026Grid]."

## Corrections applied

The referee report `proof/dispersion-rectangular-grid-review.md` (accept with minor corrections;
no mathematical error) asked for the following, all applied:

* **M1.** §1 now says that MA is an algorithm for rooted starts only and is not correct from
  other starts.
* **T1.** §3 and Theorem 3 now state that a direction is closed on the back-step that reaches
  $v$, with no idle round; the bound $9r^*$ for $k\le3$ needs this, and it is tight at $k=2$.
* **C1.** The Corollary no longer calls its bound "the bound asked for": it settles the rooted
  (corner) instance, and the question for arbitrary starts stays open.
* **Lemma 2.** $\Theta$ is meant for $k\ge2$ (at $k=1$, $r^*=0$).
* **S1, S2.** `rooted_sim.py` now contains the thin-grid run, tests both orientations, and its
  docstring says that it simulates per team. §5 records the referee's independent checks.

## 0. Status in one paragraph

* **Rooted configurations (all $k$ agents on one node $v$, any $v$, corner included): solved.**
  The algorithm *Measure-and-Assign* (MA, §3) disperses the agents in at most $9\,r^*(v,k)$
  rounds, where $r^*(v,k)$ is the smallest $t$ with $|B(v,t)\cap G|\ge k$. Every algorithm needs at
  least $r^*(v,k)$ rounds on that instance, so MA is optimal up to a factor 9 **on every instance**
  ($W$, $H$, $v$ and $k$), not only in the worst case. In closed form,
  $r^*(v,k)=\Theta(\sqrt k + k/W)$ for every $v$ (Lemma 2). MA uses local communication only,
  $O(\log k)$ bits per agent, no knowledge of $W$, $H$, $n$ or $k$, and every agent terminates
  explicitly (it knows that it is done). A simulation checks it on every rectangle up to
  $10\times10$, every root and every $k\le WH$ (§5).
* **The rooted case is easy for a reason specific to it:** co-located agents can count
  themselves at round 0, so the group knows $k$ and every agent its rank, and the group can
  measure the rectangle around $v$ by doubling. The open question as Kumar et al. pose it is
  for **arbitrary initial configurations** (their model); for those we prove only that the
  target is right — the optimal worst-case time is exactly $R(k)=\max_v r^*(v,k)=\Theta(\sqrt k+k/W)$
  even for a centralised algorithm (Proposition 4) — and we record what the literature gives
  ($O(k)$ by [KKMS25]; $O(\sqrt k)$ by SRC when $W\ge 2\lceil\sqrt k\rceil$, conditional on SRC's
  unchecked proofs). **A distributed $O(\sqrt k + k/W)$ algorithm from arbitrary configurations
  remains open.**

## 1. The model

From Kumar, Molla, Pattanayak, Pramanick, *Beyond the Boundary: Optimal Grid Dispersion by
Spread, Reverse, and Collect*, arXiv 2610.16935v1 (12 Oct 2026), §2, transposed to a rectangle:

* **Graph.** $G=[0,X-1]\times[0,Y-1]$ with $\{X,Y\}=\{W,H\}$, $W\le H$, $n=WH$. Nodes are
  anonymous, have no memory. Each node has ports North, East, South, West, labelled
  consistently at every node (an **oriented** grid); a port is absent exactly when the node is on
  the corresponding side of the boundary, so an agent detects the boundary locally. Agents do
  *not* know which axis is the short one.
* **Agents.** $k\le n$ agents with unique identifiers of $O(\log k)$ bits; $O(\log k)$ bits of
  persistent memory. Agents know neither $n$, $W$, $H$, the diameter nor $k$.
* **Time.** Synchronous: all agents start at round 0 and execute Communicate–Compute–Move in
  every round. Communication is **local**: an agent reads the states of all agents on its node.
  Any number of agents may share a node or an edge; no edge-crossing detection.
* **Task.** From the initial configuration (rooted: all agents on one node $v$; general:
  arbitrary), reach a configuration with at most one agent per node, after which no agent moves;
  Kumar et al. also require that "every agent stops". MA gives explicit termination: each
  agent enters a terminal state and knows it.
* **Scope of MA.** MA (§3) is an algorithm for the class of **rooted** starts only: its agents
  learn $k$ at round 0 because they start together. From a non-rooted start it is not correct
  (separate groups would each compute their own "$k$" and could choose the same targets).
* **Time measure.** Rounds until the dispersed configuration is reached and all agents have
  stopped; worst case over the adversary's choices (here only $G$, $v$ and the identifiers).

## 2. The literature

| paper | model | result | answers / implies the question? |
|---|---|---|---|
| Kumar, Molla, Pattanayak, Pramanick 2026, arXiv 2610.16935 (SRC) | oriented **square** grid, any configuration, local, sync, no knowledge | $O(\sqrt k)$ rounds, $O(\log k)$ bits | Poses the question (§6). Square only: its boundary rule (bounce / whole-grid sweep at $\gamma>\sqrt n$) fails when a sweep exceeds $W$ but not $H$. Proofs not independently checked (survey notes three gaps). |
| Kshemkalyani, Molla, Sharma, WALCOM 2020 / arXiv 1812.05352, §5.4 | rectangular $x\times y$ grid, any configuration, local, sync; **$x,y$ known** ("Suppose the values of $x$ and $y$ are known to robots") | $O(\min(k,\max(x,y)))=O(\min(k,H))$ rounds, $\Theta(\log k)$ bits; $O(\sqrt k)$ on squares with global communication | Does not answer: needs $W,H$, and $\min(k,H)\gg\sqrt k+k/W$ when e.g. $W=H$, $k=o(n)$. Matches the bound when $k=\Theta(WH)$. |
| Kshemkalyani, Kumar, Molla, Sharma, SPAA 2025, arXiv 2503.16216 [KKMS25] | arbitrary graphs, any configuration, local communication, sync | $O(k)$ rounds, $O(\log(k+\Delta))$ bits | Implies $O(k)$ on rectangles; matches $\Theta(\sqrt k + k/W)$ only for $W=O(1)$. |
| Pattanayak et al., DISC 2025 BA | arbitrary graphs, async | optimal async dispersion | Not grid-specific; no. |
| Banerjee, Kumar, Molla 2024 (arXiv 2405.02002), 2025 (arXiv 2410.17813) | square grids, oriented / unoriented, crash / Byzantine | $O(\sqrt n)$ rounds | Square grids, bound in $n$; no. |
| Himani, Pandit 2025; Himani, Gorain, Pandit | triangular grids; tori | $O(\sqrt n)$-type bounds | Other topologies; no. |
| Augustine, Moses 2018 | rooted dispersion, general graphs (DFS) | $O(\min(m,k\Delta))$ rounds | Rooted DFS gives $O(k)$ on grids; no. |

**Verdict.** No paper we found gives an algorithm matching $\Theta(\sqrt k+k/W)$ on rectangular
grids, rooted or general. The rooted result of §4 is elementary (its ingredients — co-located
agents count and rank themselves, then walk to rank-indexed targets — are folklore in rooted
dispersion), so we claim it as a *settlement of the rooted case of the question*, not as a new
technique. Confidence that no published paper states it: moderate–high. SRC is ten days old;
we found no forward citations.

**Searched:** arXiv (abs/HTML), web search in extended mode (DBLP and Semantic Scholar pages come
up through it), the local PDFs of Kumar2026Grid, Kshemkalyani2020Grids, Banerjee2024, Banerjee2025.
**Not accessed:** Google Scholar directly; the last third of the HTML of arXiv 2503.16216 (we
read its model and the theorem table: local communication, general configurations, $O(k)$).

## 3. The method: Measure-and-Assign (MA)

All $k$ agents are on $v$ at round 0. Write $d_D$ for the number of steps from $v$ to the wall in
direction $D\in\{E,W,N,S\}$.

1. **Round 0.** Each agent reads all states on $v$, computes $k$ and its rank $\rho\in\{1..k\}$
   by identifier. If $k=1$ it terminates. If $k\ge4$, the agents form four *teams*
   $T_E,T_W,T_N,T_S$ by $\rho \bmod 4$ (each nonempty); if $k\le3$ the whole group is one team
   that does the four directions one after another.
2. **Phase $i=0,1,2,\dots$, radius $r_i=2^i$** (phase $i$ starts at round $2(2^i-1)$, known to every
   agent from its own round counter). Team $T_D$ walks in direction $D$ until it has taken $r_i$
   steps or the port $D$ is missing at its node, and walks back to $v$; it records
   $c_D=\min(d_D,r_i)$ (exact when the wall was hit). All teams are back at $v$ by round
   $2(2^{i+1}-1)$ and wait there.
3. **Decision**, at round $2(2^{i+1}-1)$, with all agents on $v$. Every agent reads the four $c_D$
   and computes
   $N_i=|\{(a,b)\in\mathbb Z^2: |a|+|b|\le r_i,\ -c_W\le a\le c_E,\ -c_S\le b\le c_N\}|$.
   Since $B(v,r_i)$ never reaches farther than $r_i$ in any direction, $N_i=|B(v,r_i)\cap G|$, and
   likewise $|B(v,t)\cap G|$ is computable for every $t\le r_i$.
   * If $N_i<k$: start phase $i+1$.
   * If $N_i\ge k$: compute $t^*=\min\{t\le r_i: |B(v,t)\cap G|\ge k\}$, list the offsets of
     $B(v,t^*)\cap G$ in a fixed order (by distance, then $a$, then $b$), take the $\rho$-th
     offset $(a,b)$, walk $|a|$ steps East/West and then $|b|$ steps North/South, and terminate.

(For $k\le3$ the single team does the four directions one after another. A direction is
*closed on the back-step that reaches $v$*: in that round's Compute the agents already know
they will be on $v$ after the move, so the next direction (or the decision) starts in the very
next round, with no idle round. Phase $i$ then costs exactly $\sum_D 2\min(d_D,r_i)\le8r_i$
rounds; the decision is the same.)

## 4. The result

**Lemma 1 (lower bound, every algorithm, every instance).** From the rooted configuration at
$v$, every algorithm needs at least $r^*(v,k)=\min\{t: |B(v,t)\cap G|\ge k\}$ rounds.

*Proof.* After $t$ rounds every agent is within distance $t$ of $v$; a dispersed configuration
occupies $k$ distinct nodes of $B(v,t)\cap G$. $\square$

**Lemma 2 (size of $r^*$).** For every $v$ and $k\le WH$:
$$\max\Big(\sqrt{k/2}-1,\ \tfrac{k/W-1}{2}\Big)\ \le\ r^*(v,k)\ \le\ \lceil\sqrt{2k}\,\rceil+\lceil 16k/W\rceil,$$
and at a corner $c$, $r^*(c,k)\ge\max(\sqrt{2k}-2,\ \lceil k/W\rceil-1)$. Hence
$r^*(v,k)=\Theta(\sqrt k+k/W)$ for every root $v$ and every $k\ge2$ (at $k=1$, $r^*=0$).

*Proof.* Lower: $|B(v,t)\cap G|\le\min(2t^2+2t+1,\ W(2t+1))$ (each of the $W$ lines along the long
axis meets $B(v,t)$ in at most $2t+1$ nodes); at a corner,
$\le\min((t+1)(t+2)/2,\ W(t+1))$. Solving $\ge k$ gives the bounds.
Upper: in each axis choose the side of $v$ with more room; this gives a quadrant rectangle
$Q\subseteq G$ with corner $v$ and $a\times b$ nodes, $a\ge X/2$, $b\ge Y/2$. Let
$A=\min(a,b)\ge W/2$, $B=\max(a,b)$, so $AB\ge WH/4$, and $f(t)=|B(v,t)\cap Q|$. Then
$f(t)=(t+1)(t+2)/2$ for $t\le A-1$; $f(t)=A(t+1)-A(A-1)/2\ge A(t+1)/2$ for $A-1\le t\le B-1$;
$f$ is nondecreasing and $f(B-1)\ge AB/2\ge WH/8$. Put $t_0=\lceil\sqrt{2k}\rceil+\lceil4k/W\rceil$.
If $k\le WH/8$: when $t_0\le A-1$, $f(t_0)\ge (t_0+1)^2/2\ge k$; when $A-1\le t_0\le B-1$,
$f(t_0)\ge (W/4)(t_0+1)\ge k$; when $t_0\ge B-1$, $f(t_0)\ge WH/8\ge k$. If $k>WH/8$, the
diameter $X+Y-2<2H\le 16k/W$ already gives $|B(v,t)\cap G|=WH\ge k$. $\square$

**Theorem 3 (rooted dispersion).** From any rooted configuration at any node $v$ of an oriented
$W\times H$ grid, MA disperses the $k$ agents, every agent terminates explicitly, the time is at
most $9\,r^*(v,k)=O(\sqrt k+k/W)$ rounds, and each agent uses $O(\log k)$ bits. The agents know
nothing about $W,H,n,k$, and communicate only when co-located.

*Proof.* *Correctness.* Each agent's walk out and back uses only the presence of ports, so the
$c_D$ are correct and every agent at the decision computes the same $N_i$, the same $t^*$ and the
same ordered list. The algorithm reaches a decision with $N_i\ge k$, since $|B(v,r)\cap G|\ge k$
once $r\ge r^*(v,k)$, and $r^*(v,k)$ is finite because $k\le WH$. At that decision
$t^*=r^*(v,k)$ (the counts for $t\le r_i$ are exact). The list has $|B(v,t^*)\cap G|\ge k$
entries, the ranks are distinct, so the $k$ targets are distinct nodes of $G$. An East/West then
North/South walk between two nodes of the rectangle $G$ stays in $G$ (it is monotone in each
coordinate), so every walk is executable, and each agent knows its target offset. When every
agent has arrived, each node holds at most one agent and no agent moves again.

*Time ($k\ge4$).* Let $I$ be the phase of the final decision. Phases $0..I$ take
$\sum_{i\le I}2\cdot2^i=2^{I+2}-2$ rounds, the final walks take at most $t^*=r^*$ rounds (in
parallel). Since $k\ge2$, $r^*\ge1$; $I$ is the least $i$ with $2^i\ge r^*$ (for $i<I$,
$N_i=|B(v,2^i)\cap G|<k$ means $2^i<r^*$), so $2^I<2r^*$ and
$T<8r^*-2+r^*<9r^*$.
*Time ($k\le3$).* With the bookkeeping of §3 (a direction closed on the back-step that
reaches $v$), a phase costs $\sum_D2\min(d_D,r_i)\le8r_i$. $k=2$: $r^*=1$, $I=0$, $T\le 8+1$. $k=3$: if $r^*=1$ then $T\le9$; if
$r^*=2$ then $v$ has one neighbour, so $W=1$ and $v$ is an end of the path; phases 0 and 1 cost
2 and 4 rounds, the walk 2: $T\le8$. So $T\le 9r^*$ in all cases; the bound is tight ($k=2$
from any interior root: $T=9=9r^*$). One idle round per direction would break it ($T=10$ for
$k=2$ at the centre of $3\times3$, as the referee's first implementation showed).

*Memory.* Identifier and rank and $k$ ($O(\log k)$ bits, identifiers being $O(\log k)$ bits);
$i$, $r_i$, step counter, four $c_D$, the target offset: all at most $r_I<2r^*\le 2(k-1)$
(a connected graph with $\ge k$ nodes has $|B(v,k-1)|\ge k$). Hence $O(\log k)$ bits. The
decision is a local computation that enumerates offsets in $O(\log k)$ working space. $\square$

**Corollary.** Rooted at a corner of a $W\times H$ grid, $W\le H$: the optimal time is
$\Theta(\max(\sqrt k,\ k/W))$, attained by MA within a factor 9 and with lower bound
$\max(\sqrt{2k}-2,\lceil k/W\rceil-1)$; $H$ enters only through $k\le WH$. This settles the
rooted (in particular the corner) instance of the question; the question itself, for arbitrary
initial configurations, remains open (§7).

**Proposition 4 (the target for arbitrary configurations).** Let $R(k)=\max_v r^*(v,k)$. For
*every* initial configuration of $k\le WH$ agents there is a dispersed configuration that each
agent reaches by a path of length at most $R(k)$; so the worst-case optimal time over all
configurations is exactly $R(k)=\Theta(\sqrt k+k/W)$ for an algorithm with full information,
and no model can do better (Lemma 1 at the maximising $v$).

*Proof.* Bipartite graph: agents vs. nodes, edge when the distance is $\le R(k)$. For a set $S$
of agents and any $p$ among their positions, its neighbourhood contains $B(p,R(k))\cap G$, of
size $\ge k\ge|S|$. Hall's theorem gives a perfect matching of agents into nodes; agents move
along shortest paths simultaneously (sharing nodes in transit is allowed). $\square$

**What is known for arbitrary configurations, distributed.** $O(k)$ [KKMS25];
$O(\min(k,H))$ when $W,H$ are known [Kshemkalyani2020Grids]. *Conditional remark:* if
$W\ge2\lceil\sqrt k\rceil$, every SRC sweep has side $\gamma=2\lceil\sqrt m\rceil\le
2\lceil\sqrt k\rceil\le W\le H$, so after a bounce the reflected square always fits and the
whole-grid case never fires; SRC's rules then never see the difference between the rectangle
and a square, and its claimed $O(\sqrt k)=O(\sqrt k+k/W)$ would carry over. This rests on SRC's
proofs, which neither the survey nor we have checked. In the thin regime $W<2\sqrt k$ the gap is
between $O(k)$ and $\Theta(k/W)$, a factor up to $W<2\sqrt k$.

## 5. Computer checks

**Author's script.** `search/grid-dispersion/rooted_sim.py` simulates MA round by round, *per
team* (not as $k$ separate CCM state machines): walks consult only the existence of ports, the
decision uses only the capped wall distances, and final walks are checked to stay in $G$.
* Every $X\times Y$ grid with $X,Y\le10$ — both orientations, the short axis on $x$ and on $y$ —
  every root $v$ and every $1\le k\le XY$: 148 225 instances. All dispersed, with
  $r^*\le T\le9r^*$; largest ratio 9.000 (at $k=2$), 8.412 for $k\ge4$.
* Thin grids $W\in\{1,2,3,5\}$, $H=30$, both orientations, three roots each, all $k$: 1 980
  instances, all correct, largest ratio 9.000 (function `thin`).
* Runtime about 30 s on one core.

**Referee's independent checks** (`search/grid-dispersion/review/`):
* `lemma2_check.py`: Lemma 2 (lower, upper and corner bounds) and the capped ball-count formula
  against brute force, every grid with $W\le12$, $H\le40$, both orientations, every root and
  every $k$: 28.4 million triples, no violation (largest $r^*/\text{upper}$ = 0.222).
* `ma_ccm.py`: an agent-level CCM simulation (each agent its own state machine, random
  identifiers, moves through missing ports rejected, $r^*$ by brute force, both orientations).
  Exhaustive up to $6\times6$ (10 556 instances) and sampled up to $12\times40$ (121 082
  instances): all dispersed and terminated, $r^*\le T\le9r^*$; largest ratio 9.000 at $k=2$
  ($3\times3$, centre), 8.697 for $k\ge4$ (path $1\times40$ from $(0,5)$, $k=39$).

## 6. Caveats

* The rooted result is elementary; its value is to settle the corner instance that the
  question's lower bound uses and to show the lower bound is tight there, on every instance.
* It relies on agents being co-located at round 0 (they learn $k$); this is exactly what
  general configurations lack, and why the question, in Kumar et al.'s model, is really about
  general configurations.
* Constants (factor 9) are not optimised.
* Identifiers of $O(\log k)$ bits are part of the model; with longer identifiers the memory is
  $O(\log k + \text{id length})$.

## 7. What remains open

1. **Arbitrary initial configurations:** a deterministic, local-communication algorithm with
   $O(\sqrt k+k/W)$ rounds and no knowledge of $W,H,k$ (Proposition 4 shows the target is right).
   Kumar et al.'s suggestion — replace the square sweep by a shape that becomes a full-width
   band of length $\Theta(m/W)$ once a sweep has hit both walls of the short axis (detected
   locally; a group then knows $W$, since $W<\gamma$) — is the natural route; the difficulty is
   the interaction of bands and squares of different groups, and SRC's own proofs need checking
   first.
2. Unconditionally, even the wide regime $W\ge2\lceil\sqrt k\rceil$ depends on SRC.
3. Explicit termination from arbitrary configurations (also open on squares, see the survey's
   third open item).
