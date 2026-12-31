# Rooted dispersion of $k<n$ agents on a tree of height $D$: is $\Theta(\min(k,D^2))$ the answer?

Survey entry: `problems/dispersion.json`, variant `tree-rooted`, first `open` item:

> "For $k < n$ the lower bound $\Omega(D^2)$ no longer applies (only $k$ nodes must be reached).
> Whether $O(\min(k, D^2))$ time is achievable, and whether it is necessary, has not been
> addressed."

This report builds on `proof/tree-dispersion-d-squared.md` (the case $k=n$; we cite its
Theorem A and its §4.2 repair of Disser et al.'s proof), on its referee report, and on
`proof/dispersion-more-agents.md`.

## Corrections applied

The referee report `proof/tree-dispersion-k-less-n-review.md` (asymptotics correct; one stated
bound false) asked for E1–E7, all applied here:

* **E1.** Theorem 1's bound $\min(h_k^2,S(S+1)+2k)$ was false: on $k=n=16$ (a path
  $v_0\cdots v_4$ with 11 leaves at $v_4$) $h_k^2=25$ but the time is about $3k$. Corrected:
  $T=h_k^2$ if $h_k\le S=\lceil\sqrt k\rceil$, otherwise $T=S(S+1)+2k-2\le3k+3\sqrt k$;
  always $T\le4\min(h_k^2,k)$ (§0, §4.2, with the referee's proof). The simulator now checks
  phase-2 runs too.
* **E2.** Terminated agents no longer need to be visible: in a run that reaches phase 2, every
  settled agent (the root agent included) stays settled and visible until the end of round
  $P+2k-3$, a round every agent computes from $k$, and terminates then (§1, §4.2).
* **E3.** Phase 2 is Augustine–Moses's *Path-Ring-Tree-LogN* walk; credited (§2, §3, §4.2).
* **E4.** An agent that terminates in a round does so *after* that round's communication (§4.2).
* **E5.** Theorem 3 needs an exploration algorithm that does not use knowledge of $n$ (BFDN
  does not; §4.3); the $+1$ in it was slack and is removed.
* **E6.** §5 now says that the simulator's agents read the live states of co-located agents
  (intra-round communication), not a snapshot.
* **E7.** In Kshemkalyani–Molla–Sharma, $D$ is the diameter (§0, §2).

## 0. Status in one paragraph

**Achievability: solved (yes, and slightly better). Necessity: settled at both ends, refuted in
the middle for the strong model, open in the middle for the local model.** Throughout, $h_k$ is
the depth of the $k$-th shallowest node, so $h_k\le\min(D,k-1)$ and $h_k$ rounds are needed by
any algorithm.

* **Theorem 1 (upper bound, local model).** One deterministic algorithm, *LevelThenTour*, disperses
  $k\le n$ rooted agents on every tree in exactly $h_k^2$ rounds if
  $h_k\le\lceil\sqrt k\rceil$, and otherwise in at most $3k+3\sqrt k$ rounds; always within
  $4\min(h_k^2,k)$ rounds. It terminates, uses $O(\log k+\log\Delta)$ bits plus the identifier, and no knowledge of $n$, $D$,
  $\Delta$ (the agents count $k$ at round 0). So $O(\min(k,D^2))$ is achievable by a single
  algorithm. Each half was known separately ($O(D^2)$ for $k\le n$ with $O(\max(D,\Delta\log k))$
  bits, Kshemkalyani–Molla–Sharma, whose $D$ is the diameter, at most twice the height; $O(k)$, Sudo et al. and Kshemkalyani et al.), but an
  algorithm that does not know $D$ cannot simply pick the better one; ours does both at once
  and with $O(\log n)$ bits.
* **Theorem 2 (lower bounds, any model).** Deterministic, even with global communication,
  labelled nodes and unlimited memory, and knowing $n,k,D$:
  * $\Omega(\min(k,D))$ for every $k\le n$ and $D$ (a broom; also for randomised algorithms);
  * $\Omega(D^2)$ for $3\le D\le c\log k/\log\log k$ (any $n\ge k$): Disser et al.'s revealer
    run with $\lfloor k/2\rfloor$ in place of $n$, so that the revealed tree has fewer than $k$
    nodes; more generally $\Omega\big(D\cdot\min(D,\log k/\log D)\big)$ whenever
    $(D+1)^{12}\le\lfloor k/2\rfloor$.
* **Theorem 3 (strong model, a reduction).** With global communication, rooted dispersion of
  $k$ agents takes at most $2D$ rounds more than *exploring* a tree with fewer than $k$ nodes
  and height at most $D$ with $k$ agents. Plugging in known exploration algorithms:
  * $O(D\log^2 k)$ (Cosson–Massoulié, arXiv Sept 2026, not yet refereed);
  * $O(\sqrt k + D^{3/2}\log k)$ and, for every fixed $\ell$, $O(k^{1-1/\ell}+D^{1+1/\ell}\log k)$
    (BFDN$_\ell$, refereed).

  Hence in the strong model $\min(k,D^2)$ is **not** necessary for $\omega(k^{1/4})\le D\le k^{1-\varepsilon}$
  (refereed) and for $\omega(\log^2 k)\le D\le o(k/\log^2 k)$ (preprint).

**What this settles.** $\Theta(\min(k,D^2))$ is the exact worst-case answer for
$D\le c\log k/\log\log k$ (where it is $\Theta(D^2)$) and for $D\ge \varepsilon k$ (where it is
$\Theta(k)$), in every model from local $O(\log n)$-bit to global unlimited-memory. In between,
the answer depends on the model: with global communication it is $D\cdot\mathrm{polylog}(k)$-ish
(between $\Omega(D\min(D,\log k/\log D))$ and $O(D\log^2 k)$), so any $\Omega(\min(k,D^2))$ bound
there would have to exploit local communication or bounded memory. For the survey's local model
the middle range is open, exactly as in the $k=n$ case.

**Confidence.** Theorem 1 (as corrected): high (full proof below, plus 6 300 random and 1 931
adversarial simulated runs: the time was exactly $h_k^2$ in every phase-1 run and exactly
$S(S+1)+2k-2$ in every phase-2 run). Theorem 2: high (the first item is elementary; the
second is a two-line change to the refereed Theorem A). Theorem 3: high for the reduction; the
$D\log^2k$ instance inherits the status of the 2026 preprint.

## 1. The model

The survey's variant `tree-rooted` (assumptions: static, undirected, $k\le n$, unique
identifiers, no faults, local communication, synchronous, tree, rooted), following
Augustine–Moses [Augustine2018Tradeoffs] and Kshemkalyani et al. [Kshemkalyani2019Efficient,
Kshemkalyani2020Global]:

* An anonymous tree with $n$ nodes, port-labelled (ports $0,\dots,\deg(v)-1$ at $v$, no relation
  between the two ends of an edge), maximum degree $\Delta$. The *root* is the node where all $k$
  agents start; $D$ is the height (eccentricity of the root). The survey writes $D$ for this
  height, as do Disser et al.; for a rooted tree the diameter is between $D$ and $2D$, so nothing
  below changes if $D$ means the diameter.
* $k\le n$ agents with distinct identifiers from a range polynomial in $n$ (so an identifier is
  $O(\log n)$ bits). Deterministic.
* Synchronous rounds. In a round, the agents at a node see one another, exchange information
  and compute; then each agent
  stays or moves along one edge. An arriving agent learns the port by which it entered and the
  degree of the node.
* Local communication: only co-located agents communicate. (Global communication, used for the
  lower bounds and Theorem 3, lets all agents communicate every round.)
* Memory: bits per agent, counting the identifier. Knowledge: none of $n,D,\Delta$; since all
  agents start together, they can count $k$ at round 0.
* **Goal:** a configuration with one agent per node on $k$ distinct nodes, after which all agents
  terminate (stop forever). Time is the number of rounds until all have terminated.
* *Visibility of terminated agents.* Augustine–Moses (§4.1) warn that a terminated agent may be
  invisible to the others, so that another agent settles on its node. Our algorithm (after
  E2) never relies on a terminated agent being seen: every agent that another agent may still
  need to see stays settled and active until no agent moves again. So Theorem 1 holds under
  either convention.

The *strong model* (Disser et al., collaborative tree exploration): labelled nodes, one central
deterministic controller (global communication, unlimited memory), and the children of a node
become known when an agent first stands on it. A dispersion algorithm in any weaker model is a
strategy in the strong model, so strong-model lower bounds transfer (Augustine–Moses §3.1,
Kshemkalyani et al. Thm 2.3).

## 2. Literature

| paper | model | result | answers / implies? |
|---|---|---|---|
| Augustine, Moses, ICDCN 2018 / arXiv 1707.05629 [Augustine2018Tradeoffs] | local, IDs, rooted tree, $k=n$, know $n$ | *Rooted-Tree-LogN*: $O(D^2)$, $O(\log n)$ bits (level-by-level stages); *Path-Ring-Tree-LogN*: the walk "leave by $(p+1)\bmod\deg$, settle on an empty node", $\le2n$ rounds; quotes $\Omega(D^2)$ from Disser et al. | Only $k=n$. For $k<n$ the settled agents of Rooted-Tree-LogN never learn that dispersion is complete (they wait for "fully dispersed" subtrees), so it does not terminate as written. Our phase 1 is a variant with explicit termination; our phase 2 **is** the Path-Ring-Tree-LogN walk, with the bound of $2k-3$ steps for $k<n$. |
| Kshemkalyani, Molla, Sharma, ICDCN 2020 / JPDC 2022 [Kshemkalyani2020Global] | local (rooted tree), global (general); their $D$ is the diameter | Thm 1.3(a)/6.1: rooted tree, $k\le n$, $O(D^2)$ rounds, $O(\max(D,\Delta\log k))$ bits; Thm 2.3: $\Omega(D^2)$ for $k=n$ (existential) | Gives the $O(D^2)$ half for $k<n$, with more memory. Calls $O(D^2)$ optimal, but the lower bound is for $k=n$ only. Does not address $\min(k,D^2)$. |
| Sudo, Shibata, Nakamura, Kim, Masuzawa, DISC 2024 / Distrib. Comput. 2025 [Sudo2024NearLinear] | local, IDs, any graph | rooted $k\le n$: $O(k)$ with $O(\Delta+\log k)$ bits; $O(k\log k)$ with $O(\log(k+\Delta))$ | The $O(k)$ half. |
| Kshemkalyani, Kumar, Molla, Sharma 2025 [Kshemkalyani2025Almost] | local, IDs, any graph | rooted $O(k)$, $O(\log(k+\Delta))$ bits | The $O(k)$ half with log memory. |
| Brief announcement, asynchronous dispersion, ICPP 2026 (abstract only) | ASYNC | $O(k)$, $O(\log(k+\Delta))$ | Not synchronous trees; no $D$-dependence. |
| Disser, Mousset, Noever, Škorić, Steger, TCS 2020 [Disser2020General] | strong, deterministic | Lemma 4.1: revealer forcing $L\binom m2$ rounds on a tree of height $Lm$ and $\le n$ nodes, for $k\le n^{1+1/m}/(6L(m+1)^2(2L)^{1/m})$ | Stated for exploration of all $n$ nodes. Our Theorem 2 reruns it with size parameter $\lfloor k/2\rfloor$ so that it bites for dispersion of $k$ agents. |
| our `proof/tree-dispersion-d-squared.md` (refereed) | strong | Theorem A: $k=n$, $\Omega(D\min(D,\log n/\log D))$; §4.2 repair of Lemma 4.1 | Used verbatim for Theorem 2. |
| Cosson, Massoulié, Viennot, PODC/DISC 2023 (BFDN) [Cosson2023BFDN] | strong (complete communication) | BFDN$_\ell$ (Thm 8): $4n/k^{1/\ell}+2^{\ell+1}(\ell+1+\min(\log\Delta,\log(k)/\ell))D^{1+1/\ell}$; no knowledge of $D$ (doubling depths) | Via Theorem 3, refutes necessity of $\min(k,D^2)$ in the strong model for $k^{1/4}\ll D\le k^{1-\varepsilon}$. |
| Cosson, Massoulié, arXiv 2609.26789 (2026) [Cosson2026Polylog] | strong; edges revealed when an agent is adjacent | Thm 1.2: $2n/k+O(D\log^2 k)$ | Via Theorem 3: $O(D\log^2 k)$ dispersion in the strong model. Unrefereed. |
| Fraigniaud, Gąsieniec, Kowalski, Pelc 2006 (CTE) | write-read | $O(n/\log k+D)$ | Via Theorem 3: $O(k/\log k + D)$ in its model. |
| Bampas, Chalopin, Das, Hackfeld, Karousatou, *Maximal exploration of trees with energy-constrained agents* (arXiv 1802.06636) | agents with energy budgets, global communication | maximise the number of visited nodes; 3-competitive | Closest "visit as many nodes" problem; different objective (energy, not time). Does not imply anything here. |

**Searches.** arXiv/DBLP/Google Scholar-style web searches for rooted dispersion on trees with
$k<n$, "$\min(k,D^2)$", forward citations of Augustine–Moses and Kshemkalyani–Molla–Sharma's
tree results (2022–2026), and partial/"$k$-node" variants of collaborative tree exploration.
Local copies read: Augustine–Moses (§4.4), Kshemkalyani et al. global (Thm 1.3, §6), Sudo et
al., Kshemkalyani et al. 2025, BFDN (Thms 1, 8), Cosson–Massoulié 2026 (Thms 1.1, 1.2, model).

**Verdict.** No paper states a single algorithm with time $O(\min(k,D^2))$, nor any lower bound
for rooted tree dispersion with $k<n$ beyond $\Omega(k)$-type path bounds; nobody has observed
that the strong-model exploration algorithms give $o(\min(k,D^2))$ dispersion. Confidence that
Theorems 1–3 are not already explicit in the literature: medium-high. Theorem 1 is an
engineering combination of known ideas; Theorems 2 and 3 are short reductions.

**Not accessed:** the ICPP 2026 brief announcement (abstract only); the TCS version of Disser
et al. (as in the earlier report).

## 3. Method

1. Upper bound: run level-by-level stages (the Augustine–Moses idea, re-engineered with exact
   timing and an explicit "done" wave) for $\lceil\sqrt k\rceil$ stages, then switch to the
   Euler-tour walk of Augustine–Moses's *Path-Ring-Tree-LogN*, which needs no memory at the
   nodes.
2. Lower bound: reuse the revealer of Disser et al. with size parameter $\lfloor k/2\rfloor$, so
   that the whole revealed tree has fewer than $k$ nodes and the agents are forced below an
   unvisited node.
3. Strong model: a stopping-time reduction from dispersion to exploration of the
   "discovered part", which has fewer than $k$ nodes.
4. A small simulation of the upper-bound algorithm (Section 5).

## 4. Results

Notation: $B(i)$ is the set of nodes at depth $\le i$; $h_k=\min\{i:|B(i)|\ge k\}$;
$S=\lceil\sqrt k\rceil$.

### 4.1 Lower bounds (Theorem 2)

**Theorem 2(a).** For all $k\le n$ and $1\le D\le n-1$, some tree with $n$ nodes and height $D$
needs at least $\min(k-1,D)$ rounds, for every algorithm (randomised, global communication,
full knowledge).

*Proof.* The broom: a path $v_0v_1\cdots v_D$ rooted at $v_0$, and the other $n-D-1$ nodes
attached as leaves to $v_{D-1}$ (so they are at depth $D$; if $n=D+1$ there are none). The nodes
at depth $<D$ are exactly $v_0,\dots,v_{D-1}$, one per depth. If $k\le D$, the $k$ occupied
nodes include one at depth $\ge k-1$. If $k>D$, some occupied node has depth $D$. An agent moves
one edge per round. $\square$

**Theorem 2(b).** Let $k'=\lfloor k/2\rfloor$, $D\ge3$, $(D+1)^{12}\le k'$ and $k$ large enough.
Put $m=\min\big(D-1,\lfloor \ln k'/(6\ln(D+1))\rfloor\big)$ and $L=\lfloor (D-1)/m\rfloor$. For
every $n\ge k$ and every deterministic strong-model strategy for $k$ agents there is a tree
with exactly $n$ nodes and height exactly $D$ on which dispersion is not reached within
$L\binom m2$ rounds. In particular the time is $\ge\binom{D-1}2\ge D^2/16$ for
$D\le c\log k/\log\log k$ ($c<1/6$), and $\Omega(D\log k/\log D)$ above that, while
$(D+1)^{12}\le k'$.

*Proof.* Run the revealer of Disser et al. (with the repair of §4.2 of
`proof/tree-dispersion-d-squared.md`) with parameters $(k',L,m)$ against the $k$ agents. The
hypotheses of Lemma 4.1 are checked exactly as in Theorem A of that report, with $n'$ replaced
by $k'$: there they were verified for any number of agents $\le 3n'$, and here
$k\le 2k'+1\le3k'$. The run gives, at round $t^*=L\binom m2$:
* the revealed tree $T^*$ has height $Lm\le D-1$ and at most $\tfrac76k'\le\tfrac7{12}k<k$ nodes;
* a vertex $v\in S_{m-1}$ that is unvisited at round $t^*$, below which the revealer attached a
  path and a star whose leaves (at depth $Lm$) are unvisited; let $w$ be one such leaf.

Pad at $w$ as in Theorem A: a path of $D-Lm-1$ new vertices and $r=n-|T^*|-(D-Lm-1)\ge
k-\tfrac7{12}k-D\ge1$ leaves at its end. The final tree has exactly $n$ nodes and height
exactly $D$, and every node outside $T^*$ is a proper descendant of $v$. The strategy is
deterministic and every attachment was made below an unvisited vertex, so its run on the final
tree coincides with the game up to round $t^*$. Up to round $t^*$ no agent has stood on $v$,
hence every agent is on a node of $T^*$; since $|T^*|<k$, the agents are not on $k$ distinct
nodes. So dispersion is not reached within $t^*$ rounds. The arithmetic ($L\binom m2\ge
(D-1)(m-1)/4$; exact value $\binom{D-1}2$ when $m=D-1$, $L=1$) is that of Theorem A. $\square$

*Remark.* Theorem 2(b) does not need $n\ge 7k/6$ or any relation between $n$ and $k$ beyond
$n\ge k$: the whole hard instance lives in the top $<k$ nodes, and the rest of the $n$ nodes is
hidden below $w$. Both bounds hold against algorithms that know $n$, $k$ and $D$.

### 4.2 The algorithm *LevelThenTour* (Theorem 1)

All agents keep the global round counter $t$ (they start together) and $k$. Stage $i\ge1$
occupies rounds $t\in[i(i-1),\,i(i+1))$, and $\rho=t-i(i-1)\in[0,2i)$ is the round within the
stage. Phase 1 consists of stages $1,\dots,S$; phase 2 starts at round $P=S(S+1)$.

**Roles.** *Explorer* (unsettled), *settled* (at its *home* node; stores its depth $d$, the port
$\mathit{up}$ at home towards the parent, the port $\mathit{back}$ at the parent towards home, a
count $F$, a flag $\mathit{done}$), *terminated* (stays at home forever). An agent that terminates in a round does so *after* the
communication step of that round, so the agents present in that round still read its state
(E4).

**Round 0.** The smallest identifier at the root settles there (the *root agent*, depth 0). It
never moves; it terminates when the done wave starts at the root (round 0 of the done stage,
told by the explorers there) or, in phase 2, at the end of round $P+2k-3$. If $k=1$ it
terminates at once. The others are explorers.

**Invariant $I_i$ (at round $i(i-1)$, start of stage $i\le S$, if not finished).** Every node of
depth $<i$ hosts a settled agent at home, except that the depth-1 agents are at the root;
nodes of depth $\ge i$ are empty; all explorers are at the root, and there are $k_i\ge1$ of
them; every settled agent $x$ at depth $d$ holds $F(x)=$ the number of depth-$i$ nodes in the
subtree of its home (for $d=i-1$: its number of children). For $i=1$, the root's children are
the depth-1 nodes.

**Stage $i$ (phase 1), schedule of a settled agent at depth $d$** ($1\le d\le i-1$):
* *down-sweep:* it is at its parent's node at round $\rho=d-1$ and at home at $\rho=d$. (For
  $d\ge2$ it moves up in round $d-2$ and down in round $d-1$; a depth-1 agent is at the root at
  $\rho=0$ and moves down in round 0.)
* *convergecast:* at home at $\rho=2i-d$ it sets $F$ to the sum of the $F$-values reported by
  the children present (or, if $d=i$, to its number of children, $\deg-1$); it moves up in
  round $2i-d$, is at the parent at $\rho=2i+1-d$ (reporting $F$), and moves down in round
  $2i+1-d$ — except $d=1$, which stays at the root into round 0 of stage $i+1$.

Agents that settled in this stage (depth $i$) take part only in the convergecast. The two parts
of the schedule never collide: they use rounds $\le d$ and $\ge 2i-d\ge i+1$.

**Explorers in stage $i$.** At round $\rho=r$ ($0\le r\le i-1$) the explorers at a node $u$ of
depth $r$ see the settled children of $u$, each reporting $(\mathit{back},F)$; if $r=i-1$ they
instead treat every port of $u$ except the parent port (read from $u$'s settled agent) as a
child with demand 1. At $r=0$ the root's explorers compute $F(\mathrm{root})=\sum F$ and set
$\mathit{done}:=[k_i\le F(\mathrm{root})]$. They sort themselves by identifier and the child
ports by number, and fill the demands greedily; an explorer that gets a port moves through it,
the others stay. An explorer that arrives at depth $i$ (at round $\rho=i$) settles there with
$\mathit{up}:=$ its entry port, and terminates at once if $\mathit{done}$.

**The done wave.** In a stage with $\mathit{done}$, a settled agent learns $\mathit{done}$ at
round $\rho=d-1$ at its parent's node (from the explorers for $d=1$, from the parent for $d\ge2$),
moves home, tells its children at $\rho=d$ (they are there), and terminates at the end of round
$\rho=d$, after that communication. In round $\rho=i-1$ the explorers at a depth-$(i-1)$ node also
read that node's $\mathit{up}$ port before its agent terminates.

**Phase 2 (if stage $S$ ended without done)** — Augustine–Moses's *Path-Ring-Tree-LogN* walk.
In round $P$ every settled agent goes home (only the depth-1 agents are away, at the root) and
from then on stays there, settled and visible. From round $P$ the explorers move as one group:
at a node with no settled agent, the smallest identifier settles there; the rest leave by port
$0$ (first move, from the root, in round $P$) or by port $(p+1)\bmod\deg$ where $p$ is the port
by which they entered. (In round $P$ the group and a depth-1 agent may traverse the same edge;
both arrive at the child in round $P+1$, so the child is seen occupied.) At the end of round
$P+2k-3$, which every agent computes from $k$, every settled agent terminates; by Lemma 2 the
group is empty by then.

**Lemma 1 (phase 1).** If $I_i$ holds and $k_i>F(\mathrm{root})$, then after stage $i$ every
node of depth $\le i$ is occupied and $I_{i+1}$ holds with $k_{i+1}=k_i-F(\mathrm{root})$. If
$k_i\le F(\mathrm{root})$, then all agents have terminated by round $i(i-1)+i=i^2$, on distinct
nodes.

*Proof.* *Timing.* By the schedule, at round $\rho=r$ the explorers at a depth-$r$ node $u$
meet the agent of $u$ (for $r\ge1$ it was at its parent at $\rho=r-1$ and is home at
$\rho=r$) and all its settled children (depth $r+1$, at the parent at
$\rho=r$). For $r<i-1$ every child of $u$ has depth $\le i-1$ and is occupied by $I_i$, so
every child port is reported, with the correct $F$; the unreported port is the parent port.
*Flow.* Let $a(u)$ be the number of explorers reaching $u$. At the root $a=k_i$ and the greedy
sends $\min(F(c),\text{remaining})$ to child $c$ in port order; at other nodes $a(u)\le F(u)=
\sum_c F(c)$, so every arriving explorer is sent on, and $a(c)\le F(c)$. At depth $i-1$ each
child receives $\le1$ explorer. Hence every explorer that leaves the root ends at a distinct
depth-$i$ node, and no explorer is stranded away from the root. If $k_i>F(\mathrm{root})$, every
child $c$ gets exactly $F(c)$, so every depth-$i$ node receives exactly one explorer, and
$k_i-F(\mathrm{root})\ge1$ explorers stay at the root. *Convergecast.* The new depth-$i$ agents
know their number of children; an agent at depth $d<i$ is home at $\rho=2i-d$ and its children
are there then (they arrive at $\rho=2i+1-(d+1)$); summing gives the number of depth-$(i+1)$
nodes in its subtree. The depth-1 agents end at the root at $\rho=2i$, which is round 0 of stage
$i+1$; all others are home then (depth $d\ge2$ returns home at $\rho=2i+2-d\le2i$). So
$I_{i+1}$ holds. *Done.* If $k_i\le F(\mathrm{root})$ all explorers settle at distinct depth-$i$
nodes at round $\rho=i$ and terminate. A depth-$d$ agent ($d\le i-1$) is at its parent at
$\rho=d-1$; the parent learned done at $\rho=d-2$ and is home at $\rho=d-1$ (for $d=1$ the
explorers are there at $\rho=0$). By induction every settled agent learns done, is home at
$\rho=d\le i-1$, and terminates there. Occupied nodes are distinct throughout. $\square$

**Lemma 2 (phase 2; the walk is Augustine–Moses's).** If phase 2 starts with $g\ge1$ explorers
at the root and $k-g$ agents settled on distinct nodes, the last explorer settles after at most
$2k-3$ steps of the walk, i.e. in a round $\le P+2k-3$, and all agents end on distinct nodes.

*Proof.* In a tree, the walk "first port 0 at the root, then leave by $(p+1)\bmod\deg$ after
entering by $p$" is an Euler tour of the tree from the root (each edge is traversed once down
and later once up). After $j$ steps it has traversed a set $E_j$ of distinct edges and visited
the $|E_j|+1$ nodes of a subtree. Let $j$ be the step at which the last explorer settles. That
step enters a node for the first time (only an unvisited node can be empty), so it traverses a
new edge downwards and $j\le2|E_j|-1$. Every node visited by then is occupied (it was already,
or an explorer settled there), so $|E_j|+1\le k$. Hence $j\le2k-3$. The tour cannot end first,
since then all $n\ge k$ nodes would be occupied while an explorer is still unsettled. The group
is at the node of step $j$ in round $P+j\le P+2k-3$. $\square$

**Theorem 1 (corrected, E1).** *LevelThenTour* disperses $k\le n$ rooted agents on any tree
and all agents terminate. With $S=\lceil\sqrt k\rceil$ and $k\ge2$, the time $T$ is:
* exactly $h_k^2$ if $h_k\le S$;
* exactly $S(S+1)+2k-2\le3k+3\sqrt k$ if $h_k>S$.

In all cases $T\le4\min(h_k^2,k)$, so $T=O(\min(h_k^2,k))=O(\min(D^2,k))$. Memory:
$O(\log k+\log\Delta)$ bits plus the identifier, i.e. $O(\log n)$; no knowledge of $n,D,\Delta$.
No agent ever needs to see a terminated agent.

(The earlier statement "within $\min(h_k^2,S(S+1)+2k)$" was false: for $k=n=16$ and the path
$v_0\cdots v_4$ with 11 leaves at $v_4$, $h_k=5$ and $h_k^2=25$, but phase 2 is used and
$T=20+32-2=50$.)

*Proof.* By Lemma 1, the done condition $k_i\le F(\mathrm{root})$ holds first at stage
$i=h_k$, since it says $|B(i)|\ge k$ (the $k-k_i$ agents already settled occupy $B(i-1)$, plus
the root). If $h_k\le S$ the algorithm ends at round $h_k^2$: the explorers settle and
terminate at round $\rho=h_k$ of stage $h_k$, and the root agent and every other settled agent
terminate earlier, in the done wave. Otherwise phase 1 ends at round $P=S(S+1)$ with $I_{S+1}$,
and by Lemma 2 the group is empty by the end of round $P+2k-3$, when all settled agents
terminate; so $T=P+2k-2$ rounds. *The bound $4\min(h_k^2,k)$* (the referee's proof): in phase
1, $T=h_k^2$ and $h_k^2\le S^2\le(\sqrt k+1)^2\le4k$. In phase 2, $h_k\ge S+1$ gives $h_k^2>k$,
so $\min(h_k^2,k)=k$; and $S^2+S\le2k+2$ for all $k\ge2$ (check $k\le9$ directly, and use
$S<\sqrt k+1$ for $k\ge9$), so $T\le4k$. Also $S(S+1)<(\sqrt k+1)(\sqrt k+2)$ gives
$T\le3k+3\sqrt k$. *Memory.* Depth and stage counter
$\le S+1$, round counter $\le 4k$; $F$ can be capped at $k$ without changing any decision
(demands are compared with at most $k$ explorers); ports $O(\log\Delta)$. Within a round an
explorer finds its port from its rank among the explorers present and the prefix sums of the
reported demands in port order, which it computes by reading the co-located agents one at a
time with $O(\log k+\log\Delta)$ bits (the same convention as Augustine–Moses). $\square$

*Remarks.* (i) The time $h_k^2$ is exact in phase 1, and
$h_k\le\min(D,k-1)$. Since $h_k$ rounds are necessary, phase 1 is $h_k$-competitive.
(ii) Counting $k$ at round 0 is the only knowledge used, and it is free in the rooted setting.
(iii) The switch after $\sqrt k$ stages is what makes one algorithm achieve the minimum
without knowing $D$: level-by-level stages alone cost $\Theta(k^2)$ on a path, and the
published $O(k)$ bounds are not stated as $O(D^2)$ for small $D$.

### 4.3 The strong model: dispersion reduces to exploring fewer than $k$ nodes (Theorem 3)

**Theorem 3.** Let $\mathcal A$ be a deterministic strong-model exploration algorithm for $k$
agents that uses no knowledge of $n$ (nor of $D$ or $\Delta$ beyond what it observes), and
$E_{\mathcal A}(N,D)$ its worst time to visit all nodes of trees with at most $N$ nodes and
height at most $D$. Then rooted dispersion of $k\le n$ agents in the strong model takes at most
$E_{\mathcal A}(k-1,D)+2D$ rounds on every tree of height $D$.

*Proof.* Run $\mathcal A$ on the tree $T$. Call a node *discovered* once it or its parent has
been visited. Let $\tau$ be the first round at which at least $k$ nodes are discovered, and let
$U$ be the set discovered at round $\tau-1$, so $|U|\le k-1$; $U$ induces a subtree $T_U$ of
height $\le D$ (its unvisited nodes are leaves of $T_U$). Run $\mathcal A$ on $T_U$; since $\mathcal A$ does not
use $n$, it gets the same input on $T_U$ as on $T$ (E5). Up to the
first round at which it stands on a node of $U$ that was unvisited in $T$ at round $\tau-1$ and
has children in $T$, the two runs see the same information, so they coincide. Such a node
exists (else $T=T_U$ has $<k\le n$ nodes), and $\mathcal A$ visits it within
$E_{\mathcal A}(k-1,D)$ rounds on $T_U$. The runs agree up to round $\tau-1$, so if
$\tau-1\ge E_{\mathcal A}(k-1,D)$ the run on $T$ would have visited that node, and discovered a
new node, by round $\tau-1$. Hence $\tau\le E_{\mathcal A}(k-1,D)$. At round $\tau$ the controller knows $\ge k$ distinct nodes,
all at depth $\le D$, and sends the agents to $k$ distinct ones, each at distance $\le2D$.
$\square$

**Corollary.** In the strong model, rooted dispersion of $k$ agents on trees of height $D$
takes:
* $O(D^2)$ (BFS phases), $O(k)$ (DFS);
* $O(\sqrt k+D^{3/2}\log k)$, and $O(k^{1-1/\ell}+D^{1+1/\ell}\log k)$ for every fixed $\ell$
  (BFDN$_\ell$, Thm 8, with $n\le k-1$: $4n/k^{1/\ell}\le4k^{1-1/\ell}$; BFDN$_\ell$ is online
  and uses no knowledge of $n$ or $D$: it doubles its depth parameter);
* $O(D\log^2 k)$ (Cosson–Massoulié 2026, Thm 1.2: $2n/k+O(D\log^2k)$ with $n<k$). They describe
  it for an unknown tree and the referee found no use of $n$, but neither of us read the full
  algorithm, so this item also assumes that it does not use $n$.

So $o(\min(k,D^2))$ holds for $\omega(k^{1/4})\le D\le k^{1-\varepsilon}$ by BFDN$_2$ (for
$D\le\sqrt k$) and BFDN$_\ell$ with $\ell>(1-\varepsilon)/\varepsilon$ (for $D\ge\sqrt k$), and for
$\omega(\log^2k)\le D\le o(k/\log^2k)$ by the preprint. Together with Theorem 2:
$$c\,D\min\Big(D,\frac{\log k}{\log D}\Big)\ \le\ T_{\rm strong}(k,D)\ \le\ C\,D\min(D,\log^2k)
\qquad(3\le D,\ (D+1)^{12}\le\lfloor k/2\rfloor),$$
the same window as for $k=n$ in `proof/tree-dispersion-d-squared.md`, with $\log n$ replaced by
$\log k$.

### 4.4 Answer to the question

* **Is $O(\min(k,D^2))$ achievable?** Yes, in the survey's own local model, by one
  deterministic, terminating algorithm with $O(\log n)$ bits and no knowledge of $D$ or $n$
  (Theorem 1). It is even $O(\min(h_k^2,k))$.
* **Is it necessary?** Yes for $D\le c\log k/\log\log k$ (it equals $D^2$ there; Theorem 2(b))
  and for $D\ge\varepsilon k$ (it equals $k$; Theorem 2(a)), in every model. No, in the strong
  model, for $\omega(k^{1/4})\le D\le k^{1-\varepsilon}$ (refereed) and
  $\omega(\log^2k)\le D\le o(k/\log^2k)$ (preprint). In the local model the middle range is open.
* The natural alternative form $\Omega(D+k/D)$ is not the answer: it is below $\min(k,D^2)$ for
  small $D$, where Theorem 2(b) shows $D^2$; and $k/D$ is not a lower bound at all (the strong
  model reaches $O(D\log^2k)$).

## 5. Computer checks

`search/tree-k-less-n/sim.py` simulates *LevelThenTour* (corrected version) round by round:
each agent decides from its own state, the round counter and the *live* states of the agents at
its node (intra-round communication: within a round the root's explorers set $\mathit{done}$
before the depth-1 agents read it; every other value read was written in an earlier round, and
role changes to "terminated" are applied after the round's communication); port numbers are
random; trees are paths, stars, brooms, caterpillars, deep and uniform random recursive trees;
the root and $k\le n$ are random. It asserts the schedule (who is home when), that no explorer
is stranded away from the root, final distinct positions and termination, and the time.
`search/tree-k-less-n/stats.py` asserts the exact time in both phases ($h_k^2$, resp.
$S(S+1)+2k-2$) and $T\le4\min(h_k^2,k)$.

* 3 000 runs with $n\le60$ (seed 1) and 3 000 more (seed 2): all correct; every run that ended
  in phase 1 took **exactly** $h_k^2$ (1 565 runs); every one of the 1 253 phase-2 runs took
  exactly $S(S+1)+2k-2$, at most $4.0k$; 539 of them had $T>h_k^2$, which is why the earlier
  bound was false (E1).
* 300 runs with $n\le400$ (seed 3): all correct; 138 exact $h_k^2$, 156 phase-2 runs
  (all exact), at most $3.8k$.
* The referee's adversarial script `search/tree-k-less-n/review/adversarial.py`, run on the
  corrected simulator: 1 931 runs, all correct; 618 phase-1 runs exactly $h_k^2$; 1 313 phase-2
  runs; maximum $T/\min(h_k^2,k)=4.0$ (at $k=5$, $T=20$). Its counterexample $k=n=16$ now gives
  $T=50=S(S+1)+2k-2$ (47 with the old version, in which settled agents terminated at once).

Total CPU time about 20 seconds. The simulation does not check memory, and it checks the
algorithm as I implemented it, not the prose.

## 6. Caveats

* Theorem 2(b) and Theorem 3 are for deterministic algorithms. Theorem 2(a) holds for
  randomised ones.
* Theorem 2(b) needs $(D+1)^{12}\le\lfloor k/2\rfloor$; its hard trees have unbounded degree.
* The $D\log^2k$ instance of Theorem 3 rests on an unrefereed 2026 preprint; the BFDN instances
  are refereed and were checked against the paper's Theorem 8.
* Theorem 1 uses the usual convention that co-located agents can exchange information in
  several steps within a round (Augustine–Moses; Kshemkalyani et al.). After E2 it does not
  need terminated agents to stay visible; the price is that in phase-2 runs every settled agent
  stays active until round $P+2k-3$, a round it computes from $k$. It counts $k$ at round 0,
  which needs the rooted start.
* The upper bound $3k+O(\sqrt k)$ in phase 2 has a worse constant than the best $O(k)$
  algorithms; only the asymptotic form $O(\min(k,D^2))$ is claimed.

## 7. What remains open

1. **The local model, middle range** ($\log k/\log\log k\ll D\ll k$): is rooted dispersion with
   local communication and $O(\log n)$ bits possible in $o(\min(k,D^2))$ rounds, e.g. by running
   BFDN or the Cosson–Massoulié algorithm with settled agents as whiteboards? Or is there a lower
   bound specific to local communication? This is the $k<n$ form of open item 2 of
   `proof/tree-dispersion-d-squared.md`.
2. **The strong-model window** $c\log k/\log\log k\ll D\ll\log^2k$: between
   $\Omega(D\log k/\log D)$ and $O(D\min(D,\log^2k))$; closing it at $D\approx\log k$ is as hard
   as improving the $\Omega(\log k/\log\log k)$ competitive lower bound for collaborative tree
   exploration.
3. Lower bounds for $k^{1/12}\ll D\ll k$ beyond $\Omega(D)$.
4. Randomised algorithms (the revealer argument needs determinism).
