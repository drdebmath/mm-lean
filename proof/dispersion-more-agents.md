# Dispersion with more agents than nodes, rooted: is O(k) time possible?

Survey: `problems/dispersion.json`, variant `more-agents` ($k > n$), open question 2:
"Is $O(k)$ time possible for rooted configurations when $k > n$, matching the $k \le n$ case?"

## Corrections applied

The referee report `proof/dispersion-more-agents-review.md` (verdict: correct with fixes) asked for the
following corrections, and all are applied here:

* **E1.** The Euler tour starts with the *smallest* child port. The closing tour of Theorem C now has
  an explicit rule (§4.3, §4.4).
* **E2.** Round 0 ranking is gone. $a_{\max}$ counts its settles to learn $n$, and the leftover group
  ranks itself (§4.3).
* **E3.** Model conventions (§0, §4.2, §4.3, §4.4, §6, §7):
  - Theorem B, anonymous: distinct random identifiers at round 0, with a distinctness check, and no
    $k$ elections.
  - Theorem C: the many-elections-per-round convention is now stated in the theorem, and the
    one-election version is listed as open.
  - "With probability 1" is rephrased.
* **E4.** Sudo et al.'s three-slot termination structure runs throughout phase 1, and phase 2 moves
  only in slot 1, which costs a factor 3 (§4.2, §4.3).
* **E5.** The matching test that replaces $|U_0(w)|<\ell$ is spelled out (§4.2).
* **E6.** The graph is simple (§1, Lemma 1).
* **E7.** The case $v=$ root in the closing is treated (§4.4).
* **E8.** Typo in the sum (Lemma 2).
* **L1.** The Moses–Redlich conversion remark is discussed, the novelty claim is narrowed, and two
  $k\le n$ references are added (§2).

## 0. Status in one paragraph

**Solved, with a stronger answer than asked.** Yes, $O(k)$ is possible, and in the worst case the right
bound is $\Theta(n)$, which is $o(k)$ when $k = \omega(n)$:

* **Theorem A (lower bound, any model).** For every $n \ge 2$ and $k \ge n$ there is an $n$-node graph
  (the path, rooted at an end) on which every algorithm needs at least $\lceil n/2\rceil - 1$ rounds. This
  holds for randomized algorithms with identifiers, unlimited memory, knowledge of $n$ and $k$, and even
  global communication. No $\Omega(k)$ bound exists for $k > n$ (Theorem B).
* **Theorem B (optimal time).** $O(n)$ rounds, with $O(\Delta + \log k)$ bits per agent and no knowledge
  of $n$, $k$, $m$, $\Delta$. This holds for deterministic agents with identifiers, and for anonymous
  randomized agents. The anonymous agents first draw identifiers that are checked to be distinct,
  which is Las Vegas: always correct, with one communication step whose length is bounded w.h.p., as
  in Molla–Moses' Theorem 1. The
  output is even the balanced configuration ($\lfloor k/n\rfloor$ or $\lceil k/n\rceil$ agents per node),
  and all agents terminate. For all $k$ together, rooted dispersion takes $\Theta(\min\{k,n\})$ rounds
  in the worst case.
* **Theorem C (O(k) without counters).** $O(k)$ rounds with $O(\Delta)$ bits per agent, in the anonymous
  randomized model of [Molla2019Randomness]. This is the same memory as their $O(m+k)$ algorithm,
  so it removes the $O(m)$ term. It assumes their convention that one round admits any bounded number
  of communication sub-rounds. We use up to $\Delta$ sequential Local-Leader-Elections in a round,
  which is $O(\Delta\log k)$ sub-rounds w.h.p. With only one election per round, Theorem C is open.

Theorems B and C use the $O(k)$-time rooted algorithm *RootedOpt* of Sudo et al. (DISC 2024) as phase 1.
We checked that its analysis carries over to $k > n$ (Section 4.2). The rest is new and elementary.
Confidence: high for A; high for B and C, given the borrowed Lemma 7 of Sudo et al., whose proof we
re-read, and the referee re-derived it. With $\lceil k/n\rceil$ known, an $O(n)$-type bound for the
weak goal is close to folklore (the Moses–Redlich remark, §2). What is new is listed in §2. Open: the same bounds with $O(\log(k+\Delta))$ or $O(\log\Delta)$ bits (Section 7).

## 1. The model

From [Molla2019Randomness, Sec. 2] (the survey's model for this variant):

* A static, connected, undirected, **simple** (no loops, no multi-edges, as in Sudo et al.), anonymous,
  port-labelled graph with $n$ nodes, $m$ edges and maximum degree $\Delta$.
* $k$ agents (robots). They are anonymous, and each has a fair coin.
* Synchronous rounds. In each round, co-located agents first exchange any bounded amount of messages and
  compute, and then each agent moves along one edge or stays.
* An agent sees only its node: the ports, and the agents at the node.
* Agents know nothing of $n, m, \Delta, D$ (and $k$). They only have enough memory.
* In their model an agent with $x$ bits sees only $2^x$ ports. All our algorithms have at least
  $\log\Delta$ bits, so this does not bite.
* **Goal (k-dispersion):** reach a configuration with at most $\lceil k/n\rceil$ agents on every node.
  For all their rooted algorithms, agents must also *terminate* within the stated time. *Rooted* means
  that all $k$ agents start at one node.

Related formulations:

* Moses–Redlich (capacitated): node $u$ holds at most $c(u)$ agents, then the agents terminate. With
  $c \equiv \lceil k/n\rceil$ this is the same goal.
* Saxena–Kaur–Mondal (*k-balanced dispersion*): every node holds between $\lfloor k/n\rfloor$ and
  $\lceil k/n\rceil$ agents.

Our upper bounds reach the balanced goal. The lower bound holds for the weaker goal. So the answer is
the same for all three goals.

Time is counted in rounds until all agents have terminated. **Memory** is the number of bits per agent,
as in the survey.

## 2. Literature

| paper | model | result for this question | answers / implies? |
|---|---|---|---|
| Molla & Moses, *Dispersion of mobile robots: the power of randomness* (TAMC 2019, arXiv 1902.10489), Sec. 8 | anonymous, randomized, local, sync, no knowledge, terminating, rooted | $k>n$: $O(k)$ on rooted rings and trees ($O(\log\Delta)$ bits); $O(mk/n)$ on graphs ($O(\max\{\log\Delta,\log D\})$ bits); $O(m+k)$ on graphs ($O(\Delta)$ bits, sketch). Arbitrary start: cover time, non-terminating. | No: $m$ can be $\Theta(n^2) \gg k$. Theorem C improves $O(m+k)$ to $O(k)$ with the same memory. |
| Moses & Redlich, *Dispersion, capacitated nodes, and the power of a trusted shepherd* (ICDCN 2024, arXiv 2311.01511), Sec. 3 | deterministic, IDs, one trusted *shepherd*, capacities $c(u)$, terminating | $k \ge n$, everyone knows $n,k,T_A$: $O(T_A+m)$, shepherd has $O(m\log k)$ bits (Thm 3.1, Cor 3.2: $O(m)$). No knowledge, shepherd starts with another agent: $O(n^3+m)$ (Thm 3.4). **Remark (§3, "Notes and Assumptions")**: $k\le n$ algorithms "can be easily converted into algorithms for $k\ge n$ when the value of $\lceil k/n\rceil$ is known", by letting up to $\lceil k/n\rceil$ agents settle per node. | Their theorems: no, $O(m)$ with a shepherd. **The remark, applied to RootedOpt, plausibly gives an $O(n)$-type rooted algorithm for the weak goal when $\lceil k/n\rceil$ is known.** It is not analysed (Probe's doubling with capacity $c$ is not checked). So with that knowledge our bound is close to folklore; see the novelty paragraph below. |
| Pattanayak et al., *Optimal dispersion under asynchrony* (arXiv 2507.01298, 2025) | deterministic, IDs, async, $k\le n$ | optimal time for $k\le n$ | No ($k\le n$). Relevant to §7.1 (smaller memory). |
| *Asynchronous dispersion with optimal time complexity* (brief announcement, ICPP 2026; abstract only) | async, $k\le n$ | optimal time for $k\le n$ | No ($k\le n$). Relevant to §7.1. |
| Sudo, Shibata, Nakamura, Kim, Masuzawa, *Near-linear time dispersion of mobile agents* (DISC 2024; Distrib. Comput. 2025; arXiv 2310.04376) | deterministic, IDs, sync, local, $k \le n$ | Rooted $O(k\log\min(k,\Delta))$ with $O(\log(k+\Delta))$ bits; **RootedOpt**: rooted $O(k)$ with $O(\Delta+\log k)$ bits (Thm 3). | Stated for $k\le n$ only. We use RootedOpt as phase 1 and check that its analysis gives $O(n)$ when $k>n$ (Sec. 4.2). |
| Kshemkalyani, Kumar, Molla, Sharma, *Dispersion is (almost) optimal under (a)synchrony* (arXiv 2503.16216, SPAA 2025) | deterministic, IDs, $k\le n$ | Sync: $O(k)$, $O(\log(k+\Delta))$ bits; async $O(k\log k)$. Lower bound $\Omega(k)$ for $k \le n$. | No ($k\le n$). It might give an $O(\log(k+\Delta))$-bit phase 1; not checked (Sec. 7). |
| Kshemkalyani, Molla, Sharma, *Fast dispersion …* / *Efficient dispersion …* (2019–2021) | $k\le n$ | $\Omega(k)$ path lower bound for $k\le n$ | The survey notes that it does not carry over to $k>n$. Theorem A gives the $k>n$ analogue, $\Omega(n)$. |
| Saxena, Kaur, Mondal, *Balanced dispersion on time-varying dynamic graphs* (ICDCN 2025, arXiv 2410.04050 v3) | dynamic graphs, IDs, $k>n$ | Impossibility results; $O(k)$ with global communication and 1-hop visibility on $\ell$-bounded dynamic graphs; rooted $k=pn+1,pn+2$ in $O(n^4\log)$. States that nothing beyond Molla–Moses is known for static graphs. | No (dynamic, stronger communication). It confirms that the static rooted $k>n$ time question is open. |
| Italiano, Pattanayak, Sharma, *Dispersion on directed anonymous graphs* (SIROCCO 2022, JPDC 2025) | directed | Recalls the $\lceil k/n\rceil$ formulation | No. |

Search done:

* arXiv, DBLP-style and web searches ("k > n" dispersion, "k-dispersion", "balanced dispersion",
  "more robots than nodes").
* Semantic Scholar forward citations of Molla–Moses: 35 papers, up to 2026. Their titles were screened;
  none treats static rooted $k > n$ time.
* Forward citations of Moses–Redlich: none indexed.

**Verdict:** no published paper states an $o(m)$-time (in particular $O(k)$ or $O(n)$) algorithm for
rooted dispersion with $k>n$ on static graphs. Confidence about 85%; the referee's independent search
(forward citations of Sudo et al. and Kshemkalyani et al. 2025 as well) agrees.

**Novelty, narrowed.** With $\lceil k/n\rceil$ known to the agents, an $O(n)$-type rooted bound for the
weak goal is close to folklore: it is the Moses–Redlich conversion remark applied to RootedOpt, though
that combination is not analysed anywhere. What this report adds:
1. no knowledge of $n$, $k$ or $\lceil k/n\rceil$, with termination;
2. the balanced output;
3. the analysis of RootedOpt for $k>n$ (Lemmas 1–2);
4. the $\Omega(n)$ lower bound (Theorem A), which shows that $\Theta(\min\{k,n\})$ is the worst-case
   answer;
5. the $O(\Delta)$-bit anonymous $O(k)$ algorithm (Theorem C).

Not accessed: the JPDC full text of Italiano et al. (403), and the last third of arXiv 2410.04050 (its
static-graph remarks were read).

## 3. Method

* **Lower bound:** a reachability count on the path.
* **Upper bound:** a two-phase reduction.
  1. **Phase 1.** Run RootedOpt with all $k$ agents. Since $k>n$, it never runs out of explorers, so it
     completes a DFS of the whole graph, leaving one settler per node and $k-n$ agents at the root.
     Its probing analysis then gives $O(n)$ rounds.
  2. **Phase 2.** The DFS tree is now marked, so every Euler tour costs $2(n-1)$ rounds, not $O(m)$.
     The leftover agents are placed in one tour if they can count (Theorem B), or one layer per tour
     otherwise (Theorem C).
* A small round-counting simulation checks the constants and the goal (Section 5).

## 4. Results

### 4.1 Theorem A (lower bound)

**Theorem A.** Let $n\ge 2$ and $k \ge n-1$. On the path $v_0 v_1\cdots v_{n-1}$ with all $k$ agents at
$v_0$, every execution of every algorithm that reaches a configuration with at most $\lceil k/n\rceil$
agents per node needs at least $\lceil k/\lceil k/n\rceil\rceil - 1 \ge \lceil n/2\rceil - 1$ rounds.

*Proof.*

1. After $t$ rounds, every agent is within distance $t$ of $v_0$, so at most $t+1$ nodes are occupied.
2. In a goal configuration at least $\lceil k/\lceil k/n\rceil\rceil$ nodes are occupied. Hence
   $t \ge \lceil k/\lceil k/n\rceil\rceil - 1$.
3. Since $\lceil k/n\rceil \le (k+n-1)/n$, we get $k/\lceil k/n\rceil \ge kn/(k+n-1)$.
4. The bound $kn/(k+n-1) \ge n/2$ is equivalent to $k\ge n-1$.

The argument uses nothing about the agents, so it holds for every model above. $\square$

More generally, on any graph the bound is the least $r$ such that the ball of radius $r$ around the root
has at least $k/\lceil k/n\rceil$ nodes. For $k\le n$, the same count gives the known $\Omega(k)$. So the
worst-case rooted time is $\Omega(\min\{k,n\})$, and an $\Omega(k)$ bound is false for $k>n$, by
Theorem B. (The survey's note is right that the $\Omega(k)$ path argument "does not carry over". The
correct analogue is $\Omega(n)$.)

### 4.2 Phase 1: RootedOpt with $k>n$ agents

RootedOpt (Sudo et al., Sec. 5, Algorithm 6) works as follows:

* The leader $a_{\max}$ moves the explorers in a DFS.
* Each settler $\psi(w)$ keeps an array $\mathit{checked}[0..\delta_w-1]$ over $\{0,1,\bot\}$, plus a
  parent port.
* After each forward move to a newly settled node $w$, *Probe()* sends the agents at $w$ (except
  $\psi(w)$) in parallel to unchecked neighbours.
  - A prober that finds a settler at $u$ sets both $\mathit{checked}$ entries of the edge to 1 and brings
    that settler back as a helper. So the probing team grows.
  - Probing stops when no neighbour is unchecked, or when at least $\ell$ unsettled neighbours are known,
    where $\ell$ is the number of explorers. In the second case the explorers settle on distinct
    unsettled neighbours and the algorithm ends.
* The DFS moves to a neighbour with $\mathit{checked}=0$, or backtracks along the parent port.

We add two things:

* **(i)** If $a_{\max}$ is at the root, the root has no neighbour with $\mathit{checked} = 0$, and
  explorers remain, then the DFS is *complete*. Phase 2 starts.
* **(ii)** When the explorers move forward from $w$ through port $p$, $\psi(w)$ sets a bit
  $\mathit{child}[p]$. This is $\delta_w$ more bits.

**Lemma 1.** If $k>n$, the second stopping case of Probe never happens. Every Probe checks all neighbours
of its node, the $\mathit{checked}$ arrays are exact, and the DFS completes with exactly one settler per
node and $k-n\ge 1$ explorers at the root.

*Proof.*

1. In the second stopping case, all $\ell$ remaining explorers would settle on distinct empty nodes. Then
   all $k$ agents would be on distinct nodes, so $k \le n$. Hence, when $k > n$, every Probe ends with
   no unchecked neighbour.
2. **The arrays are exact.**
   - When a node $u$ becomes settled, its own full Probe reaches every settled neighbour $w$ and sets
     $\psi(w).\mathit{checked}[\cdot \to u] = 1$.
   - An entry 0 is written only for a node unsettled at that moment.
   - A prober never reaches a node whose settler is away helping. A helper away from its home $u$ is
     at $w$, and the edge $wu$ is already marked 1, so no prober uses it. Because the graph is
     simple, $wu$ is the only edge between $w$ and $u$.
   - So at all times, $\mathit{checked}[p]=0$ exactly when that neighbour is unsettled. This is the
     invariant Sudo et al. state for RootedOpt.
3. The walk is therefore a DFS that settles each newly reached node.
4. It never runs out of explorers, since at most $n$ agents settle and $k > n$.
5. A DFS of a connected graph ends at the root with every node visited. $\square$

**Lemma 2.** If $k>n$, phase 1 takes $O(n)$ rounds, independently of $m$ and $k$.

*Proof.*

1. **Forward and backward moves.** Each tree edge is traversed once each way: $2(n-1)$ rounds.
2. **Probes.** Probe is invoked once per settled node, $n$ times, with $\ell_i = k-i \ge n+1-i$
   explorers at the $i$-th call.
3. **Lemma 7 of Sudo et al.** applies verbatim. Its proof only uses:
   - the doubling potential $f(r) = X_r 2^{r-1}+Y_r$, where every prober either finds an unsettled
     neighbour or brings back a helper;
   - the fact that once more than $\Delta$ agents are at $w$, one more round checks all neighbours.

   In the branch $\tau = \min(\Delta,k)$ we have $\tau=\Delta$, because $k > n > \Delta$. Their other
   branch ($\tau=k$) is not used. So the $i$-th Probe takes $O(1)+2\lceil\log\Delta-\log\ell_i\rceil^+$
   rounds, plus one round for helpers to go home.
4. **Summing.** With $\Delta\le n-1$ and $\ell_i \ge n+1-i$, the total is
   $O(n) + 2\sum_{j=1}^{n}\log_2(n/j) = O(n) + 2(n\log_2 n-\log_2 n!) = O(n)$,
   by Stirling. $\square$

**Memory.** RootedOpt uses $O(\Delta+\log k)$ bits: the $\log k$ is for the identifier. The
$\mathit{child}$ bits add $\Delta$.

**Anonymous variant (no $\log k$).** All uses of identifiers in RootedOpt are symmetry breaking among
co-located agents:

* choose $a_{\max}$;
* choose who settles;
* assign probers to distinct ports.

Each can be done by repeated *Local-Leader-Election* [Molla2019Randomness, Thm 1].

* Assigning ports takes one election per port, with an $O(\log\Delta)$-bit counter.
* A helper remembers its home port and its probe port: $O(\log\Delta)$ bits.
* **Matching test (E5).** Line 20 of Alg. 6 compares $|U_0(w)|<\ell$, where $\ell$ can be as large as
  $k$. It is evaluated without counting $\ell$:
  1. $\psi(w)$ walks an $O(\log\Delta)$-bit pointer through the ports of $U_0(w)$ in increasing
     order.
  2. For each port, one election among the explorers that are still unmatched picks one explorer,
     which is marked *matched*.
  3. If the explorers run out before the ports do (or exactly when they do), then $\ell\le|U_0(w)|$.
     Otherwise $|U_0(w)|<\ell$.
  4. The matched marks are then cleared.

  Each agent uses $O(1)$ bits for this.

So anonymous randomized agents run phase 1 with $O(\Delta)$ bits, and the round count is unchanged.

**Convention (E3).** This needs up to $\Delta$ sequential elections (plus the matching) inside one
round. Each election takes $O(\log k)$ sub-rounds w.h.p., so a round has $O(\Delta\log k)$ sub-rounds
w.h.p. This is within the letter of the Molla–Moses model, where any bounded amount of communication
is free in a round. It is a stronger use than theirs, since they run one election per round. The
anonymous phase 1 is used only by Theorem C. Theorem B's anonymous version avoids it (§4.3).

**Termination when $k\le n$, and slots (E4).** For $k\le n$, phase 1 is RootedOpt itself: it ends with
all agents settled and takes $O(k)$ rounds. Agents terminate by Appendix A of Sudo et al.:

* time is split into three slots, and the algorithm moves only in slot 1;
* in slots 2 and 3 every settler walks one step toward $a_{\max}$ (pointer `next`, $O(\log\Delta)$
  bits) and back.

Since no agent knows whether $k\le n$, this three-slot structure runs throughout phase 1 for every $k$.
Phase 2 (both theorems) also moves only in slot 1, so every settler is at home whenever a walker reads
it. This costs a factor 3 in time. When $k>n$, the termination wave of Appendix A never starts, so
nothing conflicts. $a_{\max}$ can tell which of the two endings occurred.

### 4.3 Theorem B: $O(n)$ rounds with $O(\Delta+\log k)$ bits

**Euler tour.** Phase-1 settlers keep their parent port and $\mathit{child}$ bits. A walker carries only
its entry port $q$:

* at node $v$, it leaves by the smallest child port greater than $q$ (by the **smallest** child port,
  if it entered by the parent port or is starting at the root);
* if there is none, it leaves by the parent port;
* the tour ends at the root after its last child.

The tour takes $2(n-1)$ rounds and first-visits the nodes in DFS preorder $u_1=\text{root},u_2,\dots,u_n$.
A first visit is exactly an arrival through the parent port.

**Algorithm.**

* *Round 0, anonymous agents only (E3).* All $k$ agents are at the root.
  - Each agent draws a random string of length $\lambda$ (starting with a constant) and broadcasts it.
  - If two strings coincide, every agent sees this, and all redraw with $\lambda$ doubled.
  - After $O(\log\log k)$ attempts the strings are distinct w.h.p., and they have $O(\log k)$ bits.
    Distinctness is checked, never assumed (Las Vegas).

  From then on the agents hold guaranteed-distinct identifiers. The deterministic algorithm below
  runs verbatim and needs no further elections. This is one communication step whose length is
  bounded w.h.p., the same footing as Molla–Moses' Theorem 1. Agents with identifiers skip round 0.
* *Phase 1* as in Section 4.2, with identifiers, in the three-slot structure. $a_{\max}$ counts its
  Settle calls in an $O(\log n)$-bit counter, so at the end it knows $n$. If phase 1 ends with all
  agents settled ($k\le n$), the agents terminate as in Sudo et al.
* *Phase 2 (E2), moves in slot 1 only.*
  - The leftover group $L$ is at the root with $a_{\max}$, which tells everyone $n$.
  - $L$ counts itself and ranks itself by identifier within one round, using $O(\log k)$ bits. This
    gives $q,r$ with $|L| = k-n = qn+r$, $0\le r<n$. Neither $k$ nor round-0 ranks are needed.
  - $L$ walks one Euler tour, counting first visits in an $O(\log n)$-bit counter $i$. At the first
    visit of $u_i$, the members of $L$ with the next $q+[i\le r]$ ranks (in $L$'s own ranking) settle
    there and terminate. The exception is the root's share: the member of highest rank (the
    *closer*) keeps one of the root's slots and stays in the group. Since $|L|\ge 1$, the root's
    share $q+[r\ge1]$ is at least 1.
  - When the tour leaves a node for the last time (through its parent port), that node's phase-1
    settler terminates.
  - At the end of the tour, back at the root, the root's settler and the closer terminate.

**Theorem B.** For every $k$ (in particular $k>n$), all agents terminate after
$O(n) + 3\cdot 2(n-1) = O(n)$ rounds if $k > n$, and $O(k)$ rounds if $k\le n$. This includes the
factor 3 of the slots; for anonymous agents, round 0 is one more round. Every node then holds
$\lfloor k/n\rfloor$ or $\lceil k/n\rceil$ agents. The algorithm uses $O(\Delta+\log k)$ bits per agent
and needs no knowledge of $n,m,\Delta,k$. With Theorem A, this is worst-case optimal.

*Proof.*

1. Node $u_i$ ends with $1+q+[i\le r]$ agents. With $k = (q+1)n + r$, this is $\lfloor k/n\rfloor$ or
   $\lceil k/n\rceil$. The totals add up to $k$.
2. The closer is kept until the end, so the group is never empty before the tour ends. Every node is
   left for the last time during the tour, so every agent terminates.
3. Phase-1 settlers are needed only for their tree information, which the tour reads before they
   terminate.
4. The time follows from Lemma 2.
5. Memory: $O(\Delta)$ for the settler arrays, $O(\log k)$ for the identifier, the rank in $L$ and
   the counters ($n \le k$), and $O(\log\Delta)$ for `next`. $\square$

### 4.4 Theorem C: $O(k)$ rounds with $O(\Delta)$ bits (no counters)

This keeps the memory of the $O(m+k)$ algorithm of Molla–Moses, which avoids $\log k$ counters because
they "could be arbitrarily large".

**Algorithm.**

* Phase 1 is anonymous RootedOpt (Section 4.2), with $O(\Delta)$ bits and the matching test, in the
  three-slot structure.
* Phase 2 lays down layers, moving in slot 1 only (E4). The leftover group repeatedly walks Euler tours
  from the root, with the tour rule of §4.3 (smallest child port first).
  - At every first visit, including the root at the start of each tour, one elected agent settles and
    terminates.
  - Phase-1 settlers stay active.
  - When the tour returns to the root, the next tour starts at once.
* *Closing.* Suppose the group consists of a single agent $x$ (detected because no one else takes part
  in the election), and $x$ is at a node $v$ where it should settle. Then:
  1. $x$ marks $v$ and finishes the current tour to the root. If $v$ is the root at the start of a
     tour (E7), nothing is walked in this step: there are no ancestors, no final pointers are set,
     and the closing tour of step 3 is one plain full tour, ending at the root.
  2. On the way it sets a *final pointer* at each ancestor of $v$ (the trick of Rooted-Tree in
     [Molla2019Randomness, Sec. 5]):
     - when $x$ leaves $v$ upward, it writes into the parent the port it arrived by;
     - when $x$ leaves upward from a node that holds a final pointer, it writes one into that node's
       parent.

     This takes $O(\log\Delta)$ bits.
  3. $x$ walks one more Euler tour in which, at each node, the child holding the final pointer is
     visited last (E1). Precisely, at node $u$, entering by port $q$, $x$ leaves by:
     - the smallest child port that is not the final pointer and is greater than $q$, if one exists
       (if $x$ entered by the parent port or starts at the root: the smallest non-final child port);
     - otherwise the final pointer, if $u$ has one that $x$ has not yet taken;
     - otherwise the parent port.

     Termination during this tour:
     - A phase-1 settler terminates when $x$ leaves it for the last time: through its parent port,
       or, for an ancestor of $v$, through its final pointer.
     - The tour ends when $x$ finishes $v$'s subtree and is back at $v$. Then $x$ and $v$'s settler
       terminate.

**Theorem C.** The setting is the anonymous randomized model of [Molla2019Randomness], with $O(\Delta)$
bits per agent and no knowledge, under that model's convention that one round admits any bounded
number of communication sub-rounds. The algorithm uses $O(\Delta\log k)$ sub-rounds per round w.h.p.,
for up to $\Delta$ sequential Local-Leader-Elections and the matching test. In this setting the rooted
algorithm terminates within $O(n) + 3(\lceil (k-n)/n\rceil + 2)\cdot 2(n-1) = O(k)$ rounds when
$k>n$, and within $O(k)$ rounds when $k\le n$. Every node ends with $\lfloor k/n\rfloor$ or
$\lceil k/n\rceil$ agents.

*Proof.*

1. **Final counts.** Write $k-n = Tn+r$. Each complete tour adds one agent to every node. The last
   tour, which is partial if $r > 0$, adds one to $u_1,\dots,u_r$: agent $x$ counts toward $v=u_r$
   (or $u_n$ if $r=0$). So the counts are $1+T$ or $2+T$, that is, $\lfloor k/n\rfloor$ or
   $\lceil k/n\rceil$.
2. **Termination.** In the closing tour every phase-1 settler is left a last time, and $x$ ends at $v$.
3. **Time.** At most $\lceil (k-n)/n\rceil$ layer tours plus the rest of the current tour and one
   closing tour, each $2(n-1)$ moves taking 3 rounds each because of the slots, so
   $O(n+k) = O(k)$.
4. **Memory.** $O(\Delta)$ for settler arrays and child bits, $O(\log\Delta)$ for walker state,
   pointers and elections. $\square$

## 5. Computer checks

`search/dispersion-more-agents/sim.py` is a round-counting simulation. It models phase 1 (RootedOpt
Probe and DFS) centrally, step by step, and the phase-2 tours of Theorems B and C. It asserts:

* the DFS completes with one settler per node and $k-n$ leftover agents;
* the final load is at most $\lceil k/n\rceil$, and the loads sum to $k$.

It ran on paths, complete graphs, $G(n,1/2)$ and lollipops, with $n\in\{20,50,100,200\}$ and
$k\in\{n+1,2n,10n\}$, in 0.2 s.

* Phase 1 always took at most $8.2n$ rounds. The worst case is the complete graph with $k=n+1$: 1627
  rounds for $n=200$, $m=19900$. This is consistent with Lemma 2, and far below $m$.
* Theorem B's total was at most $10.2n$.
* Theorem C's total grows like $2k + O(n)$.

The simulation does not model the three-slot structure (E4). The proved bounds multiply the phase-2
figures, and the movement part of phase 1, by 3.

## 6. Caveats

* Lemma 2 rests on Lemma 7 of Sudo et al. We re-read its proof and checked that it does not use
  $k\le n$ beyond the branch $\tau=k$, which is irrelevant here. We did not re-verify their full
  correctness proof of RootedOpt; we only checked that the invariant on $\mathit{checked}$ holds when
  every Probe is complete, which is our case.
* The simulation is a round-count model of the algorithm's control flow, not a message-level
  multi-agent simulation.
* Theorem C relies on Molla–Moses' convention that any bounded amount of co-located communication
  fits in one round. It uses up to $\Delta$ sequential elections per round ($O(\Delta\log k)$
  sub-rounds w.h.p.), more than the one election per round that the paper itself uses. This
  assumption is stated in the theorem (E3).
* Theorem B no longer depends on this convention. Anonymous agents use one round of random
  identifiers with a distinctness check (bounded w.h.p., Las Vegas), and agents with identifiers need
  nothing.
* "Round count holds with probability 1" in the first version is withdrawn. The round counts are
  exact under the sub-round convention, and the sub-round counts are bounded w.h.p.
* Theorem B uses $\log k$ bits. Molla–Moses deliberately avoid this; Theorem C does not use it.
* The lower bound is worst case over graphs. On particular graphs (stars, complete graphs) much faster
  algorithms may exist; we did not study instance-optimal bounds.

## 7. What remains open

1. **Smaller memory.** Can $O(n)$, or at least $O(k)$, be reached with $O(\log(k+\Delta))$ bits per agent
   (deterministic with IDs) or with $O(\log\Delta)$ / $O(\max\{\log\Delta,\log D\})$ bits (anonymous
   randomized)? The last is Open Problem 2 of Molla–Moses, now with time $O(k)$.
   - A plausible route for $O(\log(k+\Delta))$: use the synchronous $O(k)$ algorithm of Kshemkalyani
     et al. (2025) as phase 1, and first-child / next-sibling pointers ($O(\log\Delta)$ bits) for the
     tours.
   - We did not check that their analysis survives $k>n$.
2. **$O(n)$ without $\log k$ bits.** Theorem C's $O(k)$ comes from not being able to count
   $\lceil k/n\rceil$. Co-located agents could keep distributed binary counters (bit positions need
   $O(\log\log k)$ bits each), which suggests $O(n)$ with $O(\Delta+\log\log k)$ bits. Not worked out.
3. **Theorem C with one election per round.** If a round admits only one Local-Leader-Election per
   node (the paper's actual usage), assigning probers one by one costs up to $\Delta$ rounds per Probe
   iteration and destroys the doubling. Is $O(k)$ with $O(\Delta)$ bits still possible then? Open.
4. **Arbitrary (non-rooted) starts with termination** (open question 3 of the variant, Open Problem 1 of
   Molla–Moses) are untouched here.
5. **Deterministic $k>n$ with identifiers** (open question 1 of the variant) is answered for rooted
   starts by Theorem B (time $\Theta(n)$). It remains open for arbitrary starts.
