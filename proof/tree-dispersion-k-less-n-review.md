# Referee report: `proof/tree-dispersion-k-less-n.md`

Referee checks: `search/tree-k-less-n/review/adversarial.py`. It imports the author's `sim.run`
and runs on adversarial trees: a deep path with a wide star, spiders, caterpillars, stars at
several depths and complete trees, with $k$ around the switch point $h_k\approx\lceil\sqrt k\rceil$
and $k\le 400$. It took about 12 CPU-seconds.

## Verdict in one paragraph

The mathematics is essentially right, and the headline answer stands: $O(\min(k,D^2))$ is
achievable in the local model, and $\Theta(\min(k,D^2))$ is tight at both ends. But one stated
bound is **false as written**. Theorem 1 claims time at most
$\min(h_k^2,\ S(S+1)+2k)$. In a phase-2 run the time is about $3k$, while $h_k^2$ can be as
small as $(S+1)^2\approx k$. The asymptotic claim $O(\min(h_k^2,k))$ is correct, with constant 4.
There is one load-bearing model point to make explicit (terminated agents visible); it has a
cheap fix. There are several small corrections. Theorems 2 and 3 are correct, with minor
caveats.

| claim | verdict |
|---|---|
| §1 model | Matches the survey variant `tree-rooted`: static, undirected, $k\le n$, IDs, local, sync, tree, rooted. The terminated-agent visibility assumption needs a remark (E2). |
| Lemma 1 (phase 1, exact time $h_k^2$) | **Correct.** I checked the schedule, the convergecast, the done wave and the flow by hand; see the details below. |
| Lemma 2 (phase 2, $\le 2(k-1)$ rounds) | **Correct.** This is Augustine–Moses's *Path-Ring-Tree-LogN*, which should be credited (E3). |
| Theorem 1, bound $\min(h_k^2, S(S+1)+2k)$ | **False as stated** (E1). The correct statement is $T=h_k^2$ if $h_k\le S$, else $T\le S(S+1)+2k-2\le 3k+3\sqrt k$; in all cases $T\le 4\min(h_k^2,k)$. |
| Theorem 1, memory $O(\log k+\log\Delta)$ + ID | **Correct**, under the stated within-round convention. |
| Theorem 2(a) | **Correct.** |
| Theorem 2(b) | **Correct.** The hypotheses of Lemma 4.1 transfer from Theorem A; the padding is legal; $\lvert T^*\rvert<k$ implies not dispersed. |
| Theorem 3 and its Corollary | **Correct**, with one unstated hypothesis: $\mathcal A$ must not use knowledge of $n$ (E5). The Corollary's arithmetic checks out. |
| Literature | **Adequate.** No source found that states $O(\min(k,D^2))$. |

## Errors and gaps

**E1 (substantive; Status §0 bullet 1, Theorem 1 statement in §4.2, §4.4).** The claim
"terminates within $\min(h_k^2,\ S(S+1)+2k)\le\min(h_k^2,3k+3\sqrt k+3)$" is false.

*Counterexample.* Take $k=n=16$, so $S=4$, $P=20$. The tree is the path $v_0\cdots v_4$ with 11
leaves at $v_4$. Then $h_k=5$, $h_k^2=25$, and the algorithm takes **47** rounds in the
author's own simulator. In the referee sweep, 570 of 1 313 phase-2 runs had $T>h_k^2$; the
smallest was $k=4$ with $T=11>9$.

The proof itself only shows "$\le 4h_k^2$ for $k\ge16$". The simulator never tested the min
claim: `check` and `stats.py` test $h_k^2$ only when $h_k\le S$.

*Fix.* State: "$T=h_k^2$ if $h_k\le\lceil\sqrt k\rceil$; otherwise
$T\le S(S+1)+2k-2\le3k+3\sqrt k$. In all cases $T\le4\min(h_k^2,k)$, for every $k\ge1$."

*Proof of the fix.*
* In phase 2, $h_k\ge S+1$ gives $h_k^2>k$, so $\min(h_k^2,k)=k$. Also $S^2+S\le 2k+2$ for all
  $k\ge2$: check $k\le 9$ directly, and for $k\ge 9$ use $S<\sqrt k+1$.
* In phase 1, $T=h_k^2\le S^2\le(\sqrt k+1)^2\le4k$.
* The sweep's maximum of $T/\min(h_k^2,k)$ was 3.6, at $k=5$.

The asymptotic claims ($O(\min(h_k^2,k))$, §4.4) are unaffected. Also, Lemma 2 gives
$P+2k-2$, which is slightly sharper than the stated $S(S+1)+2k$.

**E2 (model; §1 and Caveats).** "Terminated agents remain visible" is load-bearing:
* Phase 2 detects an occupied node by seeing an agent there. The root agent terminates at
  round 0, and the tour passes through the root repeatedly.
* All of $B(S)$ is terminated at round $P$.

Augustine–Moses (arXiv 1707.05629, §4.1) point out exactly this danger: their *Path-Ring-Tree-LogN*
keeps a $2n$ round counter because "if a robot terminates early, … another robot may also
choose to settle at that node". So the convention differs from at least one of the sources
cited for the model.

*Cheap fix.* In a run that reaches phase 2, the root agent and every phase-1 agent stay idle,
settled and visible until round $P+2k-2$, which every agent can compute from $k$, and terminate
then. The phase-1 done wave ends everything at $h_k^2$, so no visibility is needed afterwards.
The time bounds are unchanged. With this change Theorem 1 holds whether or not terminated
agents are visible. Either add this, or flag the assumption in the Theorem 1 statement, not
only in the Caveats.

**E3 (attribution; §3, §4.2 Phase 2, Literature table).** Phase 2 is Augustine–Moses's
*Path-Ring-Tree-LogN*: leave by $(p+1)\bmod\deg$, and settle when the node is empty. They prove
$\le2n$ rounds for $k=n$. Lemma 2's $2(k-1)$ bound for $k<n$ (via "visited nodes are
occupied") is a small, correct extension, but the walk should be credited.

**E4 (minor; Lemma 1 / done wave wording).** "Settled agents terminate at home at $\rho=d$" is
correct only if the agent terminates *after* the communication step of that round. Its children
read $\mathit{done}$ from it, and at $d=i-1$ the explorers read its $\mathit{up}$ port, in that
same round. The simulator does this: `newrole` is applied after the loop. Say so in the text.

**E5 (minor; Theorem 3).** The coupling of the runs on $T$ and $T_U$ needs $\mathcal A$ to use no
knowledge of $n$, nor of $D$ or $\Delta$ beyond what it observes. If it did, the two runs would
get different inputs.
* BFDN$_\ell$ satisfies this (it is online, with no parameters).
* Cosson–Massoulié describe their algorithm for an "unknown tree"; I found no use of $n$, but I
  did not read the full algorithm.

Add the hypothesis "$\mathcal A$ is oblivious to $n$". The off-by-one is harmless: the argument
actually gives $\tau\le E_{\mathcal A}(k-1,D)$, so the $+1$ is slack.

**E6 (minor; simulator description, §5).** `sim.py` builds `snap` but never uses it. Agents read
the live states of co-located agents. I checked that no value written in the current round is
read in a way the protocol forbids: $\mathit{done}$ goes from explorers to depth-1 agents
within a round, which is intra-round communication and allowed; $F$ values are from earlier
rounds. So the results are valid, but the description "from a snapshot" is inaccurate. The
comment "relabel so that the root is a random node" in `random_tree` is also stale.

**E7 (minor; Status §0).** "Each half was known separately ($O(D^2)$ … Kshemkalyani–Molla–Sharma)":
their $D$ is the **diameter** (Thm 1.3, "diameter $D$"), not the height. This is harmless, since
the height is at most the diameter, which is at most twice the height. It is worth one clause.

## Detailed checks

### Theorem 1, phase 1

* **Schedule.** Stage $i$ has $2i$ rounds.
  * A settled agent at depth $d$ is at its parent at $\rho=d-1$, home at $\rho=d$, home at
    $2i-d$, and at its parent at $2i+1-d$.
  * The parent at depth $d-1$ is home at $\rho=d-1$ and at $2i-(d-1)=2i+1-d$, so both meetings
    happen.
  * Down-sweep rounds ($\le d\le i-1$) and convergecast rounds ($\ge i+1$) are disjoint.
  * The depth-1 agent ends at the root at $\rho=2i$, which is $\rho=0$ of stage $i+1$, exactly
    when the root's explorers need its report.
  * A depth-2 agent returns home at $\rho=2i$ and moves up in round $0$ of the next stage. This
    is consistent.
  * Newly settled depth-$i$ agents are home at $\rho=i=2i-d$ and report at $\rho=i+1$, when the
    depth-$(i-1)$ parent is home.
* **Global demand with local communication.** Only the root's explorers need the global number
  $F(\mathrm{root})$. It is assembled by the convergecast of the previous stage, which is
  pipelined up the levels in rounds $i+1,\dots,2i$. The done bit is pushed down by the next
  down-sweep, which reaches every settled agent because every settled agent takes part in every
  down-sweep. This is correct.
* **Done first at $i=h_k$.** $k_i=k-\lvert B(i-1)\rvert$ and $F(\mathrm{root})$ is the number of
  depth-$i$ nodes, so $k_i\le F(\mathrm{root})$ if and only if $\lvert B(i)\rvert\ge k$.
  $F(\mathrm{root})=0$ with $k_i\ge1$ would force $k>n$. The time is exactly
  $i(i-1)+i=h_k^2$.
* **Switch without knowing $D$.** $S$ is a function of $k$, and every agent knows $t$. At
  $P=S(S+1)$, $I_{S+1}$ holds (the depth-1 agents are at the root, all others are home), so
  "go home and terminate" is well defined.
* **Memory.**
  * The counters are bounded by $P+2k=O(k)$.
  * $F$ can be capped at $k$: $\min(k,\cdot)$ commutes with the capped sums, and the greedy
    never sends more than $k$.
  * The port choice by rank and prefix sums is computed by streaming over co-located agents,
    under the same convention as Augustine–Moses and Kshemkalyani et al.
  * This is fine.

### Theorem 1, phase 2

* The right-hand Euler tour of a tree visits a connected subtree after $t$ steps, with
  $t\le2\lvert E_t\rvert$.
* While the group is non-empty, every visited node is occupied, so at most $k-1$ nodes have
  been visited. Hence the group is empty after at most $2k-3$ steps.
* The group starts at $P+1$, so all agents have terminated by $P+2k-2$. The simulator confirms
  $T\le P+2k-2$ in all 1 313 adversarial phase-2 runs.
* The worst constant observed was $T/k=3.6$, at $k=5$.

### Simulation (adversarial)

The referee ran 1 931 runs:
* trees: a path to depth $S-1,S,S+1,S+2,2S,k-1$ with a star of $k-d$ leaves and an optional
  deep tail; spiders with $2..k$ legs; caterpillars; several stars along a long path; complete
  binary and ternary trees;
* $k\in\{2,\dots,39\}$ plus 15 values up to 400.

Results:
* all runs dispersed and terminated, with no stranded explorer and no schedule assertion
  failing;
* every phase-1 run ended at exactly $h_k^2$ (618 runs);
* every phase-2 run ended within $P+2k-2$;
* 570 runs violated the literal $\min$ bound (E1).

### Theorem 2

* **(a).** The broom has one node per depth $<D$, so $k$ distinct nodes need depth
  $\ge\min(k-1,D)$. This holds for randomised algorithms too. Correct.
* **(b), hypotheses.**
  * Theorem A verified the hypotheses of Lemma 4.1 for $(n',L,m)$ against any number of agents
    up to $3n'$.
  * Here $n'=k'=\lfloor k/2\rfloor$, and $k\le2k'+1\le3k'$. The inequalities $k'\ge L16^m$ and
    $m\ge2$ use only $(D+1)^{12}\le k'$.
  * The revealer's actions depend only on $(k',L,m)$ and the agents' positions, so they
    transfer verbatim.
* **(b), "fewer than $k$ revealed implies not dispersed".**
  * By the §4.2 repair, $\lvert T_{t^*}\rvert\le\frac76k'\le\frac7{12}k<k$.
  * At every round $s\le t^*$ the agents stand on visited nodes, and visited nodes are in
    $T_s\subseteq T_{t^*}$, so fewer than $k$ distinct nodes are occupied.
  * This holds independently of the remark about $v$, which is true but not needed.
* **(b), padding.** The padding is at a leaf $w$ that appeared at $t^*$ and is unvisited. It
  needs $r\ge k-\frac7{12}k-D\ge1$, which holds since $D\le k'^{1/12}$. The final height is
  exactly $D$ and the size exactly $n$. Any $n\ge k$ is allowed. Legal.
* **(b), the two regimes.** $m=D-1$ for $D\lesssim c\ln k/\ln\ln k$ ($c<1/6$, $k$ large), which
  gives $\binom{D-1}2$. Otherwise $m=\lfloor\ln k'/(6\ln(D+1))\rfloor\ge2$, and
  $L\binom m2\ge(D-1)(m-1)/4$. Correct.
* **(b), transfer to the local model.** It transfers via Augustine–Moses §3.1 and Kshemkalyani
  et al. Thm 2.3: a local, anonymous, port-labelled algorithm is a strong-model strategy, and
  the revealer chooses the port numbers. Fine.

### Theorem 3

* A node $x\in U$ that is unvisited at $\tau-1$ and has children in $T$ exists.
* The runs on $T$ and $T_U$ agree up to $\tau-1$: every node visited by then has the same
  children in both trees.
* If $\tau-1\ge E_{\mathcal A}(k-1,D)$, the run on $T$ would have visited $x$ by $\tau-1$, a
  contradiction.
* Then $\ge k$ known nodes, each within distance $2D$, can be matched to the agents with
  unlimited central control. Correct (with E5).

**Corollary checks.**
* BFDN$_\ell$ (Thm 8): $4n/k^{1/\ell}+2^{\ell+1}(\ell+1+\min(\log\Delta,\log k/\ell))D^{1+1/\ell}$.
  With $n<k$ this gives the stated forms.
* For $D\le\sqrt k$: $\sqrt k=o(D^2)$ if and only if $D=\omega(k^{1/4})$, and then
  $D^{3/2}\log k=o(D^2)$.
* For $\sqrt k\le D\le k^{1-\varepsilon}$: $(1-\varepsilon)(1+1/\ell)<1$ if and only if
  $\ell>(1-\varepsilon)/\varepsilon$.
* Cosson–Massoulié Thm 1.2 is $2n/k+O(D\log^2k)$ with $k\ge2$. Its model ("an edge is revealed
  when an agent becomes adjacent to it") is the strong model. It is still a preprint, as the
  report says.

## Literature

| paper | model | result | answers / implies? |
|---|---|---|---|
| Augustine–Moses, arXiv 1707.05629 | local, IDs, $k=n$, knows $n$ | Rooted-Tree-LogN $O(D^2)$; Path-Ring-Tree-LogN $\le2n$ (Euler walk) | Phase 1 adapts the former; phase 2 is the latter (E3). |
| Kshemkalyani–Molla–Sharma (arXiv 1909.01957, JPDC) | local rooted tree; $D$ = diameter | Thm 1.3(a): $k\le n$, $O(D^2)$, $O(\max(D,\Delta\log k))$ bits; Thm 2.3: $\Omega(D^2)$ for $k=n$ | Verified as the report quotes it. Does not give $\min(k,D^2)$. |
| Sudo et al., arXiv 2310.04376 / DC 2025 | local, rooted | $O(k)$ with $O(\Delta+\log k)$; $O(k\log k)$ with $O(\log(k+\Delta))$ | Verified as quoted. |
| Kshemkalyani–Kumar–Molla–Sharma, arXiv 2503.16216 | local, sync | $O(k)$, $O(\log(k+\Delta))$ | Verified as quoted. |
| BFDN (Cosson–Massoulié–Viennot), Thm 8 | strong | as quoted | Verified. |
| Cosson–Massoulié 2026, Thm 1.2 | strong (edges revealed on adjacency) | $2n/k+O(D\log^2k)$ | Verified as quoted; preprint. |

An extended web search for an $O(\min(k,D^2))$ statement, or a $k<n$ tree lower bound, found
nothing beyond these papers.

**Verdict:** I agree with the report's novelty assessment (medium-high).

**Not accessed:** the ICPP 2026 brief announcement; the TCS version of Disser et al. (as in the
earlier review).

## Required changes (summary)

1. **E1:** replace the $\min(h_k^2,\cdot)$ bound everywhere (§0, the Theorem 1 statement,
   Remark (i) context) by the case statement and $T\le4\min(h_k^2,k)$. Make `stats.py` or
   `sim.py` assert the corrected bound.
2. **E2:** either delay termination to round $P+2k-2$ in phase-2 runs (preferred: it removes the
   visibility assumption), or state the visibility assumption in Theorem 1 itself and note the
   contrast with Augustine–Moses.
3. **E3:** credit Path-Ring-Tree-LogN for phase 2.
4. **E4–E7:** wording fixes as above.

With these changes, Theorems 1–3 and the answer in §4.4 are correct. Confidence: high for
Theorems 1 (corrected) and 2, and high for Theorem 3's reduction.
