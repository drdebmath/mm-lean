# Is $\Omega(D^2)$ necessary for $k = n$ agents on a rooted tree of large height?

Survey entries: `problems/dispersion.json`, variant `tree-rooted` (second `open` item), and
`problems/collaborative-exploration.json`, variant `tree-n-agents` (its `open` item).

> "For $k=n$ agents rooted on a tree of height $D$ much larger than $\sqrt{\log n}$, is
> $\Omega(D^2)$ time necessary? The known bound is existential in $D$ [Disser2020General]."

## Corrections applied

All corrections from the referee report `proof/tree-dispersion-d-squared-review.md` are
applied here:

* **Novelty.** Disser et al.'s Theorem 2.6, which already runs Lemma 4.1 with $L=D$, is cited
  as the closest existing statement. Theorem A is presented as a corollary of it: a
  quantitative version with exact height and exact size.
* **E1.** The CTE model is now write-read (whiteboard) communication. §7 has a remark on
  using CTE with settled agents as whiteboards.
* **E2.** The padding needs $r\ge1$, not $r\ge0$.
* **E3.** The first regime uses the exact value $\binom{D-1}2$, because the old inequality
  fails at $D=3$.
* **E4.** The window "would imply" a better competitive lower bound; it is not "the same as"
  one.
* **E5.** The Yo\* threshold is conditional on side conditions that I could not check.
* **E6.** §4.2 now covers:
  * the gap between "exactly $n$" and "at most $n$" vertices;
  * the TCS version, which I did not check;
  * BFS phases, which give $O(D^2)$ (about $2D^2$), not $D^2$.
* **E7.** The range is stated as $(D+1)^{12}\le\lfloor n/2\rfloor$.

## 0. Status (one paragraph)

**Settled except for a window $\log n/\log\log n \ll D \ll \log^2 n$ in the strong model.** We
write $T(n,D)$ for the best worst-case time of a deterministic algorithm with $k=n$ agents
over trees with $n$ nodes and height $D$. In the strong model (labelled nodes, global
communication, unlimited memory), which is the model of the lower bound, we have:

$$ c\,D\cdot\min\Big(D,\ \frac{\log n}{\log D}\Big)\ \le\ T(n,D)\ \le\ C\,D\cdot\min(D,\ \log^2 n)
\qquad (3\le D,\ (D+1)^{12}\le\lfloor n/2\rfloor). $$

* **Yes, $\Omega(D^2)$ for every $D \le c\log n/\log\log n$.** This is Theorem A below.
  * It is a corollary of Disser et al.'s Lemma 4.1. The closest existing statement is their
    Theorem 2.6, whose proof already runs the lemma with $L=D$ and gives only a ratio of
    $\omega(1)$.
  * Theorem A is the quantitative version, with exact height and exact size. It replaces the
    single height $\lceil\sqrt{\log n}\rceil$ of their Theorem 2.5 by every height in this
    range.
  * Along the way we repair a small gap in their proof (Section 4.2).
* **No, for every $D = \omega(\log^2 n)$.** Cosson and Massoulié (arXiv, September 2026,
  Theorem 1.2) give a deterministic algorithm that runs in $2n/k + O(D\log^2 k)$ rounds. For
  $k = n$ this is $O(D\log^2 n) = o(D^2)$. Refereed results already gave "no" on smaller
  ranges:
  * $D \ge (\log n)^{C_0}$, by Ortolf and Schindelhauer 2014 (Yo\*), as reported by
    Cosson et al. 2023. This item is *conditional*: it holds only if the quoted bound has no
    side conditions, and I could not check that (see §4.3);
  * $D = \omega(n^{1/4})$, by $\mathrm{BFDN}_2$ (Cosson, Massoulié and Viennot, PODC 2023);
  * $D = \omega(\sqrt{n/\log n})$, by CTE (Fraigniaud et al. 2006).
* **The window in between is open.** A proof of $\Omega(D^2)$ at $D \approx \log n$ would
  imply a deterministic synchronous competitive lower bound of $\Omega(\log k)$ for $k=n$.
  The best known bound is $\Omega(\log k/\log\log k)$, and improving it is a long-standing
  open problem. The converse does not hold: an $\Omega(\log k)$ ratio could be witnessed at
  another height.
* **Dispersion in the survey's own model** (local communication, $O(\log n)$ bits):
  * all the lower bounds transfer;
  * the $o(D^2)$ upper bounds hold only in the strong model;
  * locally, $\Omega(D^2)$ is refuted only for $D = \omega(\sqrt n)$, by the $O(n)$
    algorithms.

**Confidence:**
* Theorem A: high. It is a short check of a published lemma, with one repair.
* The "no" direction: high for the refereed bounds; medium-high for the $\log^2 n$ threshold,
  which rests on an unrefereed 2026 preprint.

## 1. The model

**Collaborative tree exploration**, in the form used for lower bounds (Disser et al.,
Section 3):
* $k$ agents start at the root of an unknown rooted tree.
* Time is synchronous: in each round every agent stays where it is or moves to a neighbour.
* Communication is global and memory is unlimited, so the algorithm is one central
  deterministic controller.
* Nodes are labelled.
* A vertex's children become known when an agent first stands on it.
* *Exploration* means that every node has been visited. Return to the root is not required
  in the lower bound.

Disser et al. phrase this as a game between an *explorer* and a *revealer*. The revealer may
attach subtrees only at vertices that are still unvisited. Because the explorer is
deterministic, a revealer strategy that keeps the game going for $t^*$ rounds yields one
fixed tree on which the algorithm needs $t^*$ rounds.

**Dispersion with $k = n$, rooted** (Augustine and Moses 2018; Kshemkalyani et al. 2020,
global model):
* $n$ agents with distinct identifiers start at one node of an $n$-node anonymous
  port-labelled tree.
* They must reach a configuration with one agent on each node.
* Communication is local (co-located agents only) or global.
* Memory is measured in bits per agent.

When $k=n$, every node must be occupied at the end, so every node must have been visited.
Hence a lower bound on exploration in the strong model is a lower bound on dispersion in
every weaker model: anonymous nodes, local communication, bounded memory. This is the
transfer argument of Augustine–Moses (Section 3.1) and Kshemkalyani et al. (Theorem 2.3).
Conversely, in the strong model dispersion takes at most the exploration time plus $2D$:
once the tree is known, send the agents to distinct nodes, each at distance at most $2D$.

The question is therefore about $T(n,D)$ in the strong model. For $k=n$ the offline optimum
is $\Theta(n/k + D) = \Theta(D)$, so $T(n,D)/D$ is the competitive ratio restricted to height
$D$.

## 2. Literature

| paper | model | result | answers / implies? |
|---|---|---|---|
| Disser, Mousset, Noever, Škorić, Steger, TCS 2020 / SIROCCO 2017 [Disser2020General] | as in §1; deterministic | Lemma 4.1: if $n\ge L16^m$ and $k\le n^{1+1/m}/(6L(m+1)^2(2L)^{1/m})$, some tree of height $Lm$ with $\le n$ nodes needs $L\binom m2$ rounds. Thm 2.5: $k=n$, $D=\lceil\sqrt{\log n}\rceil$, $D^2/3$. Thm 2.6: for $D\le n^{o(1)}$, ratio $\omega(1)$ on trees of height $\ge D$. Upper bound $D^2$ (BFS phases). | Source of the question. Theorem 2.6 (whose proof uses $L=D$) is the closest existing statement of Theorem A, but gives only a ratio of $\omega(1)$. With general $(L,m)$ the lemma gives Theorem A below; the paper states only special cases. |
| Dynia, Łopuszański, Schindelhauer, SIROCCO 2007 | same, deterministic | competitive ratio $\Omega(\log k/\log\log k)$ | Best synchronous deterministic competitive lower bound. Matches Theorem A at $D\approx\log n/\log\log n$. |
| Fraigniaud, Gąsieniec, Kowalski, Pelc, Networks 2006 (CTE) | write-read (whiteboard) communication at nodes; I saw the abstract only | $O(n/\log k + D)$ | For $k=n$: $o(D^2)$ once $D=\omega(\sqrt{n/\log n})$. |
| Ortolf, Schindelhauer, SIROCCO 2014 (Yo\*) | complete communication, deterministic | $O(2^{O(\sqrt{\log D\log\log k})}\log k(\log n+\log k)(n/k+D))$, as quoted in Cosson et al. 2023, App. A | For $k=n$: $D^{1+o(1)}\log^2 n$, which is $o(D^2)$ once $D\ge(\log n)^{C_0}$, *if the bound is unconditional*. Disser et al. paraphrase Yo\* with side conditions ($k=2^{\omega(\sqrt{\log D\log\log D})}$, $n=2^{O(2^{\sqrt{\log D}})}$). If these were hypotheses, then at $k=n$ they would force $D\ge(\log n)^{\Omega(\log\log n)}$. Paper not read directly. |
| Brass, Cabrera-Mora, Gasparri, Xiao, IEEE T-RO 2011 | complete communication | $2n/k + O((k+D)^k)$ | No use for $k=n$. |
| Cosson, Massoulié, Viennot, PODC 2023 (BFDN) [Cosson2023BFDN] | complete communication, deterministic | $2n/k + O(D^2\log k)$; recursive $\mathrm{BFDN}_\ell$: $4n/k^{1/\ell}+2^{\ell+1}(\ell+1+\log(k)/\ell)D^{1+1/\ell}$ (Thm 8) | $\ell=2$, $k=n$: $O(\sqrt n + D^{3/2}\log n)=o(D^2)$ for $D=\omega(n^{1/4})$. Says the $D^2$ term is optimal "for $k=n$ and a specific construction", i.e. existentially. |
| Cosson 2024 (tree-mining) [Cosson2024Mining]; Cosson, Massoulié 2024 (potential) [Cosson2024Potential] | complete communication | $2n/k+O(k^{\log_2 k-1}D)$; $2n/k+O(kD)$ | Not useful for $k=n$, since the overhead grows with $k$. |
| Cosson, Massoulié 2025 [Cosson2025Asynchronous] | asynchronous | regret lower bound $\Omega(\log^2 k)$ | Asynchronous only; does not apply to synchronous rounds. |
| **Cosson, Massoulié, arXiv 2609.26789, Sept 2026** [Cosson2026Polylog] | complete communication, deterministic | Thm 1.2: synchronous $2n/k + O(\log^2(k)D)$; $O(\log^2 k)$-competitive | **Answers "no" for $D=\omega(\log^2 n)$.** Preprint, not yet refereed. |
| Augustine, Moses 2018 [Augustine2018Tradeoffs] | dispersion, local, $k=n$ | $O(D^2)$, $O(\log n)$ bits; transfers the $\Omega(D^2)$ of [Disser] | Cites Theorem 2.5 as if it held for every $D$. It holds only existentially. |
| Kshemkalyani, Molla, Sharma 2020/22 (global) | dispersion, global | "Thm 2.3: there exists a tree … $\Omega(D^2)$"; $O(D^2)$ upper bound | Existential, like Disser. |
| Kshemkalyani et al. 2025 [Kshemkalyani2025Almost] | dispersion, local, rooted | $O(k)$ | Locally: $o(D^2)$ for $D=\omega(\sqrt n)$. |

**Searches.** I searched the web (arXiv, DBLP, Springer) for forward citations of Disser et
al., for "collaborative/collective tree exploration" papers from 2023 to 2026, and for tree
dispersion papers from 2025 to 2026. I found:
* no paper that states $T(n,D)$ for every $D$ with $k=n$;
* no paper that extends Theorem 2.5.

The 2026 Cosson–Massoulié preprint answers the upper-bound side as a corollary, but it does
not mention the $k=n$, $D^2$ question.

**Verdict.**
* The "no" direction for large $D$ is implied by existing work:
  * Cosson–Massoulié 2026, for $D=\omega(\log^2 n)$;
  * BFDN$_2$, for $D=\omega(n^{1/4})$;
  * possibly Yo\* 2014, for polylogarithmic $D$, conditional as noted above. Nobody had drawn this conclusion
  in the dispersion literature, and the survey's entries miss it.
* The "yes" direction for $D$ up to $c\log n/\log\log n$ is a modest corollary of Disser et
  al.'s lemma, in the spirit of their Theorem 2.6. It is not stated anywhere I found.

Confidence that neither half is already stated explicitly: medium-high.

**Not accessed:**
* the Ortolf–Schindelhauer paper and Ortolf's thesis (the Freiburg repository was down), so
  the Yo\* bound is taken from the summary in Cosson et al. 2023, Appendix A;
* the full text of Dynia et al. 2007.

## 3. Method

1. Read Lemma 4.1 of Disser et al. and its proof line by line, and apply it with both
   parameters free: $L$ is the length of a level and $m$ the number of levels.
2. Pad the resulting tree to exactly $n$ nodes and height exactly $D$ inside the game, so
   that the tree stays consistent with the explorer's run.
3. Translate the known upper bounds to $k=n$.

## 4. Results

### 4.1 Theorem A (lower bound for every height)

**Theorem A** (a corollary of Disser et al.'s Lemma 4.1, in the spirit of their Theorem 2.6).
Let $n$ be large enough and $n'=\lfloor n/2\rfloor$, and take an integer $D$ with $3\le D$ and
$(D+1)^{12}\le n'$. Put
$$m=\min\Big(D-1,\ \Big\lfloor \frac{\ln n'}{6\ln(D+1)}\Big\rfloor\Big)\ (\ge 2),\qquad L=\Big\lfloor\frac{D-1}{m}\Big\rfloor\ (\ge1).$$
For every deterministic strategy with $k=n$ agents there is a tree with exactly $n$ nodes and
height exactly $D$ on which the strategy needs at least $L\binom m2\ge (D-1)(m-1)/4$ rounds. In
particular:
* $T(n,D)\ge\binom{D-1}2\ge D^2/16$ for $D\le c\log n/\log\log n$ (any $c<1/6$, $n$
  large), where $m=D-1$ and $L=1$;
* $T(n,D)=\Omega(D\log n/\log D)$ for $\log n/\log\log n\le D$ with
  $(D+1)^{12}\le\lfloor n/2\rfloor$;
* $T(n,D)=\Omega(D/\delta)$ for $D=n^{\delta}$ with $\delta\le1/12$.

The same bounds hold for rooted dispersion with $k=n$ agents in any model (§1). Both $n$ and
$D$ are fixed before the game starts, so the bounds also hold against algorithms that know $n$
and $D$; Augustine–Moses robots, for instance, know $n$.

*Proof.* We run the revealer of Disser et al. (Algorithm 1) with the parameters $(n',L,m)$,
with two changes: the fix of §4.2, and one padding move at the end.

**Hypotheses of Lemma 4.1 for $(n',L,m)$ and $k=n\le 3n'$.** Because $L\le D$ and
$(2L)^{1/m}\le 2D$, we have $18L(m+1)^2(2L)^{1/m}\le 36D^4\le(D+1)^6$. The last inequality
holds for every $D\ge2$; checking $D=2,3,4$ directly and using $(D+1)^2\ge36$ for $D\ge5$.
Also $(D+1)^6\le n'^{1/m}$ by the choice of $m$. Hence
$k\le 3n'\le n'^{1+1/m}/(6L(m+1)^2(2L)^{1/m})$. Next, $16^m\le n'^{\ln16/(6\ln 4)}\le n'^{0.34}$
and $L\le D\le n'^{1/12}$, so $n'\ge L\cdot16^m$. Finally, $m\ge2$ because $(D+1)^{12}\le n'$.

**What the run gives.** By Claims 1–3 of the proof (with the fix of §4.2):
* $S_{m-1}\neq\emptyset$, so the game has not ended at round $t^*-1$, where
  $t^*=t_{m-1}=L\binom m2$;
* the revealed tree $T_{t^*}$ has height $Lm\le D-1$;
* $T_{t^*}$ has at most $\tfrac76 n'$ nodes, as computed in §4.2.

**Padding.** At round $t^*$ the revealer attached, at each $v\in S_{m-1}$, a path ending in a
star with at least one leaf at depth $Lm$. Let $w$ be such a leaf. It appeared only at round
$t^*$, so it is not in $A_{t^*}$, and at round $t^*+1$ the revealer may legally attach a
subtree at $w$. Attach a path of $D-Lm-1\ge0$ further vertices, and hang the remaining
$r=n-|V(T_{t^*})|-(D-Lm-1)$ nodes as leaves at its end. Since
$r\ge n-\tfrac7{12}n-D>0$, we have $r\ge1$, which is needed for height exactly $D$.

The final tree has exactly $n$ nodes and height exactly $Lm+(D-Lm-1)+1=D$. The explorer's run
on this fixed tree coincides with the game up to round $t^*$, because the explorer is
deterministic and every attachment was made at an unvisited vertex. So some node is still
unvisited after $t^*-1$ rounds.

**Arithmetic.** $L\ge(D-1)/(2m)$, so
$L\binom m2\ge\frac{D-1}{2m}\cdot\frac{m(m-1)}2=\frac{(D-1)(m-1)}4$.
* In the first regime $m=D-1$ and $L=1$, so the exact value is
  $L\binom m2=\binom{D-1}2=(D-1)(D-2)/2\ge D^2/16$ for all $D\ge3$. The cruder bound
  $(D-1)(m-1)/4$ would fail at $D=3$.
* In the second regime $m=\Theta(\log n/\log D)$.
* In the third regime $m\ge\lfloor 1/(6\delta)\rfloor-O(1)$. $\square$

### 4.2 A small gap in Disser et al.'s proof, and its repair

The revealer attaches at $v\in S_i$ "a path of length $L-1$ with a star with $L(i+1)a_{t_i}(v)$
leaves at the end". If $a_{t_i}(v)=0$, which happens when no agent is in $v$'s branch, the
star has no leaves. Then:
* $v$ has no descendant at depth $L(i+1)$;
* Claim 2 ("$|K_{i+1}|=|S_i|$") fails;
* for $L=1$ nothing is attached at all.

This can really happen: $S_i$ is chosen to minimise $a_{t_i}$, so branches with no agents are
picked first.

**Repair.** Attach $\max(1,\,L(i+1)a_{t_i}(v))$ leaves. Claim 2 still holds:
* An agent outside $v$'s branch must pass through the root, so it reaches depth $L(i+1)$ at
  round $t_i+L(i+1)=t_{i+1}$ at the earliest. (Agents at the root are in no class.)
* The $a=a_{t_i}(v)\ge1$ agents inside the branch can visit at most
  $a\lceil(L(i+1)-1)/2\rceil<aL(i+1)$ of the pendant leaves before round $t_{i+1}$.

The size bound changes by at most $\sum_i|S_i|\le\frac{n}{2L}\sum_{i\ge1}(2\alpha)^i\le n/6$,
using $\alpha\le1/8$. So the tree has at most $\tfrac76 n$ vertices instead of $n$. This only
costs a constant factor; above we absorb it by working with $n'=\lfloor n/2\rfloor$. Lemma 4.1
and Theorem 2.5 hold after the repair, up to constants.

**Two further points.**
* *Exactly $n$ vertices.* Lemma 4.1 and Theorem 2.5 also assert a tree "on $n$ vertices",
  but the proof shows only *at most* $n$. The padding inside the game in §4.1 fixes this.
* *Versions checked.* The gap is present in the arXiv version and, according to the referee,
  in the SIROCCO version. I did not check the TCS 2020 version, which may have fixed it.

### 4.3 Upper bounds for $k=n$ (strong model)

These translate published bounds; none of them is new here.
* **BFS phases** (Disser et al. §2): $O(D^2)$. The paper says $D^2$, but agents do not start
  each phase at the root, so a phase can take up to $2D$ rounds, giving about $2D^2$.
* **Cosson–Massoulié 2026**, Thm 1.2: $2n/k+O(D\log^2 k)$, which is $O(D\log^2 n)$ for $k=n$.
  So $T(n,D)=o(D^2)$ whenever $D=\omega(\log^2 n)$.
* **Yo\*** (2014), as quoted: $D\log^2 n\cdot 2^{O(\sqrt{\log D\log\log n})}$. Take
  $D=(\log n)^C$. Then $2^{O(\sqrt{\log D\log\log n})}=(\log n)^{O(\sqrt C)}$, so the bound is
  $o(D^2)$ once $C$ exceeds an absolute constant $C_0$.

  This conclusion is *conditional*. Disser et al. paraphrase Yo\* with side conditions on $k$
  and $n$. If those were hypotheses of the theorem, then at $k=n$ the threshold would rise to
  $D\ge(\log n)^{\Omega(\log\log n)}$. The $\omega(\log^2 n)$ threshold above does not depend
  on Yo\*.
* **$\mathrm{BFDN}_2$** (2023): $O(\sqrt n+D^{3/2}\log n)=o(D^2)$ for $D=\omega(n^{1/4})$.
* **CTE** (2006), write-read model: $O(n/\log n+D)$. This is $\Theta(D)$ for
  $D\ge n/\log n$, so the bound is tight there.

**Dispersion, strong model:** add $2D$ rounds to any of these. **Dispersion, local model:**
$O(\min(D^2,n))$ (Augustine–Moses; Kshemkalyani et al. 2025, $O(k)$).

### 4.4 Answer

* **Strong model:** $\Omega(D^2)$ is necessary exactly in the sense of Theorem A for
  $D\le c\log n/\log\log n$. It is not necessary for $D=\omega(\log^2 n)$.
* **Local dispersion:** $\Omega(D^2)$ is necessary for $D\le c\log n/\log\log n$. It is not
  necessary for $D=\omega(\sqrt n)$.

The adaptive-adversary idea "hide a heavy subtree at each of $D$ levels, each level costing
$\approx D$" cannot work for large $D$. With $n$ agents, an algorithm can keep a logarithmic
number of geometrically weighted reserves; this is what the multiscale regulariser of
Cosson–Massoulié does. Each hidden level then costs only $O(\log^2 n)$ amortised rounds.

## 5. Computer checks

None. The results are short analytic arguments. The four small cases $D=2,\dots,4$ of the
inequality $36D^4\le(D+1)^6$ were checked by hand: $576\le729$, $2916\le4096$ and
$9216\le15625$.

## 6. Caveats

* The threshold $\omega(\log^2 n)$ rests on an arXiv preprint (September 2026) that has not
  been refereed. Without it, the refereed threshold is $\omega(n^{1/4})$ (BFDN, which I
  checked directly). The threshold $(\log n)^{C_0}$ from Yo\* holds only if the quoted bound
  is unconditional, and I could not check that (§4.3).
* The $o(D^2)$ upper bounds are for the strong model. They do not give $O(\log n)$-bit,
  local-communication dispersion algorithms.
* The hard trees have unbounded degree, up to about $n$. For bounded degree $\Delta$,
  $\mathrm{BFDN}$ runs in $O(D^2\log\Delta)$ and the question changes.
* Theorem A is stated for $(D+1)^{12}\le\lfloor n/2\rfloor$. Above that, only $\Omega(D)$ together with
  $O(D\log^2 n)$ is claimed.
* "Necessary" is meant for worst-case trees of height exactly $D$ with exactly $n$ nodes, and
  for deterministic algorithms. Randomised algorithms are not covered: the game argument
  needs determinism.

## 7. What remains open

1. **The window $c\log n/\log\log n\ll D\ll\log^2 n$** (strong model). At the bottom of the
   window $T(n,D)$ lies between $\Omega(D\log n/\log D)$ and $O(D\min(D,\log^2 n))$.
   A proof of $\Omega(D^2)$ at $D=\Theta(\log n)$ would imply, and is at least as hard as,
   a deterministic synchronous competitive ratio of $\Omega(\log k)$ for $k=n$. The converse
   fails. The best known bound is
   $\Omega(\log k/\log\log k)$ (Dynia et al. 2007; Disser et al.). The best upper bound is
   $O(\log^2 k)$.
2. **Local-communication dispersion with $O(\log n)$ bits** for $\log^2 n\ll D\ll\sqrt n$.
   Can a BFDN-like or multiscale algorithm be run with settled agents acting as
   $O(\log n)$-bit whiteboards, in $o(D^2)$ rounds? Or is there a lower bound specific to
   the local model?

   CTE is the natural first candidate. It already works in the write-read (whiteboard)
   model, and with $k=n$ the settled agents could serve as the whiteboards. That would refute
   $\Omega(D^2)$ locally for $D=\omega(\sqrt{n/\log n})$. Whether it works depends on how much
   whiteboard memory CTE needs, which I have not checked.
3. Whether the $D^2$ behaviour survives for bounded-degree trees.
