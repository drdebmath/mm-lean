# Referee report on `proof/tree-dispersion-d-squared.md`

Date: 21 October 2026.

**Sources read in full:**
* Disser, Mousset, Noever, Škorić, Steger, arXiv:1610.01753v1 (local copy
  `Disser2020General.pdf`). I also read the author's SIROCCO version
  (`DisserMoussetNoeverSkoricSteger18.pdf` on the author's homepage), and Lemma 4.1 and
  Algorithm 1 read the same there.
* Cosson–Massoulié, arXiv:2609.26789v1, "Polylogarithmic Collective Tree Exploration",
  22 September 2026. Its existence is confirmed on arxiv.org.
* Cosson–Massoulié–Viennot (BFDN), including Theorem 8 and Appendix A.
* Augustine–Moses 2018, §3.1 and footnote 1.
* Kshemkalyani–Molla–Sharma 2020 (global model), Theorem 2.3.
* Kshemkalyani et al. 2025 (arXiv:2503.16216), abstract.

**Not accessed:**
* The TCS 2020 journal version (vol. 811), which is behind a paywall. It may already have fixed
  the gap in §4.2.
* Ortolf–Schindelhauer, SIROCCO 2014: the Freiburg server refused connections, and Springer and
  ResearchGate are behind paywalls.
* The full text of Fraigniaud et al. 2006 (CTE): I saw only its abstract, on Pelc's page.

## Overall verdict

The report is **essentially correct**. Theorem A, the repair and the padding hold. The
two-sided bound $c\,D\min(D,\log n/\log D)\le T(n,D)\le C\,D\min(D,\log^2 n)$ for
$3\le D\le n^{1/12}$ holds in the strong model. The transfer to dispersion is sound.

I found:
* one overstatement that must be corrected (claim 5);
* one wrong model attribution (CTE);
* three minor slips.

None of these affects the main answer.

| claim | verdict |
|---|---|
| (A) $\Omega(D^2)$ for every $D\le c\log n/\log\log n$ (Theorem A, with all three regimes) | **Correct.** One arithmetic slip, at $D=3$ (E3). |
| (repair) the gap in Disser et al. when $a_{t_i}(v)=0$; the fix attaching $\max(1,L(i+1)a)$ leaves | **The gap is real and the repair is correct.** The size bound $\le\frac76 n$ is right. |
| padding to exactly $n$ nodes and height exactly $D$ | **Correct.** It needs $r\ge1$, not $r\ge0$ (E2). It also fixes a second unstated point in Disser et al. (see below). |
| (no) $o(D^2)$ for $D=\omega(\log^2 n)$ via Cosson–Massoulié Thm 1.2 | **Correct.** The model matches (deterministic, synchronous, unrestricted communication). The paper is an unrefereed preprint, as the report says. |
| older "no" results (Yo\*, BFDN$_2$, CTE) | **BFDN$_2$ and CTE are correct as bounds.** CTE's model is misattributed (E1). Yo\* rests on a secondary quotation, as the report admits, and I could not verify it either (see (4)). |
| transfer of the lower bounds to rooted dispersion with $k=n$ | **Correct**, and in fact stronger than the report says (see (3)). |
| (5) the window is "the same as" raising the competitive lower bound to $\log k$ | **Overstated (E4).** It is one direction only. |
| literature verdict ("not stated anywhere") | **Plausible**; I found nothing contrary. Medium-high confidence is appropriate. |

## (1) Disser et al.: Lemma 4.1, Claim 2, Theorem 2.5

**The statements are quoted correctly in report §2.**
* Lemma 4.1 requires $n\ge L\cdot16^m$ and $k\le n^{1+1/m}/(6L(m+1)^2(2L)^{1/m})$. It gives
  a tree of height $Lm$ needing $L\binom m2$ rounds.
* Theorem 2.5 takes $L=1$ and $m=\lceil\sqrt{\log n}\rceil$, and gives $D^2/3$.
* Theorem 2.6 (ratio $\omega(1)$ on trees of height $\ge D$, for $D\le n^{o(1)}$) is quoted
  correctly.

**The gap is real.** Algorithm 1 attaches at each $v\in S_i$ "a path of length $L-1$ with a
star with $L(i+1)a_{t_i}(v)$ leaves at the end". Nothing prevents $a_{t_i}(v)=0$:
* the lemma quantifies over every deterministic strategy;
* for example, a strategy that keeps all agents at the root at time $t_1$ gives $a\equiv0$;
* $S_i$ is chosen to minimise $a$, so empty branches are picked first.

When $a=0$:
* the deepest new vertex is at depth $L(i+1)-1$, and for $L=1$ nothing is attached at all;
* Claim 2 ("a descendant of $v$ at depth $L(i+1)$ is unvisited at round $t_{i+1}-1$")
  fails;
* $|K_{i+1}|=|S_i|$ fails, and with it the lower bound of Claim 3;
* so the revealer as written can lose early.

The proof of Claim 2 tacitly assumes $a\ge1$: "the $a$ agents … cannot visit all
descendants". The SIROCCO text, read on the author's homepage, is identical, so the gap is
not an arXiv-only typo. I could not check the TCS version.

**The repair is correct.** I checked it line by line.
* *Agents outside the branch, or at the root.* Under the paper's $\sim$, the root is in no
  class. Such an agent needs at least $L(i+1)$ moves to reach depth $L(i+1)$ inside $v$'s
  branch. It arrives at round $t_{i+1}$ at the earliest, because
  $t_{i+1}-t_i=L(i+1)$.
* *Agents inside the branch.* At time $t_i$ these agents stand in $T_{t_i-1}$, so not on a
  new leaf. In the $L(i+1)-1$ moves of rounds $t_i+1,\dots,t_{i+1}-1$, each one visits at
  most $\lceil(L(i+1)-1)/2\rceil<L(i+1)$ leaves of a star. So $a\ge1$ agents leave one of
  the $aL(i+1)$ leaves unvisited.
* *When $a=0$.* The one leaf is unreachable before round $t_{i+1}$.
* *Size.* The extra cost is at most $\sum_i|S_i|\le\frac{n}{2L}\cdot\frac{2\alpha}{1-2\alpha}\le
  \frac{n}{6L}$ (using $\alpha\le1/8$). The total is then at most $\frac76 n$, as claimed.
* *Claims 1 and 3.* Both are unaffected.

**A second unstated point in Disser et al.** Lemma 4.1 says "a tree on $n$ vertices", but
the proof shows only "at most $n$" vertices. To make $T_{n,D}$ exact, one must pad inside the
game, at an unvisited vertex. The report's padding in §4.1 does exactly this. The report should
say so explicitly in §4.2, because the cited Theorem 2.5 also has this gap, although trivially.

## (2) Free parameters, padding and the range of $D$

I checked every hypothesis for $(n',L,m)$ with $n'=\lfloor n/2\rfloor$ and $k=n\le3n'$:
* $18L(m+1)^2(2L)^{1/m}\le 36D^4\le(D+1)^6\le n'^{1/m}$. This uses $m\le D-1$, $L\le D$,
  $(2L)^{1/m}\le2D$, and the choice of $m$. The small cases check out: $576\le729$,
  $2916\le4096$, $9216\le15625$.
* $16^m\le n'^{1/3}$, since $m\le\ln n'/(6\ln4)$ for $D\ge3$.
* $L\le n'^{1/12}$, so $n'\ge L\,16^m$.
* $m\ge2$ follows from $(D+1)^{12}\le n'$.
* $Lm\le D-1$.

**Padding.** The padding happens at round $t^*+1$, at a leaf $w$ created at round $t^*$:
* $w\notin A_{t^*}$, so the attachment is legal;
* the star at an $S_{m-1}$ vertex has at least one leaf only thanks to the repair, as the
  report notes;
* the explorer's run on the final tree agrees with the game, since every attachment is made
  at an unvisited vertex;
* the vertex of $K_{m-1}$ that is unvisited at round $t^*-1$ survives in the final tree.

**Strength of the padded construction.** The final tree has exactly $n$ nodes and height
exactly $D$, both fixed before the game starts. So the bound also holds against algorithms
that know $n$ and $D$. This matters because Augustine–Moses robots know $n$ and $m$. The report
should state this as a feature.

**Range.**
* $m=D-1$ exactly when $D-1\le\lfloor\ln n'/(6\ln(D+1))\rfloor$. That is
  $D\le c\log n/\log\log n$ with any $c<1/6$, for large $n$.
* The second regime is $m=\Theta(\log n/\log D)$, giving $\Omega(D\log n/\log D)$.
* The third regime gives $m\approx1/(6\delta)$. Since $m\ge2$, $m-1\ge m/2$, so the bound is
  $\Omega(D/\delta)$.
* Hence the lower half of the two-sided bound holds for $3\le D\le(n/2)^{1/12}$. The report
  writes $n^{1/12}$; the difference is a constant-factor change in $D$, so it is harmless, but
  the status line should say $(D+1)^{12}\le\lfloor n/2\rfloor$.

## (3) Transfer to dispersion

**The transfer is correct.** With $k=n$, the round at which a dispersed configuration is
first reached has every node occupied, so every node has been visited by then. Hence
dispersion time $\ge$ exploration time, whether or not agents terminate or return.
Exploration in Disser's game requires no return, so nothing is lost.

A deterministic dispersion algorithm in a weaker model can be simulated by the strong-model
controller:
* the model may have anonymous nodes, ports, local communication, agent identifiers or
  bounded memory;
* the controller derives a port numbering at each node from the node labels when the node is
  first visited;
* the numbering stays fixed afterwards, because the revealer attaches only at unvisited
  vertices.

The rounds are the same synchronous one-edge moves. The citations check out:
* Augustine–Moses §3.1 makes this argument;
* Kshemkalyani et al. (global model), Theorem 2.3, makes it in the global model.

As the report says, both papers cite the bound as if it held for every $D$.

**The converse is also correct, up to a constant.** The report says strong-model dispersion
takes at most the exploration time plus $2D$. This holds: once all nodes have been visited
the tree is known, and any matching of agents to nodes needs at most $2D$ moves, with no
collision constraints.

**Randomised algorithms are not covered**, and the report says so.

## (4) Upper bounds

**Cosson–Massoulié 2026.**
* Thm 1.2, verbatim: "There exists a deterministic synchronous collective tree exploration
  algorithm, with unrestricted communication, that explores any rooted tree with $n$ nodes and
  depth $D$ using $k\ge2$ agents in at most $2n/k+O(\log^2(k)D)$ rounds."
* It is derived from the asynchronous Thm 1.1 by the cyclic-activation reduction of [CM24].
* The model matches the report's strong model, with agents starting at the root.
* For $k=n$ it gives $O(D\log^2 n)$, which is $o(D^2)$ for $D=\omega(\log^2n)$. Correct.
* Dispersion in the strong model takes at most this plus $2D$.
* Caveats: the paper is unrefereed, and the hidden constant is huge ($8192/\log(4/3)$ in
  Thm 2.2). That is irrelevant asymptotically, but worth a footnote.

**BFDN$_\ell$, Thm 8.**
* The exact bound is $4n/k^{1/\ell}+2^{\ell+1}(\ell+1+\min\{\log\Delta,\log(k)/\ell\})
  D^{1+1/\ell}$. The report drops the $\min$ with $\log\Delta$, which is harmless for an
  upper bound.
* At $\ell=2$ and $k=n$ this is $O(\sqrt n+D^{3/2}\log n)=o(D^2)$ for $D=\omega(n^{1/4})$.
  Correct.
* Its model is complete communication and deterministic. Correct.

**CTE (Fraigniaud et al. 2006). Error E1.**
* The report's table gives CTE's model as "complete communication".
* The abstract, on Pelc's page, says the algorithm works in the *write-read* model. There
  robots communicate by writing on and reading from whiteboards at the node they are on. Cosson
  and Massoulié 2026 also call it "limited communication".
* The bound $O(n/\log k+D)$ is attributed to it by every later paper. It applies to $k=n$ in
  the strong model, which is stronger, so the conclusion stands.
* **Fix:** correct the table entry. Then add a remark to §7 item 2: with $k=n$, settled
  agents could act as the whiteboards, so CTE is the natural candidate for refuting
  $\Omega(D^2)$ locally for $D=\omega(\sqrt{n/\log n})$. This depends on how much whiteboard
  memory CTE needs, which I did not check.

**Yo\* (Ortolf–Schindelhauer 2014).**
* The quotation matches BFDN's main text (line "runs in time
  $O(2^{O(\sqrt{\log D\log\log k})}\log k(\log k+\log n)(n/k+D))$").
* The derivation that $D=(\log n)^{C}$ gives $D(\log n)^{2+O(\sqrt C)}=o(D^2)$ for $C>C_0$ is
  correct, *if* that bound is unconditional.
* Disser et al. paraphrase Yo\*'s improvement with side conditions: "$k^{o(1)}$ for
  $k=2^{\omega(\sqrt{\log D\log\log D})}$ and $n=2^{O(2^{\sqrt{\log D}})}$". These are probably
  the conditions under which the competitive ratio is $k^{o(1)}$, not validity conditions.
* But if they were hypotheses of the theorem, then with $k=n$ the second one would force
  $D\ge(\log n)^{\Omega(\log\log n)}$, which is not polylogarithmic.
* **Fix:** the report already flags Yo\* as unverified. It should also call the
  "$(\log n)^{C_0}$ by refereed work" item *conditional on the unconditional form of Yo\**,
  and not lean on it in §0. The $\omega(\log^2 n)$ threshold does not depend on Yo\* at all.

**BFS phases, $D^2$.** This is quoted from Disser §2. In fact each phase can take up to $2D$
rounds, because agents do not start a phase at the root, so the honest bound is $O(D^2)$
(about $2D^2$). The report's $C\,D\min(D,\cdot)$ absorbs this. Minor.

**Local model.** Kshemkalyani et al. 2025 give $O(k)$ time with $O(\log(k+\Delta))$ bits in
the synchronous local model, which is $O(\log n)$ for $k=n$. So $O(n)=o(D^2)$ for
$D=\omega(\sqrt n)$. Correct, as the best *known* local refutation.

## (5) The "equivalence" to raising the competitive lower bound. Error E4

Report §0 and §7.1 say that proving $\Omega(D^2)$ at $D=\Theta(\log n)$ "is the same as"
showing a deterministic synchronous competitive ratio of $\Omega(\log k)$ for $k=n$. Only one
direction holds.
* **$\Rightarrow$ holds.** For $k=n$ the offline optimum is $\Theta(D)$. So $\Omega(D^2)$ at
  $D=\Theta(\log n)$ gives ratio $\Omega(\log n)=\Omega(\log k)$ on trees of that height.
* **$\Leftarrow$ fails.** A ratio-$\Omega(\log k)$ lower bound could be witnessed at another
  height, for example $D=\log^3 n$ with time $\Theta(D\log n)$. That says nothing about
  $D=\Theta(\log n)$.

**Fix:** replace "is the same as" with "would imply (and is at least as hard as)".

The surrounding statements are correct:
* the best known lower bound is $\Omega(\log k/\log\log k)$ (Dynia et al. 2007 for
  $k<\sqrt n$; Disser et al. Thm 2.1 for $k\le n\log^c n$);
* the best upper bound is $O(\log^2 k)$ (Cosson–Massoulié 2026);
* the window $\log n/\log\log n\ll D\ll\log^2 n$ corresponds exactly to the ratio gap
  $[\log k/\log\log k,\ \log^2 k]$ at $k=n$;
* the asynchronous $\Omega(\log^2k)$ regret bound (Cosson–Massoulié 2025) does not transfer
  to the synchronous model, which is right.

## (6) Literature

* My searches (arXiv, DBLP, web) found no paper that states $\Omega(D^2)$ for every
  $D\le c\log n/\log\log n$ or the $T(n,D)$ table.
* Cosson–Massoulié 2026 does not mention the $k=n$, $D^2$ question; it cites [DLS07] as the
  best lower bound.
* BFDN (line 150) explicitly reads Disser's bound as "for a specific adversarial construction
  of trees", which is consistent with the report.

**Novelty.** Theorem A is a modest corollary. Theorem 2.6's proof already runs Lemma 4.1 with
$L=D$ and $m$ growing slowly, which is the same "both parameters free" idea. The report should
cite Theorem 2.6 as the closest existing statement and present Theorem A as its quantitative,
exact-height and exact-size version. The report's confidence (medium-high that it is not
stated explicitly) is appropriate.

## Errors and gaps, with fixes

* **E1 (§2 table, CTE row).** "Complete communication" should read "write-read (whiteboard)
  communication". Add the remark about CTE and local dispersion to §7 item 2 (see (4)).
* **E2 (§4.1, Padding).** "$r\ge0$, this is possible" should read "$r\ge1$". This is needed
  for height exactly $D$, and it holds because $r\ge n-\frac7{12}n-D>0$.
* **E3 (§4.1, Arithmetic, first regime).**
  * The claim "$(D-1)(D-2)/4\ge D^2/16$ for $D\ge3$" is false at $D=3$, where
    $1/2<9/16$.
  * Use the exact value $L\binom m2=\binom{D-1}2=(D-1)(D-2)/2$ when $L=1$. This is
    $\ge D^2/16$ for all $D\ge3$.
  * Alternatively, restrict the general inequality to $D\ge4$.
* **E4 (§0 bullet 3 and §7.1).** Replace "is the same as" with "would imply". The direction
  is explained in (5).
* **E5 (§0 and §2, Yo\*).** Mark the "$(\log n)^{C_0}$" refereed threshold as conditional on
  an unverified, possibly conditioned, quotation (see (4)).
* **E6 (§4.2, minor).**
  * Add that Lemma 4.1 and Theorem 2.5 also assert exactly $n$ vertices while proving only
    at most $n$; the report's padding fixes this.
  * Add that the TCS 2020 version was not checked for the $a=0$ gap.
  * Add that the BFS-phases upper bound is really $O(D^2)$, not exactly $D^2$.
* **E7 (§0 range).** State the range as $(D+1)^{12}\le\lfloor n/2\rfloor$, or "$D\le c'n^{1/12}$".

None of these changes the answer:
* **yes** for $D\le c\log n/\log\log n$ (for every such $D$, exact $n$ and $D$, any model
  weaker than the strong model, deterministic);
* **no** for $D=\omega(\log^2n)$ in the strong model (based on an unrefereed preprint);
* **open** in between.

**Confidence in this review:** high on (1)–(3), high on (4) for Cosson–Massoulié and BFDN,
and medium on the CTE and Yo\* details (secondary sources only).
