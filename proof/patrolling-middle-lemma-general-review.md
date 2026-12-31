# Referee report: the middle lemma for two robots in the middle, every even f

Report refereed: `proof/patrolling-middle-lemma-general.md` (Theorem O, Theorem E, the even-$m$
partial lemmas, the corollary $\Lambda^f_{2f+4}=\frac{f+2}{f+4}$ for $f\equiv2\pmod4$), with the
working notes `search/patrolling-faulty/middle_general/sub/notes.md`. Background, already
refereed: `proof/patrolling-faulty-even-f.md` (the reduction) and `proof/patrolling-middle-lemma-r2.md`
(Lemma T, Theorem D). My scripts are in `search/patrolling-faulty/middle_general/review/`. They
were written from scratch and import nothing from the author's code. The report was not edited.

## Verdicts

| claim | verdict |
|---|---|
| Lemma 1 (word cost, surcharge $2D-1$ on both sides) | **Correct.** Re-derived (§2). |
| Lemma 2 (rigid window, odd $m$) | **Correct**, including the equality case of (a). |
| Lemma 3 (level $1/2$) and its consequences | **Correct.** |
| Lemma 4 (descent step) and its mirror | **Correct.** One sentence of (iii) is loose (N1). |
| Theorem O, Steps 0–3 | **Correct.** One trivial range fix in Step 3 (N2). |
| Lemma T and the parent reduction deliver the hypotheses for general $K$ | **Yes**, with one wording fix to Lemma T's stated range of $\delta'$ (G1′). |
| Corollary: $\Lambda^f_{2f+4}=\frac{f+2}{f+4}$ for $f\equiv2\pmod 4$ | **Proved**, given Theorem O, Lemma T and the reduction. Scaling checked. |
| Theorem E (parity count) | **Correct.** Two statements need rewording: "sharp" (E-a) and Corollary E1's last bullet (E-b). |
| Even-$m$ partial results (Lemma 3′, separation lemma, chain corollary) | Correct as stated, after one definitional fix in the chain corollary (P1). |
| §4.1 (Theorem 1 inside the middle, $\mu_y=\max(m+1-2y,m+2y)$) | **Correct.** Reproduced by my evaluator. |
| Numerics (§0, §5) | **No counterexample** with my independent code. **Two descriptive statements are wrong** (C1, C2). |
| Literature verdict | Agreed (Semantic Scholar: 32 citing records, none on this question). |

Confidence that Theorem O is correct: about 90 %. Confidence in the corollary for
$f\equiv2\pmod4$: about 88 % (it also rests on Lemma T and the reduction, both refereed).
Theorem E: about 93 %. The remaining doubt is the usual doubt about a new continuous-time proof
refereed once.

## 1. Do the hypotheses for general $K$ come from Lemma T and the reduction?

**The reduction.** For $\Lambda(P)<\mu<1$, pick $\mu'\in(\Lambda,\mu)$. The $f+1$ visitors of the
point 0 in a window of length $\mu'$ centred at $t_0$ lie in $[0,\mu'/2]\subset[0,\mu/2)$ at time
$t_0$. So each side region holds at least $f+1$ robots, and the closed middle
$M=[\mu/2,1-\mu/2]$ holds at most $k-2(f+1)=2$ robots. Nothing here depends on $f=2$. Every point
of $M$ has $K=f+1=2m+1$ distinct visitors per window of length $\mu$. ✔

**Lemma T.** The token construction never uses $K$. The truncation fix of the r2 referee (keep
only *deep* components, those reaching distance $\delta'$ from their entry side) works for
**every** $\delta'\in(0,1/2)$ in scaled units:
- crossings are deep;
- a component visiting $b\in[\delta',1-\delta']$ is deep;
- each deep component lasts at least $2\delta'$, so events are locally finite;
- the pretend counts satisfy $L'\ge L$, $R'\ge R$, $\mathrm{occ}'\le\mathrm{occ}\le2$, because a
  change of side needs a crossing, which is deep.

The fix therefore carries over to $K=2m+1$. Theorem O uses only levels in $[\delta',1-\delta']$
with $\delta'<\varepsilon/4$, chosen after $\mu$. That is legitimate, since Lemma T is applied to
one fixed strategy and one fixed $\mu$.

**G1′ (wording).** The r2 report states the truncation with "$\delta'\in(0,1-\mu/2)$". If $\mu$ is
read as the scaled window, this range is **empty** for $K\ge5$, because there $\mu_s\approx m+1\ge2$.
The restriction comes from Theorem D's needs, not from the construction.
- *Fix:* in this report's §1 (or in a note in r2), say that the truncated Lemma T holds for every
  $\delta'\in(0,1/2)$, and that Theorem O takes $\delta'<\varepsilon/4$.

**Scaling.** $D=1-\mu$, $\mu_s=\mu/(1-\mu)$, and $\mu_s\ge m+1\iff\mu\ge\frac{m+1}{m+2}=\frac{f+2}{f+4}$
with $m=f/2$. Theorem 1 gives $\frac{2(\lfloor f/2\rfloor+1)}{k-2\lceil f/2\rceil}=\frac{2(m+1)}{f+4}$,
the same value. Its hypothesis $k\ge2f+3$ holds. ✔

## 2. Theorem O, step by step

Notation as in the report: $m=2s-1$, $\mu=2s-\varepsilon$, $\kappa=1-\varepsilon/2$.

**Lemma 1.** ✔
- The time from $l(S_0)$ to $f(S_p)$ splits exactly into $p$ turns and $p-1$ inner hovers.
- Turn $k$ lasts at least $2d(b,w_k)$ plus the bounces inside it. The departure to the end
  (at least $d$), the bounces, and the return (at least $d$) are disjoint in time.
- $\sum$ (turn minima) $=p+(1-2b)(n_R-n_L)$.
- $n_R-n_L=\delta+\#RR-\#LL$, with $\delta\in\{-1,0,1\}$.
- The inner segment $S_k$ with $w_k=w_{k+1}$ is a bounce through $b$ on that side, since it
  starts and ends with touches inside turns $k$ and $k+1$.
- Surcharges: $-(1-2b)+2(D-b)=2D-1$ and $(1-2b)+2(D-1+b)=2D-1$. ✔

**Harmful bounces.** For $b\le1/2$, a left bounce through $b$ that is not harmful has $D\ge1/2$
and $D>\kappa-b$. So its surcharge is at least $\max(0,1-\varepsilon-2b)$. A right bounce through
$b$ has $D\ge1-b$, so its surcharge is at least $1-2b\ge0$. ✔

**Lemma 2.**
- **(a)** $l(S'_1)>t$ and $f(S'_q)\le t+\mu$ give a strict inequality $<\mu$.
  - $q-1\ge2s$ with $\delta\ge0$: the cost is at least $2s>\mu$.
  - $q-1=2s$ with $\delta=-1$: $\#RR-\#LL$ is odd, so there is an inner bounce, and the cost is
    at least $2s-(1-2b)+\max(0,1-\varepsilon-2b)\ge2s-\varepsilon=\mu$. This contradicts $<\mu$.
    The case $1-\varepsilon-2b<0$ also works, because there $2s-(1-2b)>\mu$.
  - $q-1\ge2s+1$: the cost is at least $2s+2b>\mu$. ✔
- **(b)** The word starts with $R$, so $\delta\ge0$. All surcharges are non-negative (the
  window is free), so $p\le\mu<2s$. With (a) and the $4s-1$ visitors of (0b), equality is
  forced. ✔
- **(c)** $p=2s-1$ is odd, so $e+\#RR-\#LL$ is odd.
  - If $\#LL=0$, the cost is at least $2s-2b+W_A$. That is (I).
  - Otherwise one LL surcharge gives (II): $W_A\le2(\kappa-D_\lambda)<2b$. ✔

**Lemma 3.** At $b=1/2$ every turn costs at least 1, every bounce through $1/2$ has $D\ge1/2$,
and the per-robot maxima are $2s$ (free) and $2s-1$ (anchored).
- The excess is at most $1-\varepsilon$.
- (i): each robot has at least $2s-1\ge1$ visitors per window.
- (ii): a shallow bounce misses $1/2$, so it lies in the first turn of the span anchored at the
  previous $1/2$-visitor, and $2D\le$ waste $\le1-\varepsilon$.
- The cap $\kappa-D\le(1-\varepsilon)/2$ for deep bounces needs no lemma. ✔

**Lemma 4.**
- (i) A left bounce visiting $b$ at a time $\ge t\ge T$ ends after $T$. ✔
- (ii) follows from (i) and Lemma 2(a). ✔
- (iii) is correct.
  - **N1 (loose sentence).** "By (ii), $A$ visits $b$ before and after $\rho$" is not literally
    what (ii) says when $\rho$ starts before $T+\mu$.
  - What is needed is the existence of $S_0$. It holds:
    - if $\mathrm{start}(\rho)\le T$, then $\rho$ covers $(T,T+\mu]$, which contradicts (ii);
    - otherwise the visit in $(T,T+\mu]$ that (ii) provides lies before $\mathrm{start}(\rho)$.
  - The report's own next bullet ($l(S_0)<T$ is impossible) then finishes the argument.
  - *Fix:* replace the sentence with this two-case argument.
- Consequences: picking $b\in(\beta,\min(D,1-D))\subset(\beta,1/2]$ is legitimate. The deep-reach
  bound $\max(0,\beta-\varepsilon/2)$ follows from $1-D\le\beta$. ✔
- The mirror is a genuine symmetry of the hypothesis. ✔

**Theorem O.**
- **Step 0(a).** $2s+1<4s-1$ for $s\ge2$. ✔
- **Step 0(b).** With only left bounces late, $S_1$ is an *inner* visitor of the $1/2$-anchored
  span because $2s-1\ge3$.
  - So $2D-1\le1-\varepsilon$, that is $D\le\kappa$.
  - The interval $(\kappa,1-\delta')$ is then unvisited, which contradicts (H3').
  - The "last visit before a late touch of 1" argument is right: after it the robot is above $b$,
    so its segment ends at 1. ✔
- **Step 1.** The limits exist by monotonicity. The two inequalities pass to the limit. ✔
- **Step 2.** Checked with explicit inequalities.
  - $b=r+2\eta'<\tfrac{1-\varepsilon}2+\tfrac\varepsilon2=\tfrac12$.
  - $b>\max(r_L(T),\delta')$, because $\delta'<\varepsilon/4\le r$.
  - A deep near-extremal right bounce would have reach at most $r+\eta'-\varepsilon/2<r-\eta''$.
  - $\rho$ misses $b$, and the anchor is at or after $T+\mu$.
  - In case (II), $\lambda$ ends after $T+\mu$, so the mirror Lemma 4 gives
    $\kappa-D_\lambda\le r+\eta'-\varepsilon/2$.
  - $2(r-\eta'')<W_A\le2r+4\eta'-\varepsilon$ is impossible when $2\eta'+\eta''\le\varepsilon/2$. ✔
- **Step 3.** Correct.
  - **N2 (trivial).** Take $b\in(\max(r_L(T),\delta'),\min(\varepsilon/2,1/2))$. Lemmas 2 and 4
    need $b\le1/2$, and $\varepsilon/2$ may exceed $1/2$ in principle.
  - In case (II), $\min(D_\lambda,1-D_\lambda)\ge\min(1/2,\varepsilon/2)\ge\varepsilon/4$, which
    contradicts the mirror Lemma 4. ✔

**Waits, wiggles, accumulation.** Only first and last visits, Lipschitz travel and (G2) are used.
Every extra behaviour enters as non-negative waste. The truncated first segment is never an
anchor (anchors are late). ✔

I tried to break the proof at the delicate points the brief lists:
- the equality case of 2(a);
- the parity in 2(c);
- the margin $\varepsilon/2$, which Step 2 needs exactly where it is used: without it,
  near-extremal deep bounces could not be excluded;
- the use of Lemma 3 to keep the range $(r_L,1/2]$ non-empty.

None of them fails.

## 3. Theorem E

The proof is correct.
- **Step 2.** The crossings alternate at $y$. L-zones, R-turns and Y-hovers tile late time.
- **Step 3.** The three-case assignment to L-turns is right. L-zones and Y-hovers of one robot
  are disjoint, so $B(W)\le4$. Then $2n+B\ge2m+1$ gives $n\ge m+1-B$. The notes' sharper form
  $n\ge m+1-\lceil B/2\rceil$ is also right but not needed.
- **Steps 4–6.**
  - The expectation over $t_0$ gives $\mathbb E\sum B\le Z/\mu$, with the L-zone and Y-hover time
    taken inside the horizon.
  - (E1)–(E3) and the algebra check out: $H(\mu+2y)\ge(m+1)J\mu-O(1)$.
  - The $O(1)$ terms are bounded per robot by the turns cut at the two ends of the horizon,
    independently of $J$. ✔
- **Degenerate cases.** These are right. A parked robot leaves at least $2m$ visitors to the
  other, which needs $\mu\ge2m(1-2\delta')\ge m+1$ for $m\ge2$.

Corrections:
- **E-a ("sharp").** The bound is sharp only for the **pointwise** version: hypothesis (H3') at
  the single level $y$, plus $\mu>2$.
  - Under the full hypothesis of the middle lemma it is not sharp for odd $m$, where Theorem O
    gives $m+1$.
  - The mirrored alternation has $\max_b\mu_b=m+1$, so it does not witness $m+1-2y$ for the full
    hypothesis.
  - *Fix:* say "sharp pointwise", in §0, after Theorem E, and in the Remarks.
- **E-b (Corollary E1, last bullet).** "Those on the other side stay below depth 1" is vacuous:
  every bounce has depth $<1$. What is needed is $\sup$ of the late depths $<1$ (bounded away
  from 1), so that $H_L+H_R<1$ for some $T$. *Fix the wording.*
- **E-c (Step 1, minor).** The area bound is $\int_{\delta'}^{1-\delta'}K\,db=K(1-2\delta')$, not
  $K-2\delta'$. This is immaterial.

## 4. Even $m$ (§4.4)

- **Lemma 3′.** Correct: $2s+(2s+1)=K$, and the excess is at most $1-\varepsilon$.
- **Separation lemma.** Correct.
  - $A$'s word has no LL, so $A$ has at most $2s$ visitors.
  - For $B$, a word starting with $R$ with no LL and odd length $2s+1$ has $n_R-n_L\ge1$, which
    gives the cost $2s+2-2b+W_B$.
- **"Why Lemma 2 fails"** (the word $LR\cdots L$ of cost $2s+2b<\mu$). Correct.
- **P1 (chain corollary).** It writes $a-a_*=2+(\text{A's waste in }(a_*,a))$. With waste defined
  as "bounces missing $b$ plus inner hovers", only "$\ge$" holds: a wait at an end is not counted.
  Then the subtraction that gives $W_B+\dots\le4b-2\varepsilon$ is invalid.
  - *Fix:* define the waste $W$ as the **total excess** of the span over its turn minima, that is,
    everything beyond $2d(b,\cdot)$ per turn, including waits. Lemma 1 and the separation lemma
    hold verbatim with this $W$. The chain corollary is then correct.

## 5. Independent computations (about 8 CPU-minutes, one core)

**My evaluator.**
- Files: `review/rev.c` (C core) and `review/rev.py`.
- Two periodic 1-Lipschitz polygonal lanes with waits. A new segment starts after every touch of
  0 or 1, and each period's segments are distinct.
- $\mu_b$ is the supremum, over window starts at visit times, of the time to the $K$-th distinct
  segment in $(t,t+L]$.
- The maximum over $b$ is taken on a grid, the waypoint heights $\pm10^{-9}$, $10^{-7}$,
  $1-10^{-7}$ and $1/2\pm10^{-10}$.
- **A level with no visit counts as $\infty$.** My first version returned 0 there. Its random
  runs were discarded, and all runs below use the fixed version.

Sanity checks (`sanity.py`):

| schedule | $K=3$ | $K=5$ | $K=7$ |
|---|---|---|---|
| mirrored alternation | 2 | 3 | 4 |
| two alternations, same phase | 2 | **4** | 4 |
| two alternations, phase 0.37 | 2 | 3.63 | 4 |
| one alternation alone | 4 | 6 | 8 |

- The per-level profile of the mirrored alternation for $K=7$ equals $\max(4-2y,3+2y)$ exactly.
- $X,R(h),Y,L(1-h)$ against its half-period shift gives 2 for $K=3$, as in r2.

| run | what | result |
|---|---|---|
| `phase_scan.py` | two alternations, phase $\varphi\in[0,2]$ | $K=5$: exactly $3+\lvert1-\varphi\rvert$; $K=7$: 4 at every phase |
| `rsearch.py 7 11 55 rand` | two **independent** random lanes (2–9 waypoints, waits, random padding point, phase), local search | 164 patterns, min **4.000000** |
| `rsearch.py 7 12 75 word` | independent lanes built from 1–3 cycles of $X$, $Y$ with 0–2 bounces of random depth (shallow, any, deep) per side, waits | 228 patterns, min **4.000000** |
| `rsearch.py 5 21 55 rand` | as above, $K=5$ | 165 patterns, min **3.005** |
| `rsearch.py 5 22 75 word` | as above, $K=5$ | 217 patterns, min **3.021** |
| `targeted.py` | (A) $X,Y,L(D)$ against $X,Y,R(D')$; (B) $X,R(h),Y,L(g),X,Y$ against a copy or the mirror; (C) alternations with an extra deep left bounce (depth up to 0.97, near $\kappa$) every 1–3 cycles; 16 phases | $K=7$: min **4.169**. $K=5$: min **3.000** (family B) |
| `famB.py` | family B on a $19\times19$ grid of $(h,g)$ with 32 phases, plus a dense re-check | min **3.000000** at $g=1-h$, copy shifted by half a period (period 6); also $3.000$ at $(h,g)=(0.2,0.8)$ |

**Nothing went below $m+1$.** The $K=7$ result is consistent with Theorem O. The $K=5$ result
supports the conjecture.

**C1 (wrong numerical statement).** §5's table row "`families.py` (1)" says that for $K=5$ two
alternations give "otherwise up to 3.5". The value is $3+|1-\varphi|$, which reaches **4** at
$\varphi=0$ (same phase). This is also checked with the author's own `vev.py`: 4.0 at
$\varphi=0$.

**C2 (wrong numerical claim).** §0 and §5 say "for $K\ge5$, bounce families are strictly worse
than $m+1$". This was inferred from the family $X,R(h),Y,L(g)$ only.
- The family $V_1=X,R(h),Y,L(1-h),X,Y$, with $V_2$ equal to $V_1$ shifted by half its period
  (3), evaluates to exactly **3.000 = m+1 for $K=5$**, for every $h$ tested.
- So bounces do appear in tight schedules for even $m$.
- This matters for the even-$m$ programme: a proof for $f=4$ cannot rule out bounces, and it must
  be sharp on this family too.
- *Fix:* delete the claim. Record the family as a second tight family for $K=5$, and remove the
  inference "the case $K\ge5$ is more rigid than $K=3$".

## 6. Literature

- I re-fetched Semantic Scholar's citation list of Czyzowicz et al., Algorithmica 79 (2017)
  (DOI 10.1007/s00453-016-0233-9). It has **32** citing records, from 2015 to 2024. The latest is
  "Optimal Delivery with a Faulty Drone" (2024).
- The list covers:
  - search and evacuation with faulty or Byzantine robots;
  - patrolling with priorities and fences (SIROCCO / TCS, arXiv 1809.06727, 1910.01250);
  - continuous patrolling games;
  - resilient strategy synthesis (IJCAI 2023);
  - the 2019 "Patrolling" survey chapter;
  - bamboo trimming;
  - pattern formation.
- None of them treats unreliable robots on a segment beyond citing the model.
- Extended web searches for 2025–2026 work on fault-tolerant, unreliable or corrupted patrolling
  found nothing new.

I agree with the verdict: no published improvement for even $f$, and nothing on $k=2f+4$.
Confidence about 85 %.

Not accessed: Google Scholar's "cited by" list, and the full text of the 2019 survey chapter.

## 7. Requested corrections

1. **G1′:** state that the truncated Lemma T holds for every $\delta'\in(0,1/2)$. The r2 range
   $(0,1-\mu/2)$ is empty for $K\ge5$ in scaled units.
2. **N1:** in Lemma 4(iii), replace "By (ii), $A$ visits $b$ before and after $\rho$" with the
   two-case existence argument of §2.
3. **N2:** in Step 3, take $b<\min(\varepsilon/2,1/2)$.
4. **E-a:** call Theorem E's bound "sharp pointwise" (hypothesis at the single level $y$). It is
   not sharp under the full hypothesis for odd $m$.
5. **E-b:** in Corollary E1, say "with depths bounded away from 1". **E-c:** write $K(1-2\delta')$.
6. **P1:** in §4.4, define the waste as the total excess over the turn minima, waits included.
7. **C1, C2:** correct the two numerical statements, and add the tight bounce family for $K=5$.

With these, Theorem O and the corollary $\Lambda^f_{2f+4}=\frac{f+2}{f+4}$ for every
$f\equiv2\pmod4$ stand. None of the corrections touches the logic of Theorem O.
