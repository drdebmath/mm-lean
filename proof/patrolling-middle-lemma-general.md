# The middle lemma for two robots in the middle, every even f (k = 2f + 4)

Parent reports:
- `proof/patrolling-faulty-even-f.md`: Theorems A and B, and the reduction to the middle lemma;
- `proof/patrolling-middle-lemma-r2.md`: Lemma T and Theorem D, which settle $f=2$, $k=8$.

Both have been refereed. Code for this report: `search/patrolling-faulty/middle_general/`.

**Refereed:** `proof/patrolling-middle-lemma-general-review.md`. The referee accepts:
- Theorem O and the corollary $\Lambda^f_{2f+4}=\frac{f+2}{f+4}$ for $f\equiv2\pmod4$
  (confidence about 90 % and 88 %);
- Theorem E (about 93 %).

The referee's own evaluator found no counterexample.

**Corrections applied** (from that review):
- **G1′.** §1 now says that the truncated Lemma T holds for every $\delta'\in(0,1/2)$ (scaled),
  and that Theorem O takes $\delta'<\varepsilon/4$, chosen after $\mu$. The r2 report's stated
  range $(0,1-\mu/2)$ is empty for scaled $\mu\ge2$.
- **N1.** Lemma 4(iii) now gives a two-case argument for the existence of $S_0$.
- **N2.** In Step 3, $b<\min(\varepsilon/2,1/2)$.
- **E-a.** Theorem E's bound is called sharp only pointwise, that is, with the hypothesis at
  the single level $y$.
- **E-b.** Corollary E1 now says "depths bounded away from 1".
- **E-c.** The area constant is $K(1-2\delta')$.
- **P1.** In §4.4 the waste is the total excess over the turn minima, waits included.
- **C1.** For $K=5$, two alternations give exactly $3+|1-\varphi|$, which reaches 4 at phase
  0. The earlier text said "up to 3.5".
- **C2.** The claim "bounce families are strictly worse for $K\ge5$" is withdrawn.
  $V_1=X,R(h),Y,L(1-h),X,Y$ against its half-period shift gives exactly 3 for $K=5$. So a
  proof for $f=4$ cannot exclude bounces.
- §0, §5 and §6 are updated, and the referee's computations are cited in §5.

## 0. Status in one paragraph

**Solved for half of the even values of $f$ (refereed): for every $f\equiv2\pmod 4$
(that is, $f=2,6,10,\dots$) and $k=2f+4$, $\Lambda^f_{2f+4}=\frac{f+2}{f+4}$.** Theorem 1 of
Czyzowicz et al. is therefore optimal there. **For $f\equiv0\pmod4$ ($f=4,8,\dots$) the
question is open.** The smallest open case is $f=4$, $k=12$, with conjectured value $3/4$
(the known bounds are $[5/7,\,3/4]$).

In the scaled middle lemma for $r=2$ and $K=f+1=2m+1$, the claim is $\mu\ge m+1$. We prove:
- **Theorem O (odd $m$, every schedule).** $\mu\ge m+1$, for two arbitrary 1-Lipschitz
  virtual robots. For $m=1$ this re-proves Theorem D. A higher-effort subagent found it; I
  re-derived every step (§4.3).
- **Theorem E (every $m$, crossing-only at one point).** If, from some time on, every segment
  visiting $y$ is a crossing, then $\mu\ge m+1-2\min(y,1-y)$. The bound is sharp
  *pointwise*: with the hypothesis at the single level $y$, it is attained for every
  $y\le1/4$. Corollary: $\mu\ge m+1$ for every schedule without late bounces, and
  $\mu\ge m+1-2\min(H_L,H_R)$ whenever $H_L+H_R<1$.
- **Partial results for even $m$** (§4.4): rigidity at level $1/2$, and a separation lemma.

For even $m$, the odd-$m$ argument breaks at one point. The anchored robot's span has even
length, so a window is not forced to be tight.

**Numerics.** About 9 CPU-minutes, with exact evaluation of periodic schedules. Nothing went
below $m+1$ for $K=5$ or $K=7$, in my searches or in the referee's independent ones. For
$K=5$:
- two alternations give exactly $3+|1-\varphi|$, so they reach $m+1$ only in the mirrored
  phase;
- a tight family with bounces also exists: $X,R(h),Y,L(1-h),X,Y$ against its half-period
  shift.

**Confidence.** About 88 % for Theorem O and its corollary, which is the referee's figure; the
proof is new, continuous-time, and has been refereed once. About 93 % for Theorem E.

**Literature.** No published improvement of the bounds for even $f$ (confidence about 85 %).

## 1. The model

The model is the paper's (Czyzowicz, Gąsieniec, Kosowski, Kranakis, Krizanc, Taleb, Algorithmica 79
(2017)), as in §1 of the parent report:
- $k$ robots of speed at most 1 patrol $[0,1]$, and the strategy is fixed in advance;
- at most $f$ robots are *unreliable*: they move as planned, but their visits do not count;
- the idle time is the longest time any point waits for a visit by a reliable robot, against
  an adversary that knows the strategy;
- equivalently, $\Lambda(P)\le\mu$ if and only if, for every $\mu'>\mu$, every point has
  $f+1$ **distinct** visitors in every closed window of length $\mu'$.

Fix an even $f=2m$ with $m\ge1$, and $k=2f+4$. So $r=k-2f-2=2$ robots fit in the middle, and
$K=f+1=2m+1$ visitors are needed.

**Conjectured optimum.** Theorem 1 of the paper gives
$$\Lambda^f_{2f+4}\ \le\ \frac{2(f/2+1)}{(2f+4)-f}=\frac{f+2}{f+4}=\frac{m+1}{m+2}.$$
The conjecture is that this is optimal:
- $f=2$: $2/3$, proved in the r2 report;
- $f=4$: $3/4$ (the paper's lower bound is $5/7$);
- $f=6$: $4/5$ (lower bound $7/9$);
- $f=8$: $5/6$ (lower bound $9/11$).

`zz.py` of the parent report evaluates Theorem 1's strategy exactly. It gives
$0.666667, 0.75, 0.8, 0.833333$ for $(k,f)=(8,2),(12,4),(16,6),(20,8)$. Inside the middle
interval this strategy is the **mirrored alternation**: the two token paths of Lemma T are a
back-to-back alternation $X,Y,X,\dots$ and its mirror image. This is shown in §4.1.

**The middle lemma for $r=2$.** By Lemma T and the parent's reduction, it suffices to prove
the following, in the scaled form.

Let $V_1,V_2:[T_0,\infty)\to[0,1]$ be 1-Lipschitz. A *segment* of $V_i$ is the closure of a
component of $\{t:V_i(t)\in(0,1)\}$. Suppose every $b$ in $[\delta',1-\delta']$ is visited by
$K=2m+1$ distinct segments in every closed window of length $\mu$. Then $\mu\ge m+1$.

Scaling gives $\mu_s=\mu/(1-\mu)$, and $\mu_s\ge m+1\iff\mu\ge\frac{m+1}{m+2}$.

**The truncation level (G1′).** The truncation fix of Lemma T keeps only the components that
reach distance $\delta'$ from their entry side. It works for **every** $\delta'\in(0,1/2)$ in
scaled units:
- crossings are deep;
- every component visiting $[\delta',1-\delta']$ is deep;
- deep components last at least $2\delta'$;
- a change of side needs a crossing.

The construction never uses $K$. The r2 report states the range $(0,1-\mu/2)$, which comes
from Theorem D's needs and is empty for scaled $\mu\ge2$, so it does not apply here.
Theorem O fixes $\mu$ first and then takes $\delta'<\varepsilon/4$.

Terms used below:
- crossings are $X$ (left to right) and $Y$ (right to left);
- a left (right) bounce of depth $h$ enters and leaves on the left (right) and reaches depth $h$;
- for a segment $S$ and a point $y$, $f_y(S)$ and $l_y(S)$ are its first and last visits of $y$.

## 2. The literature

| paper | model | result | answers the question? |
|---|---|---|---|
| Czyzowicz et al., ISAAC 2015; Algorithmica 79 (2017) 925–940 | as in §1 | $\frac{f+1}{k-f-1}\le\Lambda\le\frac{f+2}{k-f}$ for even $f<k/2-1$; optimal for odd $f$ | source of the question; even $f$ is stated open |
| N. Taleb, PhD thesis, Carleton 2016 (doi 10.22215/etd/2016-11649) | same | Chapter 3 repeats the paper | no; still open there |
| Czyzowicz, Georgiou, Kranakis, "Patrolling", LNCS 11340 (2019) | survey | cites the result | no new result (full text not read) |
| Klaška, Kučera et al., IJCAI 2023 | stochastic strategies on graphs, failures stop agents, expected times | synthesis | no: a different model |
| Kawamura & Soejima, ICALP 2019; Czyzowicz et al. SOFSEM 2018, SIROCCO 2019, ICDCN 2020 / TCS 2022 | no faults (speeds, priorities) | optimal idle times for those variants | no faults |
| The other forward citations (search and evacuation with faulty or Byzantine robots, gathering, delivery with a faulty drone (CCCG 2024), learning-based patrolling (arXiv 2212.08230), …) | — | — | no: they cite the paper only for the fault model |

**Forward-citation counts** (fetched 22 October 2026):
- Semantic Scholar: one merged record, 32 citations;
- OpenAlex: 26 citing records (journal) and 18 (ISAAC), about 35 distinct works after
  removing duplicates.

arXiv full-text searches and extended web searches for "fault-tolerant / unreliable /
Byzantine patrolling" over 2017–2026 found no further theory paper on this problem.

**Verdict.** No published work improves either bound for even $f$, and none treats $k=2f+4$.
Confidence about 85 %. The token reformulation, Theorem D and the results below are, as far as
we know, new.

**Not accessed:**
- Google Scholar's "cited by" list;
- the full text of the 2019 survey chapter;
- Crossref's cited-by data;
- theses indexed only on ProQuest.

## 3. Method

1. Write an exact evaluator for the relaxation, that is, for two periodic virtual robots with
   $K$ distinct segments per window (`vev.c`, `vev.py`). Search it for schedules below $m+1$
   when $K=5,7$ (`search.py`, `families.py`).
2. Replace Theorem D's "at most 2 visitors per robot per window", which holds only for $K=3$,
   by a **parity count of turns at one point** (Theorem E). That count works for every odd $K$.
3. Generalise Theorem D's reach descent, for odd $m$, with three new ingredients:
   - a cost formula for turn words, in which every bounce through a level pays the same
     surcharge $2D-1$;
   - a rigid anchored window, which uses that $(2s-1)+2s=K$;
   - a reach with margin $\varepsilon/2$, capped below $1/2$ by a rigidity lemma at level
     $1/2$.

   A higher-effort subagent found this (Theorem O), and I re-derived every step.

## 4. Results

### 4.1 Theorem 1 inside the middle

In Theorem 1's strategy for $k=2f+4$:
- $c=f/2=m$ robots tour each end interval;
- the remaining $k-2c=f+4=2m+4$ robots are equally spaced on the tour of $[0,1]$, which has
  period 2, with a time spacing of $2/(2m+4)=1/(m+2)=D$, where $D$ is the length of the middle
  interval $M=[\mu/2,1-\mu/2]$ at $\mu=\frac{m+1}{m+2}$.

Rightward robots enter $M$ at tour position $(1-D)/2$, and leftward robots at $(3-D)/2$. The
difference is $1=(m+2)D$, a multiple of the spacing. So a rightward and a leftward crossing of
$M$ start at the same moment, every $D$ time units, and each lasts exactly $D$. The tokens of
Lemma T are then $V_1=X,Y,X,\dots$, back to back, and $V_2=1-V_1$: the mirrored alternation.

At a point $y\le1/2$ (scaled), the visits of $y$ form the pairs $j\pm y$, $j\in\mathbb Z$,
and each pair comes from one robot. The window that starts just after $j+y$ needs the pairs
$j+1,\dots,j+m$ and the first point of the next pair. The window that starts just after $j-y$
needs $j+y$, then $m$ pairs. So
$$\mu_y=\max(m+1-2y,\ m+2y)\qquad(0<y\le 1/2),$$
which is checked to $10^{-15}$ by `families.py` for $K=3,5,7$. The value $m+1$ is approached
only at the ends ($y\to0$) and at the centre ($y=1/2$).

### 4.2 Theorem E (parity count of turns at one point)

**Theorem E.** Let $K=2m+1$ with $m\ge2$, and let $\mu$ satisfy the hypothesis of the middle
lemma. Suppose there are $y\in(0,1)$ and $T$ such that every segment that starts after $T$ and
visits $y$ is a crossing. Then
$$\mu\ \ge\ m+1-2\min(y,1-y).$$

The bound is sharp **pointwise**, for each $y\le1/4$, by §4.1. That is, it is sharp when
hypothesis (H3') is imposed at the single level $y$. Under the full hypothesis it is not sharp
for odd $m$, where Theorem O gives $m+1$. The mirrored alternation has $\max_b\mu_b=m+1$.

*Proof.* We prove $\mu\ge m+1-2y$. The bound $m+1-2(1-y)$ follows by the mirror argument,
exchanging $0\leftrightarrow1$.

1. **A priori bound.** In a window of length $\mu$, the two paths travel at most $2\mu$. By the
   area formula, this is at least $\int_{\delta'}^{1-\delta'}(\text{visits of }b)\,db\ge K(1-2\delta')$. So
   $\mu\ge (m+\tfrac12)(1-2\delta')>2$ for $m\ge2$ and $\delta'$ small.

2. **Structure at $y$.** Work after time $T$, and fix a robot.
   - Its $y$-visiting segments are crossings $c_1,c_2,\dots$ (finitely or infinitely many).
     Each $c_j$ has a "hover" interval $[f_y(c_j),l_y(c_j)]$.
   - Between $l_y(c_j)$ and $f_y(c_{j+1})$ the robot does not visit $y$. So it stays on one
     side of $y$, touches only that end, and does so at least once, because $c_j\ne c_{j+1}$.
   - Hence $c_j$ ends on that side and $c_{j+1}$ starts there: the crossings alternate
     $X,Y,X,\dots$.
   - The gaps alternate between **L-turns** (below $y$, touching 0, duration $\ge2y$) and
     **R-turns** (above $y$, touching 1, duration $\ge2(1-y)$).
   - Each crossing is adjacent to exactly one L-turn: the one before it if it is an $X$, the
     one after it if it is a $Y$.
   - Write an L-turn as $\lambda=[s_\lambda,e_\lambda]$, with $s_\lambda=l_y$ of the $Y$
     before and $e_\lambda=f_y$ of the $X$ after.
   - The robot's late time is tiled, up to the two ends of the horizon, by three kinds of
     interval:
     - *L-zones* $[s_\lambda,\,l_y(X_\lambda))$: the L-turn and the hover of the following
       $X$;
     - R-turns $(l_y(X),\,f_y(Y))$;
     - *Y-hovers* $[f_y(Y),\,l_y(Y))$.

   Bounces that do not visit $y$, wiggles and waits all lie inside these intervals. Every
   L-zone contains its L-turn, so it lasts at least $2y$.

3. **Parity count in one window.** Let $W=(t,t+\mu]$, with $t$ late. By (0b) of the r2
   report, $W$ has at least $2m+1$ distinct $y$-visiting segments. Each of them is a crossing
   whose hover interval meets $W$. Map each crossing to its L-turn. Then:
   - an L-turn with $s_\lambda\in W$ receives at most 2 crossings;
   - an L-turn with $s_\lambda\le t$ receives at most 1. Its $Y$ ended by $s_\lambda\le t$,
     so only its $X$ can count, and only if $l_y(X)>t$, that is, if the robot is in this
     L-zone at time $t$. Each robot has at most one such L-turn, because an earlier L-turn's
     $X$ ended before the next L-turn began;
   - an L-turn with $s_\lambda>t+\mu$ receives at most 1. Only its $Y$ can count, and only if
     $f_y(Y)\le t+\mu<l_y(Y)$, that is, if the robot is in a Y-hover at time $t+\mu$.

   Write $n(W)=\#\{\lambda:s_\lambda\in W\}$. Write $B(W)$ for the number of robots in an
   L-zone at time $t$ plus the number of robots in a Y-hover at time $t+\mu$. Then
   $2m+1\le2n(W)+B(W)$. Since $n(W)$ is an integer,
   $$n(W)\ \ge\ m+1-B(W).$$
   This is where parity enters. Without boundary effects, $2m+1$ visitors need $m+1$
   L-turns, not $m+\tfrac12$.

4. **Averaging.** Tile $(t_0,t_0+J\mu]$ by the windows $W_j=(t_0+(j-1)\mu,\,t_0+j\mu]$, and
   take $t_0$ uniform in $[S,S+\mu]$, with $S$ late. Then
   - $\sum_jn(W_j)\le N$, the number of L-turns with $s_\lambda$ in the horizon
     $[S,S+H]$, where $H=(J+1)\mu$;
   - $\mathbb E\sum_jB(W_j)\le Z/\mu$, where $Z$ is the total time (both robots) spent in
     L-zones and Y-hovers during the horizon.

   Some $t_0$ achieves the average. Hence
   $$N\ \ge\ (m+1)J-Z/\mu. \tag{E1}$$

5. **Time.** Per robot, R-turns alternate with L-turns, and each lasts at least $2(1-y)$.
   Every L-zone lasts at least $2y$. So
   $$2H\ \ge\ Z+2(1-y)N-O(1), \tag{E2}$$
   $$Z\ \ge\ 2yN-O(1). \tag{E3}$$
   Together these give $N\le H+O(1)$.

6. **Combining.** Insert (E2) into (E1):
   $$N\Bigl(1-\frac{2(1-y)}{\mu}\Bigr)\ \ge\ (m+1)J-\frac{2H}{\mu}-O(1).$$
   The bracket is positive by step 1, so $N\le H+O(1)$ gives
   $H(\mu+2y)\ge(m+1)J\mu-O(1)$. With $H=(J+1)\mu$ and $J\to\infty$, this gives
   $\mu+2y\ge m+1$. ∎

**Degenerate cases.**
- A robot that eventually stops visiting $y$ needs no special treatment. It contributes
  nothing to $N$ or $Z$, and (E2) only gets stronger.
- Suppose instead that a robot stays forever in one infinite segment, never touching an end
  again. Then it supplies at most one visitor per window at every point. The other robot
  then supplies at least $2m$ visitors everywhere, so by the area formula
  $\mu\ge2m-O(\delta')\ge m+1$.
- Accumulating touches lie inside turns and do not matter.
- The truncated first segment affects only $O(1)$ terms.

**Corollary E1.** Let $H_L$ and $H_R$ be the suprema of the depths of left and right bounces
that start after $T$. If $H_L+H_R<1$ for some $T$, then
$$\mu\ \ge\ m+1-2\min(H_L,H_R).$$
- In particular, $\mu\ge m+1$ holds for every schedule with no late bounces (only crossings,
  wiggles inside crossings, and waits).
- It also holds for every schedule whose late bounces on one side all have depth tending to 0
  while the late depths on the other side are bounded away from 1 (their supremum is
  $<1$).

*Proof.* Every $y\in(H_L,1-H_R)$ satisfies Theorem E's hypothesis. Let $y\downarrow H_L$, or
$y\uparrow1-H_R$. ∎

This is the analogue, for every odd $K$, of Theorem C of the r2 report. For $K=3$ it is
subsumed by Theorem D.

**Remarks.**
- Theorem E cannot be improved to $m+1$ at a fixed point under the pointwise hypothesis: the mirrored alternation has
  $\mu_y=m+1-2y$ for $y\le1/4$. A complete proof must therefore use points near the ends,
  and that is where bounces are cheap.
- Left bounces through $y$ do not weaken the count of step 3. Each one uses two L-turns
  ($\text{visitors}\le2n-\#\text{lb}+\#\text{rb}+B$). But they create L-turns without
  R-turns, so step 5 fails. Right bounces through $y$ weaken step 3 directly.

### 4.3 Theorem O (odd $m$): $\mu\ge m+1$ for every schedule

The proof below is the subagent's write-up (`search/patrolling-faulty/middle_general/sub/notes.md`,
§§2–4), lightly edited. I re-derived every step:
- Lemma 1's identity: the turns cost $2bn_L+2(1-b)n_R=p+(1-2b)(n_R-n_L)$, and the
  surcharges are $-(1-2b)+2(D-b)$ and $(1-2b)+2(D-1+b)$, both equal to $2D-1$.
- The tight case of Lemma 2(a). There $2D-1>1-\varepsilon-2b$ holds strictly, even when
  $1-\varepsilon-2b<0$.
- The parity split in Lemma 2(c).
- The lateness argument of Lemma 4(iii).
- The choice of $\eta',\eta''$ in Step 2: $2(r-\eta'')\ge 2r+4\eta'-\varepsilon$ if and
  only if $2\eta'+\eta''\le\varepsilon/2$.
- Step 3.

I found no gap. Notation: $m=2s-1$, $\mu=2s-\varepsilon$, $\kappa=1-\varepsilon/2$, and a
*turn* is the interval between consecutive $b$-visiting segments of one robot (as in Theorem
E). (0c) and (G2) are the facts of Theorem D quoted in §1 of the notes:
- (0c): a turn of side $\sigma$ lasts at least $2d(b,\sigma)$ plus the duration of the
  bounces inside it;
- (G2): a bounce through $b$ of depth $D$ has hover at least $2(D-d(b,\sigma))$.

#### 4.3.1 Two lemmas on turn words

**Lemma 1 (word cost).** Let S_0, S_1, ..., S_p (p >= 1) be consecutive b-visiting segments
of one robot, let w = w_1 ... w_p in {L, R}^p be the sides of the turns between them, and let
W be the total duration of the robot's bounces in (l(S_0), f(S_p)) that miss b. Then

  f(S_p) - l(S_0) >= p + (1 - 2b) * delta(w) + sum_{inner bounces} (2 D_k - 1) + W
                     + sum_{inner crossings} hover,

where delta(w) = #R-runs - #L-runs of w (so delta in {-1, 0, 1}), and the inner bounces are the
S_k (1 <= k <= p - 1) with w_k = w_{k+1}, each of depth D_k.

*Proof.* Telescoping gives f(S_p) - l(S_0) = sum_k (f(S_k) - l(S_{k-1})) + sum_{k=1}^{p-1}
(l(S_k) - f(S_k)). By (0c) the turns add up to at least 2b n_L + 2(1 - b) n_R + W
= p + (1 - 2b)(n_R - n_L) + W. Now n_R = #R-runs + #RR and n_L = #L-runs + #LL, where #RR
(#LL) counts adjacent equal letters, that is, the inner right (left) bounces through b. So
(1 - 2b)(n_R - n_L) = (1 - 2b) delta(w) + (1 - 2b)(#RR - #LL). By (G2), an inner left bounce
adds -(1 - 2b) + 2(D - b) = 2D - 1, and an inner right bounce adds
(1 - 2b) + 2(D - 1 + b) = 2D - 1. ∎

So, relative to an alternating word, **every bounce through b carries the same surcharge
2D - 1, on either side.** For b <= 1/2, a right bounce through b has D >= 1 - b, so its
surcharge is >= 1 - 2b >= 0. A left bounce through b of depth D can have a negative surcharge
only if D < 1/2.

**Harmful bounces and reach.** For b <= 1/2, call a left bounce **harmful at b** if it visits b
and its reach is >= b, where

  reach(D) := D            if D < 1/2,
  reach(D) := max(0, kappa - D)   if D >= 1/2.

A left bounce visiting b with reach < b therefore has D >= 1/2 and D > kappa - b, so its
surcharge 2D - 1 is >= max(0, 1 - eps - 2b). For b >= 1/2 the mirror definition applies to
right bounces. Note that reach(D) <= 1/2, with values near 1/2 only for D slightly below 1/2.

A window (t, t + mu] at level b <= 1/2 is **free** if no harmful left bounce visits b during
[t, t + mu].

**Lemma 2 (rigid window, odd m).** Let b in (0, 1/2], and let S_0 be a b-visiting segment of
robot A that exits on the right (an X, or a right bounce through b), with t := l(S_0) late. Let
B be the other robot. Suppose the window (t, t + mu] is free. Then:

- (a) B has at most 2s visitors in the window. In fact this holds for every robot in every free
  window, anchored or not.
- (b) A has exactly 2s - 1 visitors S_1, ..., S_{2s-1}, and B has exactly 2s.
- (c) Let W_A be the total duration of A's bounces in (t, f(S_{2s-1})) that miss b, plus the
  hovers of A's inner crossings. Then either
  - (I) 2s - 2b + W_A <= mu, that is, W_A <= 2b - eps; or
  - (II) some inner S_k is a left bounce lambda through b with 2s - 2 + 2 D_lambda + W_A <= mu,
    that is, W_A <= 2(kappa - D_lambda). Here D_lambda >= 1/2 and D_lambda > kappa - b.
- In both cases **W_A < 2b**.

*Proof.*
- (a) Let the robot's visitors be S'_1, ..., S'_q with q >= 2. Then l(S'_1) > t and
  f(S'_q) <= t + mu, so f(S'_q) - l(S'_1) < mu. Apply Lemma 1 to S'_1, ..., S'_q, a word of
  q - 1 letters. All inner bounces are visitors in the window, so (free) their surcharges are
  >= 0, and left ones are >= 1 - eps - 2b.
  - If q - 1 >= 2s and delta >= 0, the cost is >= 2s > mu.
  - If q - 1 = 2s and delta = -1: n_R - n_L is even, so #RR - #LL is odd, and there is at least
    one inner bounce through b. Its surcharge is >= 1 - 2b if it is a right bounce, and
    >= 1 - eps - 2b if it is a left bounce. So the cost is >= 2s - (1 - 2b) + (1 - eps - 2b)
    = mu, which is not < mu.
  - If q - 1 >= 2s + 1, the cost is >= 2s + 1 - (1 - 2b) >= 2s > mu.
  - Hence q <= 2s.
- (b) A's visitors S_1, ..., S_p satisfy f(S_p) <= t + mu. Lemma 1 for S_0, ..., S_p uses a
  word starting with R, so delta in {0, 1}, and all surcharges are >= 0. So
  p <= f(S_p) - t <= mu < 2s, and p <= 2s - 1. Since the window has >= 4s - 1 visitors and B
  has <= 2s by (a), equality holds.
- (c) For p = 2s - 1 we have n_R + n_L odd, so e := delta(w) in {0, 1} satisfies
  e + #RR - #LL odd.
  - If #LL = 0, then e + #RR >= 1, and (1 - 2b) e + sum_RR (2D - 1) >= 1 - 2b. Lemma 1 gives
    cost >= 2s - 2b + W_A, which is (I).
  - If #LL >= 1, keep one LL surcharge 2 D_lambda - 1 and drop the others (all >= 0). This
    gives (II). Free and visiting b give D_lambda >= 1/2 and kappa - D_lambda < b. So
    W_A <= 2(kappa - D_lambda) < 2b. ∎

**Lemma 3 (level 1/2, odd m).** At b = 1/2 every turn costs >= 1 and every surcharge is >= 0
(D >= 1/2 for bounces through 1/2), whatever the schedule. Hence, for every late segment S_0
of A visiting 1/2, with t = l(S_0):
- A has exactly 2s - 1 visitors in (t, t + mu], and the other robot has exactly 2s;
- the excess of A's span over 2s - 1 is <= mu - (2s - 1) = 1 - eps. This excess is the sum
  of the surcharges 2D - 1 of the inner bounces through 1/2 (their minimal hovers), the
  durations of A's bounces of depth < 1/2 in (t, f(S_{2s-1})), and the hovers of the inner
  crossings.

Consequences (late):
- (i) each robot visits 1/2 in every window, so a robot's turns at level 1/2 are shorter than
  mu;
- (ii) every bounce of depth D < 1/2 lies in the first turn tau_0 of some such span, so
  2D <= 1 - eps;
- hence **every late reach is <= (1 - eps)/2**: shallow bounces have D <= (1 - eps)/2, and deep
  ones have kappa - D <= kappa - 1/2 = (1 - eps)/2.

*Proof.* The proof is that of Lemma 2 with (1 - 2b) = 0. For (ii): the bounce lies between two
consecutive 1/2-visitors of its robot (by (i)), so it lies in tau_0 of the span anchored at the
earlier one. ∎

#### 4.3.2 One descent step (odd m)

For late T let
- r_L(T) := sup { reach(D) : D the depth of a left bounce ending after T } (0 if there is none);
- r_R(T) := the same for right bounces, with the mirror reach.

Both are non-increasing in T. By Lemma 3 they are <= (1 - eps)/2 < 1/2 for late T.

**Lemma 4 (descent step).** Let beta := max(r_L(T), delta') and b in (beta, 1/2]. Then:
- (i) every window (t, t + mu] at level b with t >= T is free;
- (ii) each robot visits b in every window (T', T' + mu] with T' >= T;
- (iii) every right bounce rho ending after T + mu has depth < b or depth >= 1 - b.

Consequently, every right bounce ending after T + mu has min(D, 1 - D) <= beta. So:
- a shallow right bounce (D < 1/2) has reach <= beta;
- a deep right bounce (D >= 1/2) has reach <= max(0, beta - eps/2);
- r_R(T + mu) <= beta.

Mirror statement, using Y-anchored windows at levels b' in [1/2, 1 - max(r_R(T), delta')):
every left bounce ending after T + mu has min(D, 1 - D) <= max(r_R(T), delta'). In particular
a deep left bounce has reach <= max(0, max(r_R(T), delta') - eps/2).

*Proof.*
- (i) A left bounce visiting b during [t, t + mu] ends after T, so its reach is <= r_L(T) < b.
- (ii) By (i) and Lemma 2(a), each robot has <= 2s visitors in such a window. The total is
  >= 4s - 1, so each robot has >= 2s - 1 >= 1.
- (iii) Let rho, of robot A, have depth D < 1 - b, so rho misses b and A stays above b during
  rho. **Existence of S_0 (N1).**
  - If start(rho) <= T, then rho covers (T, T + mu], because it ends after T + mu and misses
    b. That contradicts (ii).
  - Otherwise the visit of b in (T, T + mu] that (ii) gives lies before start(rho).
  - A also visits b after rho, by (ii) applied to a window after rho.

  Let S_0 be A's last b-visitor before rho. After
  l(S_0) the robot A is above b until it touches 1, so S_0 exits right, and rho lies in the
  turn tau_0 = (l(S_0), f(S_1)).
  - If l(S_0) < T, then (T, T + mu] lies inside tau_0, because f(S_1) > end(rho) > T + mu.
    That contradicts (ii). So t := l(S_0) >= T.
  - So the window (t, t + mu] is free, and Lemma 2(c) gives 2D <= W_A < 2b. Hence D < b.
- For the consequence: if min(D, 1 - D) > beta, pick b in (beta, min(D, 1 - D)). Then
  b <= D < 1 - b, which contradicts (iii). ∎

#### 4.3.3 The proof of Theorem O

**Theorem O.** Let m = 2s - 1 be odd. In the token model (two 1-Lipschitz virtual robots,
(H3') with K = 2m + 1), mu >= m + 1.

*Proof.* For m = 1 this is Theorem D; the argument below also works there, given Theorem D's
Step 1 for the existence of late touches of 1. So let s >= 2. Suppose mu = 2s - eps with
eps > 0. Choose the truncation level delta' < eps/4 (Lemma T allows any delta'), and put
kappa = 1 - eps/2.

**Step 0 (degenerate cases).**
- (a) A robot that is eventually parked inside (0,1) has at most 1 visitor per window. At
  level 1/2 the other robot has at most 2s (Lemma 3). Since 2s + 1 < 4s - 1, this is a
  contradiction.
- (b) Some robot touches 1 at arbitrarily late times. Otherwise all late segments are left
  bounces. Since s >= 2, every late 1/2-visitor is an inner visitor of the span anchored at the
  1/2-visitor before it, so by Lemma 3 its hover 2(D - 1/2) is <= 1 - eps, that is,
  D <= kappa. Then no late segment visits (kappa, 1 - delta'), and this interval is non-empty
  since delta' < eps/2. Contradiction.
- Hence, at every free level b <= 1/2 used below, there are right-exiting b-visitors at
  arbitrarily late times. Take the last b-visit before a late touch of 1; it exists by
  Lemma 4(ii). After it the robot stays above b until the touch, so its segment ends at 1.

**Step 1 (limits).** Let rho_L := lim r_L(T) and rho_R := lim r_R(T). By Lemma 4 and its
mirror, rho_R <= max(rho_L, delta') and rho_L <= max(rho_R, delta'). By Lemma 3, both are
<= (1 - eps)/2.

**Step 2 (case max(rho_L, rho_R) >= eps/4; tie-breaker).**
- Since delta' < eps/4, Step 1 gives rho_L = rho_R =: r, with eps/4 <= r <= (1 - eps)/2.
- Choose eta', eta'' > 0 with 2 eta' + eta'' < eps/2 and eta'' < r. Choose T with
  r_L(T), r_R(T) <= r + eta'. Put b := r + 2 eta' (< 1/2).
- **Near-extremal right bounces are shallow.** Since r_R(T'') >= r for every T'', there are
  right bounces rho ending arbitrarily late with reach(rho) > r - eta''.
  - By Lemma 4, a deep one would have reach <= max(0, r + eta' - eps/2) < r - eta''.
  - So rho is shallow, with r - eta'' < D_rho <= r + eta' < b. In particular rho misses b.
- Take such rho ending after T + 2 mu. As in Lemma 4(iii), rho lies in tau_0 of a free window
  anchored at a right-exiting b-visitor S_0 of its robot A, with t = l(S_0) >= T + mu (use
  Lemma 4(ii) with T + mu in place of T).
- Lemma 2(c) gives one of two cases.
  - (I) W_A <= 2b - eps = 2r + 4 eta' - eps.
  - (II) W_A <= 2(kappa - D_lambda), where lambda is a deep left bounce in A's span, so it ends
    after T + mu. By the mirror part of Lemma 4, kappa - D_lambda <= reach(lambda)
    <= max(0, r + eta' - eps/2).
  - Either way W_A <= max(0, 2r + 4 eta' - eps).
- But W_A >= 2 D_rho > 2(r - eta''). By the choice of eta', eta'' (and r - eta'' > 0) this is
  a contradiction.

**Step 3 (case max(rho_L, rho_R) < eps/4).**
- Choose T with r_L(T), r_R(T) < eps/4, and a level b in (max(r_L(T), delta'), min(eps/2, 1/2)) (N2).
- By Step 0(b) take a late right-exiting b-visitor S_0 with t = l(S_0) >= T + mu. Its window
  is free (Lemma 4(i)).
- Case (I) of Lemma 2(c) needs W_A <= 2b - eps < 0, which is impossible.
- Case (II) gives a left bounce lambda in A's span, ending after T + mu, with D_lambda >= 1/2
  and D_lambda <= kappa (because W_A >= 0). So min(D_lambda, 1 - D_lambda) >= min(1/2, eps/2)
  = eps/2 (case (II) forces eps <= 1).
- The mirror part of Lemma 4 requires min(D_lambda, 1 - D_lambda) <= max(r_R(T), delta')
  < eps/4. Contradiction.

Every case is contradictory, so mu >= 2s = m + 1. ∎

**Corollary.** For every even f with f ≡ 2 (mod 4) (that is, K = f + 1 = 2m + 1 with m odd)
and k = 2f + 4, the optimal fault-tolerant idle time of a segment is (f + 2)/(f + 4): the
upper bound of Czyzowicz et al., Theorem 1, is optimal. This needs Lemma T (with any
truncation delta') and the parent reduction. The scaled mu >= m + 1 = (f + 2)/2 for every mu
above the idle time gives mu_orig/(1 - mu_orig) >= (f + 2)/2, that is,
mu_orig >= (f + 2)/(f + 4).

#### Remarks on the proof

- **Where oddness enters.** Only in Lemma 2(b) and Lemma 3: the per-robot maxima 2s - 1
  (anchored) and 2s (free) add up exactly to K = 4s - 1. So the window is rigid, the anchored
  robot has an odd number 2s - 1 of turns starting with R, and the word must contain one turn
  "too many" on the right. That turn costs 1 - 2b more than an alternating pair, unless a
  bounce provides the parity flip, and a bounce costs its surcharge.
- **Why the reach needs the margin eps/2.** A left bounce through b of depth D gives robot B
  an extra visitor only if 2s - 2 + 2b + 2D < mu, that is, D < kappa - b. That is exactly
  "reach >= b". For m = 1, kappa - D = mu/2 - D is Theorem D's reach. Without the margin
  (reach min(D, 1 - D)) the descent stalls at deep bounces of depth exactly 1 - r.
- **Lemma 3 is essential.** It caps all reaches at (1 - eps)/2, so the descent always has a
  non-empty range of levels (r_L, 1/2]. Without it, shallow bounces of depth -> 1/2 would have
  reach -> 1/2.
- **Waits, wiggles, hovers, accumulating touches.** Only first and last visits, (0c), (G2) and
  Lipschitz travel times are used. Every non-minimal behaviour enters as non-negative waste.
  Truncation (G1): every level used lies in [delta', 1 - delta'] because delta' < eps/4.

### 4.4 Even $m$ ($f\equiv0\pmod4$): what survives

Write $m=2s$ and $\mu=2s+1-\varepsilon$. From the notes, §6, re-derived by me:
- **Lemma 3′.** Level $1/2$ is still rigid, since $2s+(2s+1)=K$. Anchored spans have waste
  at most $1-\varepsilon$, so late bounces of depth $<1/2$ have depth at most
  $(1-\varepsilon)/2$.
- **Separation lemma.** Let $b<1/2$. Let robot $A$ exit right at $a$, and let $B$'s last
  visitor before $a$ exit right at $c_0$. Suppose no left bounce visits $b$ during
  $[c_0,a+\mu]$. Then $a-c_0\ge1-2b+\varepsilon+W_B(c_0)$.
  Here, and in the chain corollary, the **waste** $W$ of a span is its *total excess* over the
  turn minima $2d(b,\cdot)$. It includes waits, as well as bounces missing $b$ and inner
  hovers (P1). Lemma 1 and the separation lemma hold verbatim with this $W$. With the narrower
  definition, the identity $a-a_*=2+(\text{waste})$ used in the chain corollary would be only
  an inequality.
- **Chain corollary.** In the configuration "$A$ crosses $Y,X$ between two right exits, and
  each robot is up at the other's exit", the combined waste is at most $4b-2\varepsilon$.
  So this configuration is impossible at levels $b<\varepsilon/2$.

**Why Lemma 2 fails.** An $X$-anchored robot has at most $2s$ visitors, but its word has even
length and can be balanced. The other robot can then supply $2s+2$ visitors. The two maxima
add up to $K+1$, so the window has one unit of slack.

**Why the descent stalls.** The descent step weakens from "depth $<b$" to
"depth $\le2b-\varepsilon$", which excludes only reaches below $\varepsilon$. This matches an
exact first-order balance. In the family $V_1=X,Y,L(D)$, $V_2=1-V_1$, the value at level
$b=D^+$ is exactly $3$ for $K=5$ (`sub/fam1b.py`), but other levels push the whole family
above 3 (`sub/fam1.py`: minimum $3.051$).

A proof for even $m$ must therefore be sharp, with no slack from averaging. It must use the
interaction of both robots' bounces. The notes outline a route: exhaust the up/down
configurations at each exit, then combine them with a global count. It is not done.

## 5. Computer checks

These are in `search/patrolling-faulty/middle_general/` (and `sub/`, the subagent's scripts),
on one core: about 7.5 CPU-minutes for mine and 1.8 for the subagent's.

`vev.c` and `vev.py` form an exact evaluator of the relaxation. It handles two periodic
1-Lipschitz virtual robots with waits and any waypoints:
- every segment (between touches of $\{0,1\}$) in every period is a distinct visitor;
- $\mu_b$ is the maximum, over visit times $v$, of the time from $v$ to the $K$-th distinct
  segment visiting $b$ strictly after $v$;
- the maximum over $b$ is taken on a grid, the turning heights $\pm10^{-9}$, $10^{-6}$,
  $1-10^{-6}$ and $1/2$.

Sanity checks:
- it reproduces the r2 values for $K=3$: the mirrored alternation gives 2, one alternation
  alone gives 4, and $X,R(h),Y,L(1-h)$ against its half-period shift gives 2;
- it reproduces the per-point profile $\max(m+1-2y,m+2y)$ exactly.

| run | what | result |
|---|---|---|
| `families.py` (1) | two back-to-back alternations, lane 2 shifted by $\varphi\in[0,2]$ | $K=3$ and $K=7$: $m+1$ at **every** phase. $K=5$: exactly $3+\lvert1-\varphi\rvert$, so $m+1=3$ **only** at $\varphi=1$ (the mirror), and **4** at $\varphi=0$ (C1) |
| `families.py` (3) | $X,R(h),Y,L(g)$ against a shifted copy or the mirror; $h,g\in\{0.1,\dots,0.9\}$, 25 phases | $K=3$: min 2 (tight, as in r2). $K=5$: min **3.2**. $K=7$: min **4.608**. This family alone does not reach $m+1$ for $K\ge5$, but another bounce family does (see below) |
| `search.py 5 1 120`, `search.py 5 2 150` | random lanes (2–9 waypoints, waits, phase), local search, re-evaluated with 2,000 points | 858 patterns, min **3.000002** (target 3) |
| `search.py 7 3 120` | the same for $K=7$ | 351 patterns, min **4.000000** (target 4) |

The subagent's checks (`sub/`):
- `check_lemma1.py`: Lemma 1 on 12,000 random (path, level) pairs, with no violation and
  equality attained;
- `fam1.py`: the family $X,Y,L(D)$ against its mirror, with minimum $3.051$ ($K=5$) and
  $4.060$ ($K=7$);
- `famsearch.py` and `famsearch_deep.py`: searches over structured bounce and wait lanes,
  with minimum $3.000$ and $4.000$;
- `wiggle.py`: wiggles inside crossings, with values $3.12$ to $3.60$.

**The referee's independent checks** (`review/rev.c`, `rev.py`; about 8 CPU-minutes). In these
a level with no visit counts as $\infty$.
- Sanity: the mirrored alternation gives $2,3,4$ for $K=3,5,7$.
- `phase_scan.py`: for $K=5$, two alternations give exactly $3+|1-\varphi|$; for $K=7$, 4 at
  every phase.
- `rsearch.py` with two independent random or word-built lanes:
  - $K=7$: min $4.000000$ (164 and 228 patterns);
  - $K=5$: min $3.005$ and $3.021$ (165 and 217 patterns).
- `targeted.py`, deep-bounce and mixed families: $K=7$ min $4.169$, $K=5$ min $3.000$.
- `famB.py`: **$V_1=X,R(h),Y,L(1-h),X,Y$ against its half-period shift gives exactly
  $3.000=m+1$ for $K=5$**, for every $h$ tested (also at $(h,g)=(0.2,0.8)$).

Nothing went below $m+1$. Two observations:
- For $m$ even, the phase matters. With $m+1$ odd, one alternating robot gives $m$ or $m+2$
  visitors in a window of length $m+1$, so the two robots must interlock.
- **Bounces do occur in tight schedules for $K=5$** (C2). The earlier claim that bounce
  families are strictly worse for $K\ge5$ was inferred from one family, and it is withdrawn.
  A proof for $f=4$ cannot exclude bounces, and it must be sharp on this family too.

## 6. Caveats

- Theorem E has been refereed once (correct, about 93 %). Steps 3–5 are a counting argument over a
  long horizon. The $O(1)$ terms come from the ends of the horizon and from the truncated
  first segment.
- The searches cover only periodic schedules in which both lanes have the same period, with
  at most 9 waypoints per lane. They are evidence, not proof.
- The relaxation (Lemma T) counts distinct *segments*, not distinct robots. A counterexample
  to the relaxed lemma would not refute the conjecture; it would only show that this route
  cannot prove it.
- **Theorem O has been refereed once** (`proof/patrolling-middle-lemma-general-review.md`;
  correct, about 90 %). It was found by a subagent and re-derived by me. It is not
  machine-checked. The delicate points, all of which the referee checked, are:
  - the bookkeeping of Lemma 1;
  - the equality case of Lemma 2(a);
  - the lateness argument in Lemma 4(iii);
  - Step 2's use of the mirror bound;
  - Step 0(b), which needs $s\ge2$.

  The truncation level must be chosen after $\varepsilon$ ($\delta'<\varepsilon/4$). Lemma T
  allows this.
- The corollary for $f\equiv2\pmod4$ also rests on Lemma T and on the parent reduction. Both
  have been refereed.

## 7. What remains open

- **$f\equiv0\pmod4$, $k=2f+4$** (even $m$; first case $f=4$, $k=12$): is
  $\Lambda=\frac{f+2}{f+4}$, that is, does the middle lemma hold for $K=5,9,\dots$? The
  partial results are in §4.4, the numerics support the conjecture, and Theorem E covers
  crossing-only schedules.
- **A referee for Theorem O** and for Theorem E.
- **$r\ge3$** ($k\ge2f+5$). Lemma T generalises to $r$ tokens. Whether the rigid-window
  argument extends to $r$ tokens and odd $m$ was not examined.
- **The regime $f\ge k/2-1$**, as in the parent report.
