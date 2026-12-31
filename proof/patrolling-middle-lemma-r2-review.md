# Referee report: the middle lemma for two robots in the middle (k = 2f + 4)

Report refereed: `proof/patrolling-middle-lemma-r2.md` (Lemma T, Theorem D, Corollary
$\Lambda^2_8=2/3$). It builds on the parent report `proof/patrolling-faulty-even-f.md` and its
review. My scripts are in `search/patrolling-faulty/middle_r2/review/`. They were written from
scratch and do not import the author's code. The report itself was not edited.

## Verdicts

| claim | verdict |
|---|---|
| Model, fault type, idle time (§1, via the parent) | **Correct.** It matches the paper and the survey's statement (see §1 below). |
| Hypotheses (H1)–(H3) are what the parent's reduction delivers | **Yes, exactly** (§2 below). |
| Lemma T (two virtual robots) | **True. The proof has a gap** for schedules whose excursions accumulate (G1). There is a short fix, given below, and Theorem D survives it unchanged. |
| Lemmas R, B, Theorem C | Correct. They are not needed for the corollary. |
| Theorem D, Steps 0–5 | **Correct.** I re-derived every step. One sentence is missing in (0d) (G2). |
| The infinite descent (Step 5) | **Correct.** The touches are forced by Step 1. Each step loses exactly $\delta=1-\mu/2$, so two steps lose $2\delta$. |
| Corollary $\Lambda^2_8=2/3$ | **Proved**, once G1 is fixed. |
| Computer checks (§5) | Consistent with mine. My independent search found nothing below 2. |

Confidence that the corollary $\Lambda^2_8 = 2/3$ is correct: about 93 %. The remaining doubt
is ordinary doubt about a new continuous-time proof that has been refereed only once.

## 1. Model, fault type, idle time

- **The paper** (Czyzowicz et al., Algorithmica 2017, §1.1; local PDF checked). Faulty robots
  "fail to report their monitoring activities". The adversary knows the strategy and chooses
  $F$ with $|F|\le f$, a point $p$ and a time $t$. The idle time is the supremum of the lengths
  of intervals in which no reliable robot visits $p$. So a faulty robot moves as planned and
  only its visits are ignored. It is **neither a crash nor a Byzantine fault**.
- **The survey.** `problems/patrolling.json`, variant `graph-faulty`, has the same statement
  and notes ("Faulty here means a robot whose visits do not count"). Its facet tag
  `"faults": "crash"` is only a loose classification.
  - This matters, because under real crashes a stopped robot would visit its point forever.
  - The report and its parent use the paper's model, which is the right one.
  - Open question 2 of that variant ("optimal fault-tolerant patrolling of a segment … for
    even $f$") is the question this report addresses, for $(k,f)=(8,2)$.
- **The equivalence** "$\Lambda(P)\le\mu$ iff every closed window of length $\mu'>\mu$ has
  $f+1$ distinct visitors at every point" was checked in the parent review. It is used
  correctly here.

## 2. Do the hypotheses match the reduction?

Take $\Lambda(P)<\mu<1$ and pick $\mu'\in(\Lambda(P),\mu)$.

- **Each side region holds $f+1$ robots.** The $f+1$ visitors of the point 0 in
  $[t_0-\mu'/2,\,t_0+\mu'/2]$ lie in $[0,\mu'/2]\subset[0,\mu/2)$ at time $t_0$. So
  $[0,\mu/2)$ holds at least $f+1$ robots, and by symmetry so does $(1-\mu/2,1]$. This is
  (H2), with "strictly left / right of $M$" as Lemma T uses it.
- **(H1).** The closed $M=[\mu/2,1-\mu/2]$ therefore holds at most $8-6=2$ robots.
- **(H3).** Windows of length $\mu>\Lambda$ have 3 distinct visitors at every point.
- **Scaling.** Scale $M$ to $[0,1]$. Time and length scale by the same factor
  $1/D=1/(1-\mu)$, so the paths stay 1-Lipschitz and the scaled window is $\mu_s=\mu/(1-\mu)$.
  We have $\mu_s\ge2\iff\mu\ge2/3$.
- **Conclusion.** If $\Lambda<2/3$, then for $\mu\in(\Lambda,2/3)$ we get $\mu_s<2$, which
  contradicts Theorem D.
- **The upper bound.** Theorem 1 gives
  $2(\lfloor f/2\rfloor+1)/(k-2\lceil f/2\rceil)=4/6$. ✔

Lemma T uses only $L,R\ge f+1$ and occupancy at most 2 of the **closed** $M$. Closedness
matters in G1 below. The upper limit $f+1+r$ of the parent's side-count hypothesis is not
needed.

## 3. Lemma T

**What is right.**
- The counting identity is $l+\rho+\mathrm{occ}=2$, with $l,\rho\ge0$.
- When an excursion begins at an isolated entry time $s$, the robot lies in the relatively
  open set $[0,\mu/2)$ on some $(s-\varepsilon,s)$. Every robot in $L(s)$ was in $L$ just
  before $s$. So $L(s^-)\ge L(s)+(\text{number of left entries at }s)\ge f+1+(\text{that
  number})$, and enough free left tokens exist.
- **Simultaneous events.** Take a left exit by robot $A$ and a left entry by robot $B$ at the
  same instant. Both are at the boundary point, so whichever token $B$ takes, the paths stay
  continuous.
- The bad case is impossible. If $A$ and $C$ hold both tokens and $B$ enters at $s$, then
  $A$, $B$ and $C$ all lie in the closed $M$ at $s$. That violates (H1). This is exactly why
  the closed $M$ is needed.
- **Distinctness.** A token's segments are exactly the interior components of its robots'
  excursions. So "distinct robots give distinct segments" is immediate.

**G1 (gap: accumulating excursions).** The proof is event-driven: "just before $s$", "returns
its token", processing events in order. A 1-Lipschitz robot can touch $\partial M$ at times
that accumulate. Two examples:
- shallow dips into $M$ at times $s-1/n$, followed by an excursion that starts at $s$;
- touches at times $e+1/n$ right after an exit.

Then $l(s^-)$ need not exist, the events are not well ordered, and the construction is not
defined as written. Theorem D itself is careful about accumulation (0a), so Lemma T should be
too.

*Fix (truncation).* Fix $\delta'\in(0,\,1-\mu_s/2)$.
- Call an interior component of a robot's stay in $M$ **deep** if it reaches distance at
  least $\delta'$ from the side it entered from. Crossings are always deep.
- Pretend that each robot is in $M$ exactly during the closures of its deep components, and
  otherwise on the side it last left. That side is constant between deep components, because
  changing side needs a crossing.
- The pretend counts satisfy $L'\ge L\ge f+1$, $R'\ge R\ge f+1$ and $\mathrm{occ}'\le
  \mathrm{occ}\le2$.
- A deep component lasts at least $2\delta'$, so the events are locally finite, and the
  token construction above is rigorous. One case needs a sentence: a robot that ends one deep
  component and starts the next at the same instant, at the same boundary point, keeps its
  token.
- **What this gives:** two 1-Lipschitz paths $V_1,V_2$ with (H3') for every
  $b\in[\delta',1-\delta']$. Any segment that visits such a $b$ is deep.

*Theorem D needs only that much.*
- Step 1: take $b\in(\mu/2,1-\delta')$.
- Steps 3–4 are applied to $b\in G(T)$.
- In Step 5:
  - if $a_k<\delta$, pick $b\in(\max(a_k,\delta'),\delta)$, which lies in $G(T_k)$ because
    $1-r_k\ge1-\mu/4>\delta$; Step 4(a) then gives a contradiction;
  - the limit $b\downarrow a_k\ge\delta>\delta'$ stays in the allowed range.
- So Theorem D holds verbatim for the truncated virtual robots, and the corollary follows.

**State this fix in Lemma T** (or give a limit argument). With the fix, Lemma T is correct.

## 4. Theorem D, step by step

**(0a)** Correct. The initial pieces from the starting touch to the first visit of $b$ are
disjoint and each has length at least $\min(b,1-b)$. At most one segment (the one containing
the left end, or the truncated first one) does not start inside the interval.

**(0b)** Correct. The visit times $s_n\in[t+1/n,\,t+\mu+1/n]$ either fall in $(t,t+\mu]$ for
some $n$, or tend to $t+\mu$. In the second case $t+\mu$ is a visit, since visit sets are
closed. A limit of $t$ is harmless, because then $s_n$ itself lies in $(t,t+\mu]$ for large
$n$.

**(0c)** Correct. A visit of $b$ in between would belong to a $b$-visiting segment between $S$
and $S'$, against consecutiveness. The three pieces (travel to the side, the intermediate
bounces, travel back) are disjoint in time.

**(0d)** Correct. The two sides are equal because their gaps would sum to at least $2>\mu$.

**G2 (one sentence missing).** The bound $l_b(S')-f_b(S')\ge2(D-d(b,s))$ needs the time of
maximal depth to lie in $[f_b(S'),l_b(S')]$. It does: before $f_b$ and after $l_b$ the bounce
stays strictly on the $s$-side of $b$, by continuity from the boundary. Add this sentence. The
conclusion $d(b,s)\le\min(D,\mu/2-D)=\rho(S')$ is then right.
- *Your question about "reach".* The summary in §0 ("a bounce can help a robot serve $b$ twice
  in one window only within its reach") is loose. The precise statement is (0d): a robot can
  have **three** consecutive $b$-visiting segments within $\mu$ only if the middle one is a
  bounce with $b$ within its reach. Reword §0 accordingly.
- The reach can be negative when $D>\mu/2$; the $\max\{0,\cdot\}$ in Step 2 handles this.

**Step 1** Correct.
- $S$ cannot be the last segment, because $S'$ follows.
- $S$ ends at a touch of 0 after $t$.
- By (0c) the gap is at least $2b>\mu$, so each robot gives at most one visitor, and there
  are at most $2<3$.
- An infinite segment (a virtual robot parked inside $M$) gives at most one visitor and is
  harmless.

**Step 2** Correct. $\rho_L+\rho_R\le\mu/2<1$, so $G(T)\neq\emptyset$.

**Step 3(a)** Correct.
- Three visitors $W_1,W_2,W_3$ from one robot give $f_b(W_3)-l_b(W_1)<\mu$, because
  $l_b(W_1)>t$ and $f_b(W_3)\le t+\mu$.
- $W_2$ starts after $W_1$ ends, which is after $l_b(W_1)>t\ge T$.

**Step 3(b)** Correct. This was the author's first flagged point.
- $S^+$ starts after $S$ ends, which is at or after $l_b(S)=t\ge T$. So (0d) applies to
  $S,S^+,S^{++}$, with the middle segment starting after $T$.
- The single visitor of $V_i$ must be $S^+$: any later visitor $X$ forces $S^+$ to visit $b$
  in $(t,f_b(X))$.

**Step 4(a)** Correct.
- $u\in(\tau-\mu,\tau)$ exists, because the visit set is closed and $V(\tau)=1\ne b$.
- $u$ is the last visit of its segment, because that segment ends at the first touch after
  $u$, which is at most $\tau$.
- $v=f_b(S^+)$, because there are no visits in $(u,\tau]$.
- Then $2(1-b)\le v-u\le\mu$.

**Step 4(b)** Correct. This was the author's second flagged point: $u\ge T$ holds because
$u>\mathrm{start}(R)-\mu\ge T$.
- $R$ lies inside $(u,v)$, because $R$ misses $b$.
- The robot stays right of $b$ there, so (0c) with $s=$ right gives
  $2(1-b)+2D(R)\le\mu$.
- In the deep case, $\rho\le\mu/2-D\le b-\delta$. ✔

**Step 5** Correct. This was the author's third flagged point.
- Step 1 supplies touches of both ends after every $T_k+\mu$. So, by 4(a), every point of
  $G(T_k)$ lies in $[\delta,1-\delta]$. Since $G(T_k)$ is a non-empty open interval
  $(a_k,1-r_k)$, this gives $a_k,r_k\ge\delta$.
- 4(b) gives $\sup\rho(R)\le a_k-\delta$ over right bounces starting at or after $T_{k+1}$.
  The $\max\{0,\cdot\}$ cannot be active, because $r_{k+1}\ge\delta>0$. If that set of
  bounces were empty, $r_{k+1}$ would be 0, also a contradiction.
- So $a_{k+2}\le a_k-2\delta$, while $a_0\le\mu/4$ and $a_k\ge\delta$. The descent is
  genuine, by a fixed amount.

**Waits, wiggles, zero-length bounces, overlaps.**
- Waits and wiggles: only first and last visits, depths and Lipschitz travel times are used.
- Zero-length touches are not segments.
- Overlapping or coincident $V_1,V_2$ play no role.
- The truncated first segment at $T_0$ is never used as the middle of a triple.
- **Verdict:** none of these is a problem.

**Lemma T with simultaneous events** (the author's fourth flagged point): fine, by the
closed-$M$ argument in §3. The real issue is accumulation (G1), not simultaneity.

## 5. My computations (about 6.5 CPU-minutes, one core)

**`review/vev.py`.** An independent evaluator. Two periodic unit-speed polygonal virtual
robots, with waits.
- A new segment starts at every touch of $\{0,1\}$, and each period's segments are distinct.
- $\mu_b$ is the maximum, over $t=$ the window start and every visit time, of the time until
  3 distinct segments visit $b$ in $(t,t+T]$.
- The maximum over $b$ is taken on a grid, the turning heights $\pm10^{-7}$, and
  $b=10^{-6},\,1-10^{-6}$.
- **No side-pool constraint** is imposed: Theorem D assumes only two 1-Lipschitz paths, so
  this is a strictly larger family than the author's.

Sanity checks:

| schedule | value |
|---|---|
| mirrored alternation | 2 |
| two alternations at phase 0.37 | 2 |
| one alternation alone (the $r=1$, $K=3$ value) | 4 |
| $X,R(h),Y,L(1-h)$ against its half-period shift, $h=0.5,0.6,0.7$ | 2 |

| run | what | result |
|---|---|---|
| `vsearch.py 1 150`, `vsearch.py 2 150` | random lanes (1–7 waypoints, waits, phase), local search; 1,293 patterns | min $1.999998$ (alternation, value $2-2b$ at $b=10^{-6}$), i.e. **2** |
| `vfam.py` (60 s) | $X$, 0–2 right bounces, $Y$, 0–2 left bounces, depths 0.2–0.8, copy or mirror, random phase; 11,980 schedules | min **2** |

An early run printed $1.9992$. This was a grid artefact: the supremum $2-2b$ is approached
only as $b\to0$. It disappeared once near-boundary points were added. Nothing went below 2.

## 6. Other remarks (minor)

1. **§0 wording:** see G2, "twice" → "three times". The confidence of 90 % may be raised once
   G1 is fixed.
2. **Lemma T, statement.** Say that the first segment of each $V_i$ (containing $T_0$) may be
   truncated, and that a segment may be infinite. Both are harmless.
3. **Theorem D, Step 3(a).** "Hence at least 1" uses the 3 visitors from (0b); say so.
4. **Lemma B.** The side $s$ in Lemma R is forced to be "right" because $2b>\mu$. That is
   implicit in "(exiting right)"; one clause would help. It is not used by the corollary.
5. **§1.** Record the scaling $\mu_s=\mu/(1-\mu)$ explicitly next to "claim $\mu\ge2$".
6. **The model.** Add one line that "faulty" means the paper's unreliable robots (visits
   ignored, motion unchanged), not crashes, since the survey's facet tag says "crash".

## 7. Requested corrections

1. **G1:** add the truncation argument to Lemma T (or an equivalent limit argument). Add the
   remark that Theorem D uses (H3') only on $[\delta',1-\delta']$ with $\delta'<1-\mu/2$.
2. **G2:** in (0d), add that the deepest point of $S'$ lies between $f_b(S')$ and $l_b(S')$.
3. Remarks 1–6 of §6.

With these, Theorem D and the corollary $\Lambda^2_8=2/3$ stand. That is, Theorem 1 of
Czyzowicz et al. is optimal for $f=2$, $k=8$.
