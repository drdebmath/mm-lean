# The middle lemma for two robots in the middle (k = 2f + 4)

Parent report: `proof/patrolling-faulty-even-f.md` (Theorems A and B, the reduction to the middle
lemma), refereed in `proof/patrolling-faulty-even-f-review.md`. Code:
`search/patrolling-faulty/middle_r2/`.

**Corrections applied** (from the referee report `proof/patrolling-middle-lemma-r2-review.md`,
which accepts Theorem D and the corollary $\Lambda^2_8=2/3$, confidence about 93 %):
- G1: the proof of Lemma T now handles boundary touches that accumulate in time. It keeps only
  the *deep* stays in $M$ and gives (H3') on $[\delta',1-\delta']$. A remark says that
  Theorem D uses only that range.
- G2: (0d) now says that the deepest point of the middle bounce lies between its first and
  last visits of $b$.
- §0: the "reach" summary is reworded to the exact statement of (0d).
- Lemma T now says that the first segment may be truncated and that a segment may be
  infinite.
- Step 3(a): "hence at least 1" now cites the 3 visitors of (0b).
- §1 now records the scaling $\mu_s=\mu/(1-\mu)$ and the fault type.
- Lemma B has a clause on why the side is forced.
- The referee's independent evaluator results are in §5, and §6–7 are updated.

## 0. Status in one paragraph

**Solved for $f=2$, $k=8$ (refereed): $\Lambda^2_8=2/3$.** For $r=2$ robots in the middle
and $K=f+1=3$, the conjectured middle lemma says $\mu\ge 2D$. **Theorem D proves it**, for
schedules of any kind: bounces of any depth, wiggles, and waits inside $M$. With the reduction
of the parent report, Theorem 1 of Czyzowicz et al. is therefore optimal for $f=2$, $k=8$. This
is the second exact case for even $f$, after $k=2f+3$ (Theorem B of the parent report).

The proof has two steps:
1. **Two virtual robots (Lemma T).** The side-count hypothesis turns the two robots in the
   middle into two *virtual robots*: the two excess robots of the side pools. Each is a
   continuous unit-speed path in $M$.
2. **A reach argument (Theorem D).** One robot can have *three* consecutive segments that visit
   $b$ within time $\mu$ only if the middle one is a bounce and $b$ lies within that bounce's
   *reach* $\min(D,\mu/2-D)$ of its side ($D$ is the depth). The
   points beyond every reach on both sides form a "free zone". In that zone, a touch of one end
   bounds the reach of the bounces on the other end. Iterating the two bounds makes the reaches
   decrease forever, which is impossible.

Two earlier partial results remain valid but are now subsumed by Theorem D:
- Theorem C (crossings only, or shallow bounces on one side);
- Lemma B, a boundary lemma.

Exact search over about 8 CPU-minutes never went below $\mu=2.000$. Theorem D was found by a
higher-effort subagent and re-derived line by line by me. A referee re-derived every step
(`proof/patrolling-middle-lemma-r2-review.md`), found two gaps (G1, G2) that are now closed,
and an independent evaluator of theirs found nothing below 2. Confidence about 93 %.

**Not covered:** odd $K\ge5$ with $r=2$ (that is $f\ge4$, $k=2f+4$), and $r\ge3$.

## 1. The model

The model is that of the parent report, §1 and §4. Fix even $f$ and $k=2f+4$, so $r=k-2f-2=2$,
and take $\mu$ above the idle time. The middle interval $M=[\mu/2,1-\mu/2]$ has length $D$; we
rescale it to $[0,1]$. At all late times:

- (H1) the closed $M$ holds at most 2 robots;
- (H2) the left region $[0,\mu/2)$ holds at least $f+1$ robots, and so does the right region;
- (H3) every $b\in M$ has $K=f+1=2m+1$ distinct visitors in every closed window of length $\mu$.

The **middle lemma for $r=2$** claims $\mu\ge(K+1)/2$ (scaled), that is $\mu\ge m+1$. By the
reduction in the parent report it implies $\Lambda^f_{2f+4}=\frac{f+2}{f+4}$. The case
attacked here is $m=1$ ($f=2$, $k=8$): **claim $\mu\ge2$**.

The scaling works as follows. Time and length are both divided by $D=1-\mu$, so paths stay
1-Lipschitz, and a window $\mu$ of the original problem becomes $\mu_s=\mu/(1-\mu)$. Since
$\mu_s\ge2\iff\mu\ge2/3$, the claim $\mu_s\ge2$ for every $\mu$ above the idle time gives
$\Lambda^2_8\ge2/3$. Below, $\mu$ always means the scaled window.

**Fault type.** "Faulty" means the paper's unreliable robots: a faulty robot moves as planned
and only its visits are ignored. Faulty robots do not crash. The survey's facet tag
`"faults": "crash"` for this variant is a loose classification; under real crashes a stopped
robot would visit its own point forever. The area bound (Lemma 1 of
Czyzowicz et al.) gives only $\mu\ge 3/2$. Theorem 1's strategy attains $\mu=2$.

Terms used below:
- An **excursion** is a maximal time interval that a robot spends in $M$.
- A **crossing** is $X$ (left to right) or $Y$ (right to left).
- A **left (right) bounce** of depth $h$ enters and leaves on the left (right) and reaches
  depth $h$.
- $d(b,\text{left})=b$ and $d(b,\text{right})=1-b$.

## 2. The literature

The literature check is in the parent report, §2 (verdict: no published improvement of either
bound for even $f$; confidence about 80 %). Its referee repeated it with Semantic Scholar's
forward citations (33 items) and agrees. Nothing in that list treats several robots sharing the
middle of a fault-tolerant segment patrol. No new search was made for this follow-up. The
token reformulation and the results below are, as far as we know, new. They are intermediate
lemmas, not claims about the survey question as a whole.

| source | relevance |
|---|---|
| Czyzowicz, Gąsieniec, Kosowski, Kranakis, Krizanc, Taleb, Algorithmica 79 (2017) | the bounds $\frac{3}{5}\le\Lambda^2_8\le\frac23$; Lemma 1 (the area bound) |
| `proof/patrolling-faulty-even-f.md` | the reduction to the middle lemma; the $r=1$ proof (Theorem B) |
| Kawamura & Kobayashi 2015 | the no-fault case $2/k$ only |

**Not accessed:** as in the parent report (Google Scholar, DBLP, the 2019 survey chapter).

## 3. Method

1. Turn (H1) and (H2) into two virtual robots (Lemma T).
2. Write an exact evaluator for periodic two-robot schedules (`ev.py`). Search for schedules
   below $\mu=2$ with random restarts and local search (`search.py`), with structured families
   (`fam.py`), and with the token form (`search2.py`).
3. Prove what the search suggests: the windows that cannot be served are those that follow a
   leftward exit near the right end (Lemmas R and B, Theorem C).
4. A higher-effort subagent proved the general case (Theorem D) with a new parameter, the
   *reach* of a bounce. I then re-derived every step.

## 4. Results

### Lemma T (two virtual robots)

Under (H1)–(H2) with $k=2f+4$, there are two continuous 1-Lipschitz paths $V_1,V_2$ in
$[0,1]$ (late times) with the following property. Call a **segment** of $V_i$ a maximal piece
between two touches of $\{0,1\}$. Then every robot visit to $b\in(0,1)$ lies in a segment of
some $V_i$, and visits by distinct robots lie in distinct segments. Hence (H3) implies:

> (H3') every $b\in(0,1)$ is visited by at least $K$ distinct segments in every window of
> length $\mu$.

The first segment of each $V_i$ (the one containing the starting time $T_0$) may be
truncated, and a segment may be infinite (a virtual robot parked inside $M$). Both are
harmless below. The proof given first is event-driven. It is rigorous when entries and exits
are locally finite. The general case is handled by the truncation that follows it, which gives
(H3') for $b\in[\delta',1-\delta']$. That is all Theorem D uses.

*Proof (locally finite events).*
- Let $l=L-(f+1)$ and $\rho=R-(f+1)$, where $L$ and $R$ count the robots strictly left and
  strictly right of $M$. Then $l,\rho\ge0$ by (H2), and $l+\rho+\mathrm{occ}=2$, where occ is
  the number of robots in $M$.
- Keep two tokens. A token is either held by a robot in $M$, or free and waiting on the side
  where its last excursion ended. Keep the invariant that the left side has $l$ free tokens and
  the right side has $\rho$.
- An excursion entering from the left at time $s$ has $l(s^-)\ge1$, because just before $s$
  the robot is counted in $L$. So it takes a free left token. An excursion that ends returns
  its token to its exit side. Simultaneous events are handled the same way, because
  occupancy stays at most 2.
- A token's path follows its robot while held and waits at the boundary while free. So the
  path is continuous and 1-Lipschitz.
- Each excursion is a union of segments of its token, so distinct robots give distinct
  excursions, and distinct excursions give disjoint sets of segments. ∎

*Truncation (G1: touches that accumulate in time).* A 1-Lipschitz robot can touch $\partial M$
at times that accumulate, so "just before $s$" need not make sense. Fix
$\delta'\in(0,1-\mu/2)$. (The construction below works for every $\delta'\in(0,1/2)$; the
range $(0,1-\mu/2)$ is the one Theorem D uses, under its assumption $\mu<2$. For more visitors
per window, where the scaled $\mu$ is at least 2, use $\delta'\in(0,1/2)$: see
`proof/patrolling-middle-lemma-general-review.md`, G1′.)
- Call an interior component of a robot's stay in $M$ **deep** if it reaches distance at least
  $\delta'$ from the side it entered from. Crossings are always deep.
- Pretend that each robot is in $M$ exactly during the closures of its deep components, and
  that otherwise it is on the side it last left. That side is constant between deep components,
  because changing side needs a crossing.
- The pretend counts satisfy $L'\ge L\ge f+1$, $R'\ge R\ge f+1$ and
  $\mathrm{occ}'\le\mathrm{occ}\le2$.
- Each deep component lasts at least $2\delta'$, so the events are locally finite and the
  token construction above applies verbatim. A robot that ends one deep component and starts
  the next at the same instant, at the same boundary point, keeps its token.
- Every visit to a point $b\in[\delta',1-\delta']$ lies in a deep component. So the two token
  paths satisfy (H3') for every $b\in[\delta',1-\delta']$. ∎

A virtual robot's crossings alternate, $X,Y,X,\dots$, because a token on the left can only
enter from the left. So the $r=2$ problem is "two $r=1$ robots sharing the visiting duty". The
conjectured optimum is the mirror pair: $V_1$ alternates $X,Y$ back to back, and
$V_2=1-V_1$. Folding $[0,1]$ at $1/2$ turns this into one robot on an interval of length $1/2$,
which is exactly the $r=1$ bound $(K+1)\cdot\frac12$.

### Lemma R (runs), assuming $\mu<2$

Fix $b$ and a window $J$ of length $\mu$. The segments of one virtual robot that visit $b$
during $J$ are consecutive among its $b$-visiting segments; call them $W_1,\dots,W_n$.

- Between the last visit of $W_k$ and the first visit of $W_{k+1}$, the robot touches a side
  $s_k$. This takes at least $2d(b,s_k)$.
- Since $2b+2(1-b)=2>\mu$, all the sides $s_1,\dots,s_{n-1}$ are the same side $s$.
- So $W_1$ exits on $s$, the segments $W_2,\dots,W_{n-1}$ are $s$-bounces through $b$, and
  $W_n$ enters from $s$. ∎

### Lemma B (boundary lemma), assuming $\mu<2$

Let $b\in(\mu/2,1)$. Let a segment $S$ of $V_1$ visit $b$ and exit **left** (a $Y$, or a left
bounce of depth at least $b$), and let $t$ be its last visit to $b$. Then in $(t,t+\mu]$:
- $V_1$ visits $b$ in no new segment, because returning takes at least $2b>\mu$;
- so $V_2$ supplies at least 3 visitors. By Lemma R their common turnaround side is forced to be
  the right one, since a left turnaround costs $2b>\mu$. So they are $W_1$ (exiting right), then
  $W_2$, a **right bounce of depth at least $1-b$**, …, then $W_n$ (entering from the right).

The mirror statement holds for $b<1-\mu/2$ and a right-exiting $S$. ∎

### Theorem C ($r=2$, $K=3$)

Let $H_L$ and $H_R$ be the suprema of the depths of late left and right bounce segments. Then

$$\mu\ \ge\ 2-2\min(H_L,H_R).$$

In particular, $\mu\ge2$ (the middle lemma) holds for every schedule whose segments are all
crossings, and for every schedule in which the bounces on one side all have depth less than
$1-\mu/2$.

*Proof.*
- Suppose $\mu<2-2H_R$. Then some $b$ satisfies $\mu/2<b<1-H_R$, and no right bounce visits
  $b$.
- If some late segment visits $b$ and exits left, Lemma B needs a right bounce through $b$.
  That is a contradiction.
- Otherwise no late $Y$ exists, because every $Y$ visits every $b$. Then each token crosses at
  most once more, and eventually stays on one side.
- In that case the only possible visitors of $b$ are right bounces, of which there are none.
  This contradicts (H3') with $K\ge1$.
- The left side is the mirror image. ∎

For $K=2m+1>3$ the same argument still gives only $\mu\ge2-2\min(H_L,H_R)$, while the target is
$m+1$. So Theorem C is specific to $f=2$.

### Theorem D (the middle lemma for $r=2$, $K=3$): $\mu\ge2$

**Setting.** $V_1,V_2:[T_0,\infty)\to[0,1]$ are 1-Lipschitz (Lemma T). Segments are the closures
of the components of $\{t>T_0: V_i(t)\in(0,1)\}$. The depth $D$ of a bounce is $\max V$ for a
left bounce and $1-\min V$ for a right bounce; a bounce lasts at least $2D$. For a segment $S$,
$f_b(S)$ and $l_b(S)$ are its first and last visits of $b$. Hypothesis (H3'): every closed window
$[s,s+\mu]$ with $s\ge T_0$ has at least 3 distinct segments visiting $b$, for every
$b\in(0,1)$.

Suppose $\mu<2$, and put $\delta:=1-\mu/2>0$. The **reach** of a bounce $W$ of depth $D$ is
$\rho(W):=\min(D,\mu/2-D)\le\mu/4$.

**Step 0 (basic facts).**
- (0a) Any bounded time interval meets only finitely many $b$-visiting segments. The reason:
  one robot's segments are disjoint, and each $b$-visiting segment needs at least
  $\min(b,1-b)$ from its starting touch to its first visit of $b$.
- (0b) Half-open windows suffice: every $(t,t+\mu]$ with $t\ge T_0$ has 3 distinct visitors.
  Apply (H3') to $[t+1/n,t+1/n+\mu]$. By (0a), one triple serves infinitely many $n$. Visit sets
  are closed, so a visit time that tends to $t+\mu$ is itself a visit.
- (0c) Let $S,S'$ be consecutive $b$-visiting segments of one robot. On
  $(l_b(S),f_b(S'))$ the robot avoids $b$, so it stays on one side $s$ of $b$ and touches only
  that boundary. Every segment inside that interval is an $s$-bounce that misses $b$. Hence
  $f_b(S')-l_b(S)\ge 2d(b,s)+$ (the total duration of those bounces).
- (0d) Let $S,S',S''$ be consecutive $b$-visiting segments of one robot with
  $f_b(S'')-l_b(S)\le\mu$.
  - The two turnaround sides are the same side $s$, since $2b+2(1-b)=2>\mu$.
  - So $S'$ is an $s$-bounce of depth $D\ge d(b,s)$.
  - The deepest point of $S'$ lies between $f_b(S')$ and $l_b(S')$. Before its first visit and
    after its last visit of $b$, the bounce stays strictly on the $s$-side of $b$, by
    continuity from the boundary. Hence $l_b(S')-f_b(S')\ge2(D-d(b,s))$.
  - Summing gives $2d(b,s)+2D\le\mu$, so $d(b,s)\le\rho(S')$.
  - Also, the $b$-visiting segments of one robot that visit a window are consecutive among its
    $b$-visiting segments.

**Step 1 (both ends are touched late).** For every $T$, some robot touches $1$ after $T$, and
some robot touches $0$ after $T$.
- Suppose instead that no robot touches $1$ after $T_1$. Take $b\in(\mu/2,1)$ and
  $t\ge\max(T_0,T_1)$.
- Take two $b$-visiting segments $S,S'$ of one robot that both visit $(t,t+\mu]$. Then
  $f_b(S')-l_b(S)<\mu$.
- But $S$ ends with a touch after $t$, and that touch must be at $0$. So the gap is at least
  $2b>\mu$, a contradiction.
- Hence each robot gives at most 1 visitor, so there are at most $2<3$, contradicting (0b).

**Step 2 (reaches and the free zone).**
- $\rho_L(T):=\max\{0,\sup\rho(W)\}$ over the left bounces $W$ starting at or after $T$.
  $\rho_R(T)$ is defined the same way for right bounces.
- Both lie in $[0,\mu/4]$ and are non-increasing in $T$.
- The *free zone* $G(T):=(\rho_L(T),\,1-\rho_R(T))$ is non-empty.

**Step 3 (free-zone lemma).** Let $b\in G(T)$ and $t\ge T$.
- (a) In $(t,t+\mu]$ each robot has at most 2 $b$-visiting segments. Since by (0b) there are
  at least 3 visitors in total, each robot has at least 1.
  - Suppose there were three, $W_1,W_2,W_3$. Then $f_b(W_3)-l_b(W_1)<\mu$.
  - $W_2$ starts after $t\ge T$. By (0d), $d(b,s)\le\rho(W_2)\le\rho_s(T)$.
  - This contradicts $b\in G(T)$.
- (b) Let $S$ be a $b$-visiting segment of $V_i$ with $l_b(S)=t$. Then $V_i$'s next
  $b$-visiting segment $S^+$ exists and satisfies $f_b(S^+)\le t+\mu$.
  - If $S^{++}$ also visited the window, (0d) applied to $S,S^+,S^{++}$ would give the same
    contradiction. So $V_i$ gives at most 1 visitor.
  - The other robot gives at most 2. Since there are at least 3, $V_i$ gives exactly 1, namely
    $S^+$.

**Step 4 (consequences in the free zone).** Let $b\in G(T)$.
- (a) If a robot touches $1$ at some $\tau\ge T+\mu$, then $b\ge\delta$.
  - By 3(a), the robot visits $b$ both in $(\tau-\mu,\tau]$ and in $(\tau,\tau+\mu]$.
  - Let $u$ be its last visit before $\tau$ and $v$ its first visit after $\tau$. Then
    $u\ge T$, and $u$ is the last visit of $u$'s segment.
  - By 3(b), $v-u\le\mu$. Going to $1$ and back gives $v-u\ge2(1-b)$. So $b\ge\delta$.
  - Mirror statement: a touch of $0$ at some $\tau\ge T+\mu$ gives $b\le1-\delta$.
- (b) Every right bounce $R$ starting at or after $T+\mu$ satisfies $\rho(R)\le b-\delta$.
  - If $D(R)\ge1-b$, then $\rho(R)\le\mu/2-D(R)\le b-\delta$.
  - Otherwise $R$ misses $b$. By 3(a), the robot visits $b$ in
    $(\mathrm{start}(R)-\mu,\mathrm{start}(R)]$ and again after $R$. Let $u$ and $v$ be the
    surrounding visits; then $u\ge T$.
  - By (0c) and 3(b), $2(1-b)+2D(R)\le v-u\le\mu$. So $\rho(R)\le D(R)\le b-\delta$.
  - Mirror statement for left bounces: $\rho(L)\le(1-b)-\delta$.

**Step 5 (contradiction).** Let $T_k:=T_0+k\mu$, $a_k:=\rho_L(T_k)$ and $r_k:=\rho_R(T_k)$.
- Steps 1 and 4(a) give $G(T_k)\subseteq[\delta,1-\delta]$, so $a_k\ge\delta$ and
  $r_k\ge\delta$.
- Let $b\downarrow a_k$ in Step 4(b). Every right bounce starting at or after $T_{k+1}$ then has
  reach at most $a_k-\delta$. Since $r_{k+1}\ge\delta>0$, it is a genuine supremum, so
  $r_{k+1}\le a_k-\delta$.
- By the mirror argument, $a_{k+1}\le r_k-\delta$.
- Hence $a_{k+2}\le a_k-2\delta$. Since $a_0\le\mu/4$, this eventually contradicts
  $a_k\ge\delta$. ∎

**Range of $b$ used (G1).** Theorem D needs (H3') only for $b\in[\delta',1-\delta']$, for any
fixed $\delta'<\delta=1-\mu/2$:
- Step 1 uses some $b\in(\mu/2,1-\delta')$.
- Steps 3–4 are applied to points $b\in G(T)$.
- In Step 5, if $a_k<\delta$, pick $b\in(\max(a_k,\delta'),\delta)$. This $b$ lies in
  $G(T_k)$, because $1-r_k\ge1-\mu/4>\delta$, and Step 4(a) then gives a contradiction. The
  limit $b\downarrow a_k\ge\delta>\delta'$ also stays in range.
- So Theorem D holds verbatim for the truncated virtual robots of Lemma T.

**Corollary.** For $f=2$ and $k=8$, $\Lambda^2_8=\frac23$. The lower bound comes from Theorem D,
Lemma T and the reduction of the parent report (§4). The upper bound is Theorem 1 of
Czyzowicz et al.

**Remarks.**
- Only Lemma T is used, not Lemmas R and B. Theorem D subsumes Theorem C.
- The step "each robot gives at most 2 per window" is specific to $K=3$.
- Depth exactly $1/2$ plays no special role.
- At $\mu=2$ we have $\delta=0$ and there is no slack. Besides the mirrored alternation there is
  another tight family: $V_1=X,R(h),Y,L(1-h)$ with $V_2$ equal to $V_1$ shifted by half a
  period. It evaluates to exactly $2.000$ for $h=0.5,0.55,0.6,0.7$. Its worst point sits at
  $b=1-\rho_R$, as the proof predicts.

## 5. Computer checks

These are in `search/patrolling-faulty/middle_r2/`, on one core, using about 8 CPU-minutes in
total.

`ev.py` is an exact evaluator of (H3') for periodic schedules given as two lanes, that is, the
token paths:
- excursions are arbitrary unit-speed polygonal paths, with waits;
- the side pools are checked;
- each excursion in each period counts as a distinct visitor;
- $\mu_b$ is the maximum over visit times $v$ of the $K$-th smallest next visit after $v$;
- the maximum over $b$ is taken on a grid plus breakpoints (801 points for final values).

Sanity checks:
- the one-robot alternation evaluates to 4, which is the $r=1$ bound;
- $X,Y,L(\tfrac12),R(\tfrac12)$ evaluates to 4;
- two alternating lanes at any phase evaluate to exactly 2.

| run | what | result |
|---|---|---|
| `search.py 1 3 100` | random lanes, pool-checked, local search | 164 patterns (54 feasible), min **2.000** |
| `search2.py 2 3 120` | random side-chained token words, wiggles, local search | min **2.000** |
| `fam.py` | 10 structured families with shallow bounces (Nelder–Mead) | min **2.000** over the feasible ones |
| lane scan | two alternating lanes with waits $w_1,w_2\in[0,0.4]$, 49 phases (3,969 configurations) | min **2.000** |
| control | an $X$-lane and a $Y$-lane with no side constraint | 2.000 (a coincidence at $b=\varphi/2$) |

`ev2.py` and `tight_fam1.py` / `tight_fam2.py` (from the subagent, about 3 CPU-seconds) re-check
the tight family $X,R(h),Y,L(g)$: the minimum is $2.000$ at $(h,g)=(0.5,0.5),(0.6,0.4),(0.7,0.3),
(0.55,0.45)$ and $2.1$ at $(0.6,0.5)$; nothing goes below 2.

**Referee's independent checks** (`search/patrolling-faulty/middle_r2/review/`, about
6.5 CPU-minutes). These were written from scratch, for two arbitrary 1-Lipschitz periodic
virtual robots with no side-pool constraint, which is a larger family than ours.
- `vev.py` gives 2 for the mirrored alternation and for two alternations at phase 0.37, and 4
  for one alternation alone. It gives 2 for $X,R(h),Y,L(1-h)$ against its half-period shift.
- `vsearch.py` (two runs of 150 s, 1,293 patterns) reached a minimum of $1.999998$. That is
  the alternation's value $2-2b$ at $b=10^{-6}$, so the supremum is 2.
- `vfam.py` (11,980 schedules) reached a minimum of 2.
- Nothing went below 2.

An early version identified the copies of one excursion across periods with each other. That
made its values pessimistic. The bug was fixed, and every number above comes from the fixed
version.

## 6. Caveats

- Theorem D and Lemma T have been refereed once (`proof/patrolling-middle-lemma-r2-review.md`),
  and both gaps found (G1, G2) are closed. They are not machine-checked. Confidence about
  93 % for $\Lambda^2_8=2/3$.
- The corollary also rests on the parent report's reduction, which has been refereed.
- The searches are evidence only; the result rests on the proof.

## 7. What remains open

- **Odd $K\ge5$ with $r=2$** (even $f\ge4$, $k=2f+4$): the conjectured value is
  $\frac{f+2}{f+4}$. The reach argument uses "each robot gives at most 2 visitors per window",
  which fails for $K\ge5$.
- **$r\ge3$:** Lemma T generalises to $r$ tokens directly, but the free-zone argument does not.
