# Fault-tolerant patrolling of a segment for even f

**Corrections applied** (from the referee report `proof/patrolling-faulty-even-f-review.md`; the referee holds Theorems A and B correct, about 95 %):
- E1: the reduction is one-directional ("the middle lemma implies the conjecture"), and the lemma's side-count hypothesis is now precise.
- G1–G3: Theorem A, steps 4–6, each have one added sentence.
- G4: the span lemma reads "sum of durations" as the measure of a union.
- G5: in Case 3 the largest bounce depth is attained.
- The identity $r'=2m-s+n_w$ is stated.
- The bold markup in §0 is fixed.
- The caveat about refereeing is updated, and the referee's independent checks are recorded in §5.

Survey entry: `problems/patrolling.json`, variant `graph-faulty`, open question 2 ("Optimal
fault-tolerant patrolling of a segment when $f \ge k/2-1$, and for even $f$
[Czyzowicz2017Patrolmen]"); triage number [154]. Code: `search/patrolling-faulty/`.

## 0. Status in one paragraph

**Not closed in general.** The gap is narrowed qualitatively, and one case is **solved**: for $k=2f+3$ (the smallest $k$ in the regime) the optimum is exactly $\frac{f+2}{f+3}$, so the paper's strategy is optimal there. For even $f$
and $f < k/2-1$ the bounds of Czyzowicz et al. are
$\frac{f+1}{k-f-1} \le \Lambda^f_k \le \frac{f+2}{k-f}$. We prove:

- **Theorem A.** The optimal idle time is *attained* by some strategy, and for every even $f$
  with $f<k/2-1$ it is **strictly larger** than the lower bound $\frac{f+1}{k-f-1}$. So the
  lower bound of the paper is never tight for even $f$ (it is tight for odd $f$). The proof is a
  parity argument: a strategy meeting the bound would have to visit each middle point exactly
  $f+1$ times per window, half from each direction.
- **Reduction.** The upper bound $\frac{f+2}{k-f}$ is optimal if a "middle lemma"
  holds (the converse is not claimed): if at most $r=k-2f-2$ robots are ever in the middle interval of length $D$, then the
  window is at least $(f+2)D/r$. The paper's Lemma 1 gives only $(f+1)D/r$.
- **Theorem B.** For even $f\ge2$ and $k=2f+3$, $\Lambda^f_k=\frac{f+2}{f+3}$: Theorem 1 of the paper is optimal (e.g. $4/5$ for $f=2,k=7$). Proof: the middle lemma for $r=1$, i.e. a single robot at a time in the middle, using that full crossings of the middle must alternate in direction.
- **Numerical evidence** for the conjecture $\Lambda^f_k = \frac{f+2}{k-f}$ (even $f$): local search
  from random starts over strategies where each robot walks back and forth over its own
  interval, for $(k,f)=(7,2)$ and $(8,2)$. It always ends at the upper bound ($0.8002$ and
  $0.6670$, against $0.8$ and $0.6667$) and never comes near the lower bound ($0.75$, $0.6$).

The case $f \ge k/2-1$ was not attacked.

## 1. The model

This is the model of [Czyzowicz2017Patrolmen], Section 1.1 and Section 2. It is also Chapter 3
of Taleb's thesis.

- **Robots and fence.** $k$ robots move on the segment $I=[0,1]$ forever. Robot $i$ follows a
  trajectory $\pi_i:[0,\infty)\to I$ with $|\pi_i(s)-\pi_i(s')|\le|s-s'|$, so its maximum speed
  is 1.
- **Strategy.** The strategy is the $k$ trajectories. It is fixed in advance: centralised and
  offline. The robots may pass through each other and may share a point.
- **Faults.** At most $f$ robots are *faulty* (unreliable): their visits do not count. The
  adversary chooses the faulty set $F$, $|F|\le f$, knowing the strategy. Faults are static, and
  a faulty robot still moves as planned; only its visits are ignored. This is neither a crash
  nor a Byzantine fault in the usual sense: the robot does not stop and does not lie, it is
  simply not counted.
- **Idle time.** $\Lambda^f_k(I,P)$ is the supremum, over $F$, over points $p\in I$ and over
  times $t\ge 0$, of the lengths $T$ such that no robot outside $F$ is at $p$ during
  $[t,t+T]$. The quantity studied is $\Lambda^f_k(I)=\inf_P \Lambda^f_k(I,P)$.
- **Equivalent form.** $\Lambda^f_k(I,P) \le \mu$ if and only if, for every $\mu'>\mu$, every
  point and every closed window of length $\mu'$, at least $f+1$ *distinct* robots visit the
  point during the window. (If only $f$ robots visit, the adversary makes them faulty.)

**What is known (all from [Czyzowicz2017Patrolmen]).** Let $f<k/2-1$, that is, $k\ge 2f+3$.

| | bound | where |
|---|---|---|
| upper | $\dfrac{2(\lfloor f/2\rfloor+1)}{k-2\lceil f/2\rceil}$: $\dfrac{f+1}{k-f-1}$ for odd $f$, $\dfrac{f+2}{k-f}$ for even $f$ | Thm 1 |
| lower | $\dfrac{f+1}{k-f-1}$ | Thm 2 |
| general graphs | $\dfrac{(f+1)\lvert E\rvert}{k}\le\Lambda\le\dfrac{(f+1)\mathrm{CPT}}{k}$; for the segment, $\frac{f+1}{k}\le\Lambda\le\frac{2(f+1)}{k}$ | Thm 3 |

The upper-bound strategy uses three groups:
- $\lceil f/2\rceil$ robots equally spaced on the Eulerian tour (there and back) of
  $I_L=[0,c/(k-2c)]$, where $c=\lceil f/2\rceil$;
- the same on the mirror interval $I_R$;
- the remaining $k-2c$ robots equally spaced on the Eulerian tour of all of $I$.

For $f=0$ the answer $2/k$ is classical. Kawamura and Kobayashi prove it by noting that robots
may be assumed never to pass each other. It agrees with $\frac{f+2}{k-f}$. That argument does
not extend to $f>0$, because which robot visits a point matters once robots can be faulty.

The gap for even $f$ is
$\frac{f+2}{k-f}\big/\frac{f+1}{k-f-1}\to\frac{f+2}{f+1}$ as $k\to\infty$. For example:
- $f=2$, $k=7$: $[0.75,\,0.8]$;
- $f=2$, $k=8$: $[0.6,\,0.667]$;
- $f=2$, $k=10$: $[0.4286,\,0.5]$;
- $f=4$, $k=11$: $[0.833,\,0.857]$.

The evaluator in `search/patrolling-faulty/zz.py` reproduces the upper bound of Theorem 1 for
all of these.

## 2. The literature

| paper | model | result | answers the question? |
|---|---|---|---|
| Czyzowicz, Gąsieniec, Kosowski, Kranakis, Krizanc, Taleb, ISAAC 2015; Algorithmica 79 (2017) 925–940 (local copy read in full) | as in §1 | the bounds in the table above; optimal for odd $f$; NP-hard on graphs ($k=3,f=1$) | source of the question; Sections 2 and 4 say even $f$ and $f\ge k/2-1$ are open |
| N. Taleb, *Coordinated Multi-Agents Patrolling Algorithms*, PhD thesis, Carleton 2016 (doi 10.22215/etd/2016-11649), full text | same | Chapter 3 repeats the paper (Thm 3.2.1, Lemma 3.2.2, Thm 3.2.3) | no; restates the problem as open. The abstract's "optimal algorithm for segments" overstates the body |
| Kawamura & Kobayashi, Distrib. Comput. 28 (2015) | no faults, distinct speeds | partition optimal for equal speeds (Thm 2: $2/k$), for $k\le3$ | the $f=0$ case only |
| Czyzowicz, Georgiou, Kranakis, "Patrolling", LNCS 11340 (2019), survey chapter | survey | cites the faulty-robot paper | not read (paywalled); its forward citations are not about faults |
| Bereg, Caraballo, Díaz-Báñez, Lopez et al., resilience and robustness of synchronized multi-agent systems (arXiv 1604.08804 and journal versions) | fixed closed trajectories, failed robots stop, information passing | resilience measures | no: different model and measure |
| Klaška, Kučera et al., IJCAI 2023 (resilient patrolling synthesis) | stochastic strategies on graphs, expected times | synthesis algorithm | no |
| Morales-Ponce, TCS 2022 (high-priority segments); Kawamura & Soejima, ICALP 2019; Alpern et al. 2022 | no faults | — | no |
| ~30 other forward citations (OpenAlex: 26 + 18 for the two versions; Semantic Scholar about 33) | faulty or Byzantine *search*, evacuation, rendezvous, gathering; patrolling without faults | — | no: they cite the paper only for the fault model |

**Verdict.** No published improvement of either bound for even $f$, and no treatment of
$f\ge k/2-1$ on a segment. Confidence about 80 %.

**Not accessed:**
- Google Scholar and general web search: the web tools hit the session limit during the
  search;
- DBLP: a bot check;
- the full text of the 2019 survey chapter;
- the full journal texts of the Díaz-Báñez group, judged from their abstracts.

The forward-citation lists were taken from the OpenAlex and Semantic Scholar APIs, plus arXiv
keyword searches.

## 3. Method

1. Re-derive the paper's lower bound, and characterise strategies that meet it with
   equality, using compactness and the area formula.
2. Show the equality case is impossible for even $f$ by a parity and flow argument.
3. Reduce optimality of the upper bound to a statement about the middle interval only.
4. Search numerically over parametrised periodic strategies (`opt.py`).

## 4. Results

Throughout, $f<k/2-1$, $r=k-2f-2\ge1$, and $\lambda^*=\frac{f+1}{k-f-1}<1$.

### Lemma 0 (an optimal strategy exists)

$\Lambda^f_k(I)$ is a minimum.

*Proof.*
- Take strategies $P_n$ with $\Lambda(P_n)=\lambda_n\downarrow\Lambda:=\Lambda^f_k(I)$. The
  trajectories are 1-Lipschitz into $[0,1]$. By Arzelà–Ascoli and a diagonal argument, a
  subsequence converges uniformly on compact time intervals to a strategy $P$.
- Fix $\mu>\Lambda$, a point $p$ and a window $[t,t+\mu]$. For large $n$ we have $\lambda_n<\mu$.
  So under $P_n$ some $f+1$ distinct robots visit $p$ in the window, and by pigeonhole the same
  set $S$ works for infinitely many $n$.
- For $i\in S$ pick visit times $s_n\in[t,t+\mu]$ with $\pi^n_i(s_n)=p$. A subsequence
  $s_n\to s$, and uniform convergence gives $\pi_i(s)=p$.
- So under $P$ every closed window of length $\mu$ has $f+1$ distinct visitors at every point,
  for every $\mu>\Lambda$. Hence $\Lambda(P)\le\Lambda$. ∎

### Theorem A (the lower bound is never attained for even $f$)

If $f$ is even and $f<k/2-1$, then $\Lambda^f_k(I)>\frac{f+1}{k-f-1}$.

*Proof.* By Lemma 0 it suffices to show that no strategy $P$ has $\Lambda(P)=\lambda^*$. Suppose
one does.

1. **Closed windows of length $\lambda^*$.** Every closed window of length exactly $\lambda^*$
   has $f+1$ distinct visitors at every point. Take $\mu_j\downarrow\lambda^*$. Some set of $f+1$
   robots serves infinitely many $\mu_j$, and visit sets are closed.
2. **Ends.** Take $t_0\ge\lambda^*/2$ and the window $[t_0-\lambda^*/2,\,t_0+\lambda^*/2]$ at the
   point $0$. Its $f+1$ visitors lie in $[0,\lambda^*/2]$ at time $t_0$. Symmetrically, $f+1$
   robots lie in $[1-\lambda^*/2,1]$. So the open middle $M=(\lambda^*/2,\,1-\lambda^*/2)$, of
   length $D=1-\lambda^*>0$, holds at most $r$ robots at every time $t_0\ge\lambda^*/2$.
3. **Equality in the counting.** Take a window $W=[t,t+\lambda^*]$ with $t\ge\lambda^*/2$.
   - The length travelled inside $M$ during $W$ is at most $r\lambda^*$.
   - By the area formula (Banach indicatrix) for Lipschitz curves, this length equals
     $\int_M\sum_i n_i(p)\,dp$, where $n_i(p)$ is the number of times robot $i$ is at $p$
     during $W$.
   - Every $p$ has at least $f+1$ distinct visitors, so the integral is at least
     $(f+1)D$.
   - But $(f+1)D=(f+1)\frac{k-2f-2}{k-f-1}=r\lambda^*$.

   So all inequalities are equalities:
   - (a) for almost every $p\in M$, exactly $f+1$ robots visit $p$ during $W$, each exactly
     once;
   - (b) at almost every time, exactly $r$ robots are in $M$ and they move at speed 1.
4. **No turning in $M$.** Suppose robot $i$, while in $M$, is not monotone on some time interval
   of length at most $\lambda^*$. Then there are $s_1<s_2<s_3$ in it with $\pi_i(s_2)$ strictly
   above (or below) both $\pi_i(s_1)$ and $\pi_i(s_3)$. By the intermediate value theorem, every
   point between $\max(\pi_i(s_1),\pi_i(s_3))$ and $\pi_i(s_2)$ is visited twice by $i$ within one
   window. That is a set of positive measure, which contradicts (a). The three times lie in a
   single stay of $i$ in $M$, so the doubly visited points are in $M$. Monotonicity on every
   short sub-interval gives monotonicity on the whole stay, because by (b) the robot never
   pauses, so it cannot reverse at a pause. With (b), every stay of a
   robot in $M$ (after time $\lambda^*/2+D$) is a straight crossing at unit speed, from one end
   of $M$ to the other.
5. **Periodicity at almost every point.**
   - Only late times $t\ge\lambda^*/2+D$ are used throughout.
   - Discard the countably many points that are visited at a rational time or at a rational
     time plus $\lambda^*$. Each time has at most $k$ visited points.
   - Also discard the null sets where (a) fails, for each rational $t$.
   - For a remaining $p$, the count $N(t)=\#\{\text{visits to }p\text{ in }(t,t+\lambda^*)\}$,
     with multiplicity, equals $f+1$ for every rational $t$.
   - $N$ is piecewise constant. It changes only when $t$ passes a visit (by $-$ its
     multiplicity) or when $t+\lambda^*$ passes one (by $+$ its multiplicity). So at each event
     time $e$, the multiplicities of $e$ and $e+\lambda^*$ agree.
   - Hence the visit multiset $V_p$ is $\lambda^*$-periodic (for late times), with $f+1$ visits
     per period.
6. **Directions separate.** Split $V_p=R_p\cup L_p$ into rightward and leftward crossings.
   - For good $p$ and $q=p+\delta$ in $M$, step 4 gives $R_q=R_p+\delta$ and
     $L_q=L_p-\delta$.
   - Let $\sigma$ be the counting measure of $R_p$ minus its translate by $\lambda^*$. Periodicity
     of $V_p$ gives $\sigma=-(\text{the same for }L_p)$.
   - Periodicity of $V_q$ gives $\tau_\delta\sigma=\tau_{-\delta}\sigma$. So $\sigma$ is invariant
     under translation by $2\delta$, for all $\delta$ in a set of positive measure.
   - A locally finite discrete signed measure with this property is $0$: an atom would have
     uncountably many translates in a bounded interval. The measures live on a half-line
     $[T_0,\infty)$, so "invariant" means invariant on $[T_0+2D,\infty)$. The atom argument
     works there unchanged.
   - So $R_p$ and $L_p$ are each $\lambda^*$-periodic, with $a$ and $b$ visits per period, and
     $a+b=f+1$.
7. **Flow.** Every passage of a robot through $p$ is a visit. So over $n$ periods the number of
   robots left of $p$ changes by $n(b-a)$, and it stays between 0 and $k$. Hence $a=b$, and
   $f+1=2a$ is even. This contradicts $f$ even. ∎

For odd $f$ the same analysis is consistent ($a=b=(f+1)/2$). This is exactly the structure of
Theorem 1's strategy, which is why that bound is tight. The proof explains *why* even $f$ is
different: the two streams through a middle point drift in opposite phase as the point moves,
so they cannot share an odd number of visits per window evenly.

### Reduction (the middle lemma implies the conjecture)

Let $\mu$ be any number above the idle time of $P$, with $\mu<1$. By step 2 (with $\mu$ in place
of $\lambda^*$, using a slightly smaller $\mu'$), the middle $M_\mu=[\mu/2,1-\mu/2]$ holds at most
$r$ robots at every time. Every point of $M_\mu$ has $f+1$ distinct visitors per window of
length $\mu$. Since $D=1-\mu$, rearranging gives

$$\mu\ge\frac{f+2}{k-f}\iff r\mu\ge(f+2)(1-\mu).$$

So $\Lambda^f_k=\frac{f+2}{k-f}$ for even $f$ follows from:

> **Middle lemma.** Suppose that, at all late times:
> - at most $r$ robots are in an interval $M$ of length $D$;
> - the number of robots left of $M$ lies in $[f+1,f+1+r]$, and likewise on the right (this is
>   what a strategy provides, by step 2);
> - every point of $M$ has $f+1=2m+1$ distinct visitors in every window of length $\mu$.
>
> Then $\mu\ge(2m+2)D/r$.

Only this direction is proved. The middle lemma speaks of abstract configurations in an
interval, and some of them need not extend to strategies on $[0,1]$, so the conjecture does
not obviously imply the lemma. As a remark, Theorem 1's strategy meets the middle lemma with
equality, with exactly $r$ robots
in the middle at all times. Some remarks:
- Lemma 1 of the paper is the same statement with $2m+1$ in place of $2m+2$.
- The middle lemma needs flow balance. A one-way stream (as on a circle) achieves
  $(2m+1)D/r$.
- An averaged version of the lemma is not enough. A strategy that alternates long phases, in
  which the rightward stream carries $m+1$ visits per window and the leftward carries $m$, has
  average $2m+1$. It fails only at the switch-overs, where both streams must carry $m+1$ over a
  stretch of length about $2D$. So a proof must use the pointwise bound on occupancy. The cost
  of the switch-overs and the reservoirs of robots they need is what makes such phases lose to
  Theorem 1 in our estimate. That estimate is heuristic.

### Theorem B ($k=2f+3$, $f$ even, $f\ge2$): $\Lambda^f_k=\frac{f+2}{f+3}$

The upper bound is Theorem 1 of the paper. For the lower bound, let $\mu\in(\Lambda(P),1)$. By the reduction, $M=[\mu/2,1-\mu/2]$ (length $D=1-\mu$) contains **at most one** robot at every late time, and each side holds at least $f+1$ robots, so with $k=2f+3$: whenever a robot is in $M$, each side holds exactly $f+1$, and therefore **full crossings of $M$ alternate in direction** (a second left-to-right crossing in a row would leave $f$ robots on the left). It remains to prove:

> **Middle lemma, $r=1$.** Let $m\ge1$, $K=2m+1$. If, from some time on, at most one robot is in the closed interval $M=[0,D]$, full crossings alternate, and every point of $M$ has $K$ distinct visitors in every closed window of length $\mu$, then $\mu\ge(2m+2)D$.

Then $\mu\ge(f+2)(1-\mu)$ for all $\mu>\Lambda(P)$, i.e. $\Lambda(P)\ge\frac{f+2}{f+3}$. ∎

*Proof of the middle lemma* (found by a higher-effort subagent, checked here; scale $D=1$, $c=1/2$).
An **excursion** is a maximal time interval during which one robot is in $M$; excursions are closed and pairwise disjoint in time (single occupancy). Each is a crossing $X$ (left to right) or $Y$ (right to left), of duration $\ge1$; or a left (right) **bounce** of depth $h$, which visits exactly $[0,h]$ ($[1-h,1]$) and lasts $\ge2h$. **Deep** = visits $c$ (crossings, bounces of depth $\ge1/2$), duration $\ge1$; **shallow** = bounce of depth $<1/2$. Late excursions last at most $\mu$.

- **(C) Chain condition.** If $V$ visits $b$ (late) and $W$ is the $K$-th later excursion visiting $b$, then $\mathrm{first}_W(b)-\mathrm{last}_V(b)\le\mu$ (the window starting just after $V$'s last visit needs $K$ distinct robots, hence $K$ distinct excursions after $V$). Only distinctness of excursions is used, which is weaker than distinctness of robots.
- **Lemma (span).** If $V$ precedes $W$ and both visit $b$, then $\mathrm{first}_W(b)-\mathrm{last}_V(b)\ge d(b,\text{exit side of }V)+\sum(\text{durations of all excursions strictly between})+d(b,\text{entry side of }W)$, with $d(b,\text{left})=b$, $d(b,\text{right})=1-b$. This holds because excursions are disjoint in time. Excursions may accumulate (infinitely many touches of a boundary point), so the "sum of durations" means the measure of the union of the robots' times in $M$ strictly between the two visits.

Consider the bounces that start after a late enough time.

1. **Some bounce has depth 1** (duration $\ge2$). Apply (C) at $c$ from the deep excursion just before it. The $2m$ middle visitors are this bounce and $2m-1$ deep excursions, and the tail and head are $\ge1/2$ each: $\mu\ge\frac12+2+(2m-1)+\frac12=2m+2$.
2. **Some bounce has depth $h\in[1/2,1)$**, say a right bounce $R$ (the left case is the mirror image). Put $\beta=1-h-\varepsilon\in(0,1/2)$; $R$ does not visit $\beta$. Run the chain at $\beta$ from $V_0$, the last visitor of $\beta$ before $R$, to $V_K$; it contains $R$. Among the middle visitors, let $s$ be the number of shallow left bounces (each of depth $\ge\beta$, so duration $\ge2\beta$); the rest are deep (duration $\ge1$). Let $n_w$ be the number of deep non-visitors of $\beta$ strictly inside the chain ($R$ with duration $\ge2h$, and right bounces of depth in $[1/2,1-\beta)$). The span lemma gives $\mu\ge2m+1+n_w-s(1-2\beta)-2\varepsilon$.
   - If $n_w\ge s+1$ (always the case when $s=0$): $\mu\ge2m+2-2\varepsilon$.
   - Otherwise $s\ge1$ and $n_w\le s$. The deep excursions strictly between $V_0$ and $V_K$ are consecutive in the deep sequence, say $D_{a+1},\dots,D_{a+r'}$, and include $R$. They are exactly the $2m-s$ deep middle visitors plus the $n_w$ deep non-visitors, so $r'=2m-s+n_w\le2m$. A shallow left bounce $L$ of depth $\ge\beta$ lies strictly between $D_a$ and $D_{a+r'+1}$. Apply (C) at $c$ from $D_a$ to $D_{a+K}$: $R$ is a middle visitor and $L$ lies inside, so $\mu\ge\frac12+(2m-1)+2h+2\beta+\frac12=2m+2-2\varepsilon$.

   Let $\varepsilon\to0$.
3. **All late bounces are shallow.** Then only crossings visit $c$; there are infinitely many, and they alternate $X_j,Y_j,X_{j+1},\dots$. Fix a late $X_j$ and let $H<1/2$ be the largest depth of a left bounce strictly between $X_j$ and $Y_{j+m}$ (0 if none). This maximum is attained: a bounce of depth $>\delta$ lasts at least $2\delta$, so only finitely many such bounces fit in a bounded stretch. For $b\in(H,1/2]$ no bounce in that stretch visits $b$, so the visitors of $b$ after $X_j$ are crossings. **Since $K$ is odd and crossings alternate**, the $K$-th of them is $Y_{j+m}$, which enters from the right. The span lemma gives $\mu\ge(1-b)+2m+2H+(1-b)$; letting $b\downarrow H$ gives $\mu\ge2m+2$. ∎

This is the only place where parity is used. For even $K$ (odd $f$) the same chain gives only $K$, consistent with tightness of $(f+1)D/r$.

All three cases are sharp. Alternating crossings alone, and the pattern $X,Y,L(1/2),R(1/2)$, both achieve exactly $4D$ for $m=1$.

**Refereeing points.**
- Depth exactly $1/2$ counts as deep.
- Case 1 needs $m\ge1$, so $f=0$, $k=3$ is not covered here; it is the classical $2/3$.
- The witnesses must be taken late enough (about $10\mu$ after the hypotheses start to hold).
- In Case 2, $n_w\le s$ implies $r'\le2m$, by the identity $r'=2m-s+n_w$.

I re-derived Cases 1 and 3 and the final arithmetic of Case 2. The referee (`proof/patrolling-faulty-even-f-review.md`) re-derived all three cases line by line, including the bookkeeping of Case 2, and found it complete. Confidence about 95 %.

**Why it does not extend directly to $r\ge2$.** With two robots in $M$, excursions overlap, so durations no longer add up along a chain. Also, crossings in the same direction can follow each other: the left side may hold $f+1$, $f+2$ or $f+3$ robots.

## 5. Computer checks

`search/patrolling-faulty/`:
- `idle.c`: exact idle time, at given points, of a *zigzag strategy* (robot $i$ walks back and
  forth over $[a_i,b_i]$ at unit speed with phase $\theta_i$), scanned over a time horizon. The
  supremum over $t$ is attained just after a visit; the idle at $p$ is the time from there to
  the $(f+1)$-st distinct visitor.
- `zz.py`: the wrapper, plus Theorem 1's strategy. It reproduces the paper's bound for
  $(k,f)=(5,1),(7,1),(7,2),(8,2),(10,2),(9,3),(11,4),(5,0),(3,0)$.
- `opt.py`: random-restart stochastic local search over all $3k$ parameters, with 61 points
  and horizon 12, then re-evaluation with 801 points and horizon 60.

| $(k,f)$ | lower bound | Theorem 1 | best from random starts | best from Theorem 1 |
|---|---|---|---|---|
| (3,0) | 0.5 (true value 2/3, classical) | 0.6667 | 0.6667 (coarse grid) | 0.6667 |
| (7,2) | 0.75 | 0.8 | 0.8002 | 0.8000 |
| (8,2) | 0.6 | 0.6667 | 0.6670 | 0.6667 |
| (6,2) | outside the regime | 1.0 | 1.0 | 1.0 |

`middle_r1/` contains the subagent's checks of the middle lemma for $r=1$, $m=1$, counting distinct excursions:
- the sharp schedules evaluate to exactly $4$, and $X,L(h),Y,R(h)$ evaluates to $4+4h$;
- an optimiser over one-round-trip patterns with up to 3 bounces never went below $4$;
- 81,907 random periodic schedules had minimum $4.00002$.

**Referee's independent checks** (`review/`, about 9.5 CPU-minutes):
- `middle_exact.py` evaluates the excursion relaxation of the $r=1$ middle lemma exactly. It allows arbitrary unit-speed polygonal excursions, wiggly crossings and bounces with interior turns.
  - Minimum found: $4.000$ for $K=3$ (1,365 patterns) and $6.000$ for $K=5$ (718 patterns), equal to the bounds.
  - The control with even $K=4$ found $4.000=K$, below $2m+2$. So the evaluator is not biased upward, and parity is exactly what matters.
- `full_search.py` searches the full model for $k=7$, $f=2$, where each robot walks its own polygonal cycle (hand-offs allowed). Theorem 1's strategy evaluates to $0.8000$, and a 240 s local search never went below it.
- `full_search_rand.py` uses random starts. They were not competitive (best $1.35$).

Total computation: about 4 CPU-minutes (zigzag search) plus about 2.3 CPU-minutes (`middle_r1`), on one core. The family is restricted: each robot keeps
a fixed interval, so there are no hand-offs between intervals. The evidence is suggestive, not
exhaustive.

## 6. Caveats

- Theorem B has been refereed once (`proof/patrolling-faulty-even-f-review.md`), and found correct with confidence about 95 %. It is not machine-checked.
- Theorem A is qualitative. It gives no explicit $\varepsilon(k,f)$ with
  $\Lambda\ge\frac{f+1}{k-f-1}+\varepsilon$. A stability version of steps 3–7 would give one,
  but we did not carry it out.
- The numerical search covers zigzag strategies only, on two instances.
- The literature check could not use Google Scholar.

## 7. What remains open

- The middle lemma for general $r$, which is equivalent to optimality of $\frac{f+2}{k-f}$ for
  even $f$. Proved for $r=1$ (Theorem B). The first open case is $r=2$, i.e. $k=2f+4$, with conjectured value $\frac{f+2}{f+4}$ (for example $2/3$ at $f=2,k=8$).
- An explicit quantitative improvement of the lower bound for even $f$.
- The regime $f\ge k/2-1$ (not attacked here). There, for example at $(k,f)=(5,2)$, the
  Chinese-postman strategy ($2(f+1)/k=1.2$) beats the three-group formula ($4/3$), so the
  answer has a different shape.
