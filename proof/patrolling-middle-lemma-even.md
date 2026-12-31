# The middle lemma for even m: the case m = 2 (f = 4, k = 12, K = 5)

Parent reports (all refereed):
- `proof/patrolling-faulty-even-f.md`: the reduction to the middle lemma;
- `proof/patrolling-middle-lemma-r2.md`: Lemma T, Theorem D, facts (0a)–(0d);
- `proof/patrolling-middle-lemma-general.md`: Theorem O (odd m), Theorem E, and the even-m
  partial results of §4.4.

Code: `search/patrolling-faulty/middle_even/` (mine) and `search/patrolling-faulty/middle_even/sub/`
(the higher-effort subagent's scripts and working notes `sub/notes.md`).

**Refereed:** `proof/patrolling-middle-lemma-even-review.md` (scripts in
`search/patrolling-faulty/middle_even/review/`). The referee accepts:
- Lemma A (about 92 %);
- Theorem N (about 85 %);
- Theorem F with Corollaries F1 and F2 (about 85 %);
- Theorem G (about 88 %).

The referee found no error that affects a stated result.

**Corrections applied** (from that review):
- **A1.** Lemma A now says that simultaneous last visits are excluded.
- **A2.** Lemma A now treats a parked token (an infinite segment).
- **M1.** In (M), "exactly" now reads "at most", which is the direction the proof uses.
- **F1.** The values of the unrepaired long-double charge are corrected: about $-0.46$
  unscaled at $\mu_G$, $s=1/4$; about $-0.50$ to $-0.55$ scaled; down to about $-0.7$ as
  $s\to0$. The conclusions are unchanged.
- **F2.** Corollary F2 now carries the identity
  $\frac{\mu+s}{\mu}(2D-1+\frac s{\mu+s})=2D-1+\frac{2sD}{\mu}$, says that long bounces satisfy
  $\varphi\ge2D-1$, and says that $\sigma$ is a liminf over horizons.
- **G1.** In Theorem G the factor $0.61$ is now $0.6$.
- **Minor:**
  - the boundary loss in Theorem N, Step 5, is $3(1-\varepsilon)$;
  - Corollary F1 states $\eta\le1/8$ and $\mu\ge3-3.72\eta$;
  - the Claim's bound for $Y_{i+9}$ in the second case is given as a separate computation.
- The referee's independent checks are cited in §5.

## 0. Status in one paragraph

**Not closed.** For $f=4$, $k=12$ the conjectured optimum $\Lambda^4_{12}=3/4$ (scaled: $\mu\ge3$)
is still open. We prove:

- **A new general lower bound (Theorem G).** For every schedule, $\mu\ge\mu_G=\frac{21+\sqrt{401}}{16}=2.56406\ldots$
  This improves the area bound $2.5$. In original units, with Lemma T and the reduction,
  $$\Lambda^4_{12}\ \ge\ \frac{21+\sqrt{401}}{37+\sqrt{401}}=0.71942\ldots,$$
  above the published $5/7=0.71429$. The target is $3/4$.
- **$\mu\ge3$ for two large classes of schedules:**
  - *Theorem N:* when, from some time on, no bounce reaches the midpoint (every bounce has
    depth $<1/2$). Waits, wiggles and shallow bounces of any depth are allowed. This covers
    the mirrored alternation (tight family 1).
  - *Corollary F1:* when, from some time on, the depths of the shallow bounces tend to 0. In
    particular this holds when every late bounce has depth $\ge1/2$, of any depths. This
    covers tight family 2 at $h=1/2$.
- **Structure of a possible counterexample.** It must have, infinitely often, both deep
  bounces (depth $\ge1/2$) and shallow bounces of depth bounded away from 0. Their
  "surcharges" $2D-1$ must not balance (Corollary F2).

Both tight families are handled sharply: each inequality used is an equality on them.

**Confidence** (the referee's figures):
- Lemma A: about 92 %.
- Theorem N: about 85 %.
- Theorem F (with the correction of §4.3) and Corollaries F1, F2: about 85 %.
- Theorem G: about 88 %. It depends only on Theorem F at $a=a'=1/8$ and on (M).

The proofs were found by a higher-effort subagent. I re-derived each one and found one gap in
Theorem F: long double bounces were not accounted for. It is repaired in §4.3. The repair is
needed for Corollary F1, but not for Theorem G.

## 1. The model

The model is the paper's (Czyzowicz, Gąsieniec, Kosowski, Kranakis, Krizanc, Taleb,
Algorithmica 79 (2017)), as in the parent reports:
- $k$ robots of speed at most 1 patrol $[0,1]$, and the strategy is fixed in advance;
- at most $f$ robots are unreliable: they move as planned, but their visits do not count;
- the idle time is the longest wait of any point for a reliable visit, against an adversary
  that knows the strategy;
- equivalently, every point needs $f+1$ distinct visitors in every window of length $\mu'$, for
  every $\mu'>\mu$.

Here $f=4$, $k=2f+4=12$, $r=2$ robots fit in the middle interval, and $K=f+1=5=2m+1$ with
$m=2$.

**The scaled middle lemma** (via Lemma T and the reduction). Two 1-Lipschitz paths
$V_1,V_2:[T_0,\infty)\to[0,1]$ (the virtual robots) are given. A segment is the closure of a
component of $\{t:V_i(t)\in(0,1)\}$:
- a crossing $X$ (from 0 to 1) or $Y$ (from 1 to 0);
- a left bounce (from 0 back to 0) or a right bounce (from 1 back to 1).

The depth $D$ of a bounce is how far it gets from its side. A bounce is **deep** if
$D\ge1/2$ and **shallow** if $D<1/2$.

Hypothesis (H3'): every level $b\in[\delta',1-\delta']$ has at least 5 distinct visiting
segments in every window of length $\mu$, where $\delta'$ may be chosen after $\mu$ (G1′ of
the general review). The claim is $\mu\ge3$. A scaled bound $\mu_s\ge c$ gives
$\Lambda\ge c/(1+c)$, and $c=3$ gives $3/4$.

Notation: $f_b(S)$ and $l_b(S)$ are the first and last visits of level $b$ by segment $S$.
A turn at $b$ is the time between consecutive $b$-visiting segments of one robot. It lasts at
least $2d(b,\text{side})$ plus the bounces inside it (fact 0c). A bounce through $b$ hovers
for at least $2(D-d(b,\text{side}))$ (fact G2).

**The two tight families at $\mu=3$:**
1. The mirrored alternation: $V_1=X,Y,X,\dots$ back to back, $V_2=1-V_1$. It is tight only
   at levels near 0 and 1, and at $1/2$. Each level gets 2 segments per unit time.
2. $V_1=X,R(h),Y,L(1-h),X,Y$ (period 6), with $V_2$ equal to $V_1$ shifted by 3. My
   `profile.py` shows that it is tight at **every** level ($\mu_b=3$ for all $b$, $h=0.3,0.5,0.7$).
   Every level gets exactly $5/3=5/\mu$ segments per unit time, so there is no slack at all.

Two consequences for any proof:
- A pure time average at one level cannot work, because of family 1.
- A pure clustering argument cannot work, because of family 2.

## 2. The literature

The literature check is in the parent reports. Their verdict: no published improvement of
either bound for even $f$, nothing on $k=2f+4$, confidence about 85 %. I repeated an extended
web search on 22 October 2026 (fault-tolerant, unreliable or faulty patrolling of a segment,
even $f$, lower bound). It found only the known papers:
- Czyzowicz et al., ISAAC 2015 / Algorithmica 2017;
- the high-priority-segment patrolling papers (TCS 2022, arXiv 1910.01250), which have no
  faults.

| paper | model | result | answers the question? |
|---|---|---|---|
| Czyzowicz et al., Algorithmica 79 (2017) | as in §1 | $\frac57\le\Lambda^4_{12}\le\frac34$ (Thms 1, 2) | source; even $f$ open |
| Taleb, PhD thesis, Carleton 2016 | same | repeats the paper | no |
| Morales-Ponce et al., TCS 2022 (arXiv 1910.01250) | no faults, priority segments | optimal idle times | no: no faults |
| other forward citations (about 32 in Semantic Scholar) | faulty search, evacuation, etc. | — | no |

**Verdict.** Nothing improves $5/7$ for $f=4$, $k=12$. Theorem G is new as far as we know.
Confidence about 85 %.

**Not accessed:** Google Scholar's cited-by list, and the 2019 survey chapter (as before).

## 3. Method

1. Rigidity at level $1/2$ (Lemma 3′) is sharpened to an alternation lemma with an exact waste
   inequality (Lemma A).
2. For schedules without deep bounces, a window anchored after an L-pair of turns forces a
   shallow bounce of controlled depth into the second robot's turn. The second robot then
   falls behind the first by $2\varepsilon$ per pair, which Lemma A forbids (Theorem N).
3. A two-level count at a bottom level $a$ and a top level $1-a'$ combines Theorem E's parity
   count with a time budget. It charges each bounce its surcharge $2D-1$ (Theorem F). Adding a
   multiple of the averaged level-$1/2$ count (M) gives an explicit bound (Theorem G).
4. Search for counterexamples with the exact evaluator `middle_general/vev.c`. This includes
   lanes with unequal periods, a class no earlier search covered.

## 4. Results

Throughout, suppose $\mu=3-\varepsilon$ with $\varepsilon>0$, and choose $\delta'<\varepsilon/2$.
By the area bound, $\mu\ge5/2$.

### 4.1 Lemma A (level 1/2 alternates)

**Parked tokens (A2).** First, both robots have infinitely many late segments. Suppose a
robot is eventually parked inside $(0,1)$, in one infinite segment. Then it gives at most 1
visitor per window at level $1/2$. The other robot gives at most 3, since a turn at $1/2$ costs
at least 1 and $q$ visitors need $q-1$ turns, so $q-1<\mu<3$. That makes $4<5$ visitors, a
contradiction.

List the late last visits of level $1/2$ by both robots in time order, $x_0<x_1<\dots$. Ties
are excluded (A1): two simultaneous last visits would give $Q$ two last visits less than 1
apart, against the argument of (i). Let
$e_j$ be the excess over 1 of the turn after $x_j$, and $h_j$ the hover of the visitor
ending at $x_j$. Put $\omega_j=e_j+h_{j+2}$, so that $x_{j+2}=x_j+1+\omega_j$ when $x_j$ and
$x_{j+2}$ belong to the same robot. Then:
- (i) consecutive $x_j$ belong to different robots;
- (ii) $\varepsilon\le d_j:=x_{j+1}-x_j\le1-\varepsilon$;
- (iii) for every late $j$,
  $$d_j+e_{j+1}+h_{j+3}+e_{j+3}\le1-\varepsilon.\tag{$*$}$$

*Proof.* At $1/2$ every turn costs at least 1.
- In a window, a robot with $q$ visitors has $q-1$ turns of total length $<\mu<3$, so
  $q\le3$.
- Anchored at a last visit $x$ of robot $P$, robot $P$ has at most 2 visitors in
  $(x,x+\mu]$, so the other robot $Q$ has exactly 3, say $U_1,U_2,U_3$.
- From $f(U_3)-l(U_1)\ge2$ we get $l(U_1)\le x+1-\varepsilon$: $Q$ has a last visit in
  $(x,x+1-\varepsilon]$.
- (i) Suppose $Q$ had two last visits $l<l'$ between consecutive last visits $x<x'$ of $P$.
  Then $l'\ge l+1$, and $P$'s next last visit after $l$ is $x'>l+1-\varepsilon$. That
  contradicts the previous point applied with anchor $l$.
- (ii) The upper bound is the previous point. For the lower bound,
  $d_j\ge(x_{j+1}-x_{j-1})-d_{j-1}\ge1-(1-\varepsilon)$.
- (iii) By (i), $Q$'s three visitors in the window anchored at $x_j$ are the segments ending
  at $x_{j+1},x_{j+3},x_{j+5}$. Their condition $f_{j+5}\le x_j+\mu$ reads
  $x_{j+1}+2+e_{j+1}+h_{j+3}+e_{j+3}\le x_j+3-\varepsilon$. ∎

Applied at $j-1$, $(*)$ gives $\omega_j\le1-\varepsilon-d_{j-1}$.

### 4.2 Theorem N (no deep bounces): $\mu\ge3$

**Theorem N.** If, from some time on, every bounce of $V_1,V_2$ has depth $<1/2$, then
$\mu\ge3$.

*Proof.*

**1. The pattern of sides.**
- Every late $1/2$-visitor is a crossing. So each robot's turns at $1/2$ alternate between L
  and R, and by Lemma A(i), $\sigma_{j+2}=\lnot\sigma_j$ for the sides $\sigma_j$.
- In merged order the sides therefore run $\dots LLRRLLRR\dots$.
- Name the robots so that robot $A$ owns the first turn of every pair, and robot $B$ the
  second.

**2. Late a-visits.** Fix a level $a\in[\delta',1/2)$.
- During an L-turn $j$, the a-visiting segments are the descending $Y_j$, the left bounces of
  depth at least $a$ inside the turn (there are $v_j(a)$ of them), and the ascending $X_j$.
- R-turns contain no a-visit.
- After its last a-visit, $X_j$ still has to reach $1/2$, so
  $$\beta'_j:=l_a(X_j)\le x_j+\tfrac12+a+\omega_j.\tag{1}$$
- $f_a(Y_j)\ge f_{1/2}(Y_j)+\frac12-a$.

**3. Claim.** For a late L-pair $(i,i+1)$, put $\beta=\max(\beta'_i,\beta'_{i+1})$. The
window $(\beta,\beta+\mu]$ has at most $4+v_{i+4}(a)+v_{i+5}(a)$ a-visitors, unless
$$2a\ge2\varepsilon+e_{i+3}+\omega_i+\omega_{i+2}+\omega_{i+4}+e_{i+6}.\tag{$\Gamma$}$$
- The pair $(i,i+1)$ contributes nothing after $\beta$, and the R-pair contributes nothing.
- The next L-pair contributes at most its four crossings and $v_{i+4}+v_{i+5}$ bounces.
- For the L-pair $(i+8,i+9)$, use $f_{i+8}=x_i+4+\omega_i+\omega_{i+2}+\omega_{i+4}+e_{i+6}$.
  - If $\beta=\beta'_i$: by (1), $f_a(Y_{i+8})-(\beta+\mu)\ge1+\varepsilon-2a>0$. With
    $\omega_i\le1-\varepsilon-d_{i-1}$ and $d_{i-1}+d_i\ge1$, also
    $f_a(Y_{i+9})-(\beta+\mu)\ge1+2\varepsilon-2a>0$.
  - If $\beta=\beta'_{i+1}$: $(*)$ at $i$ gives $d_i+\omega_{i+1}\le1-\varepsilon-e_{i+3}$.
    Then $f_a(Y_{i+8})-(\beta+\mu)\ge2\varepsilon-2a+e_{i+3}+\omega_i+\omega_{i+2}+\omega_{i+4}+e_{i+6}$,
    which is positive unless $(\Gamma)$ holds. For $Y_{i+9}$ the computation is a separate one,
    and easier: $f_a(Y_{i+9})\ge x_{i+1}+\frac92-a+\omega_{i+1}+\dots$ and
    $\beta+\mu\le x_{i+1}+\frac72-\varepsilon+a+\omega_{i+1}$, so
    $f_a(Y_{i+9})-(\beta+\mu)\ge1+\varepsilon-2a>0$.
- Later pairs arrive later still.

**4. The deepest bounce of a pair lies in B's turn.**
- Let $H$ be the largest depth of a left bounce in turns $i+4$ and $i+5$. It is attained:
  only finitely many bounces deeper than $\delta'$ fit in a turn.
- For $a\in(\max(H,\delta'),1/2)$ there is no such bounce at level $a$, so (H3') forces
  $(\Gamma)$. Its right side does not depend on $a$.
- Let $a\downarrow\max(H,\delta')$. Since $\delta'<\varepsilon$, this gives $H>\delta'$ and
  $$2H\ge2\varepsilon+\omega_i+\omega_{i+2}+\omega_{i+4}.$$
- If that bounce were in $A$'s turn $i+4$, then $\omega_{i+4}\ge2H$, a contradiction. So it
  is in $B$'s turn $i+5$, and $e_{i+5}\ge2H$.
- R-pairs follow by the mirror image $x\mapsto1-x$.

**5. B falls behind.**
- Over $n$ consecutive pairs, summing the last step gives
  $\sum_B\omega\ge2\varepsilon n+3\sum_A\omega-3(1-\varepsilon)$. Only the last two
  A-indices lose occurrences, two and one; the notes' $6(1-\varepsilon)$ is conservative.
- But $\sum_B\omega-\sum_A\omega=d_{\text{end}}-d_{\text{start}}\le1-2\varepsilon$, because
  each robot's turns tile time.
- Hence $n\le(4-5\varepsilon)/(2\varepsilon)<2/\varepsilon$, while the pairs go on forever. ∎

*Remarks.*
- Waits, wiggles and accumulating touches enter only as non-negative $e_j$ and $h_j$.
- (H3') is used only at levels in $[\delta',1/2)$, their mirror images, and $1/2$.
- Family 1 meets every step with equality at $\varepsilon=0$.

### 4.3 Theorem F (the two-level count), with a correction

Fix a bottom level $a$ and a top level $c=1-a'$, with $a,a'\in[\delta',1/4]$, and put
$s=a+a'$.

**Events.** The events are the L-turns at $a$ and the R-turns at $c$ of both robots.
- For an event $e$, $s_e$ is the last visit of the arriving segment, at the event's level.
- Its departing segment is either a crossing, or a **visible** bounce: a left bounce of depth
  at least $a$, or a right bounce of depth at least $a'$.
- A visible left bounce with $D\ge c$ (or a visible right bounce with $D\ge1-a$) visits both
  levels; it is called **double**.

**Theorem F.** For $\mu=3-\varepsilon$, averaged per window of length $\mu$ over long
horizons,
$$2\mu-6+2s\ \ge\ \frac{\mu+s}{\mu}\ \overline{\Bigl[\sum_{\text{visible non-double}}\varphi+\sum_{\text{double}}\varphi_2\Bigr]},$$
with these contributions:
- $\varphi\ge2D-1+\frac{s}{\mu+s}$ for a visible non-double bounce whose event interval has
  length $\ell\le\mu$, and $\varphi\ge0$ when $\ell>\mu$;
- $\varphi_2\ge2\,\mathrm{lvl}-2s\kappa_3\ge-2s$, where
  $\kappa_3=\frac{\mu+s-1}{\mu+s}$ and lvl is $a$ or $a'$ according to the bounce's side;
- invisible bounces, waits and wiggles contribute at least 0.

*Proof.* The proof is the subagent's (`sub/notes.md` §4.2). I re-derived every step.

**(a) Event costs.** Each robot's consecutive events tile its time, with
$\mathrm{cost}(e)=s_{\text{next}(e)}-s_e$. Write $A_e$ for the turn, and $B_e,C_e$ for the
departing crossing's hovers at the two levels.
- A crossing departure costs at least $(1-s)+A_e+(B_e+C_e)/2$. The factor $1/2$ covers a
  crossing that wiggles between the two levels.
- A visible non-double bounce costs at least $A_e+2(D-\mathrm{lvl})\ge2D$.
- A double bounce costs at least $A_e+2(1-s)+\mathrm{hov}$, where hov is its hover at the far
  level.

**(b) The count at $a$, for a window $W=(t,t+\mu]$:**
$$\#\text{visitors}\le2n_a(W)+z_a(t)+y_a(t+\mu)+rb_a(W)+\mathrm{long}_a(t),$$
where:
- $n_a(W)$ counts the events with $s_e\in W$;
- $z_a(t)$ counts the robots in an L-zone $[s_e,l_a(X))$ at time $t$;
- $y_a(t+\mu)$ counts the robots hovering at $a$ inside a $Y$ at time $t+\mu$;
- $rb_a(W)$ counts the double right bounces through $a$ that visit $a$ during $W$;
- $\mathrm{long}_a$ counts the left bounces $L$ whose entry event has $s_e\le t$ and with
  $l_a(L)>t+\mu$.

Each visitor is mapped to an event: a $Y$ or a left bounce to its exit event, an $X$ to its
entry event. The mirror image gives the count at $c$. With 5 visitors at each level,
$n_a+n_c\ge6-(\text{boundary terms})$, because $\lceil(5-k)/2\rceil\ge3-k$.

**(c) Averaging over a random tiling.** The boundary terms average to (time measures)$/\mu$.
Combining with the time budget $\sum\mathrm{cost}\le2(J+1)\mu$ gives the inequality, with
each bounce charged as listed.

**Correction (gap found in refereeing; mine).** The notes bound $\mathrm{long}_a(t)$ by
"the robot lies in $[s_e,l_a(L))$ at time $t$", and charge $\ell/\mu$ per long bounce. For a
*double* bounce that is long ($\ell>\mu$) this charge was not accounted for. With it, the
coefficient of such a bounce is
$\frac{(\mu+s-2)\ell-2\mu+2-2s+2\,\mathrm{lvl}}{\mu+s}$. At $\ell\downarrow\mu$ this is about
$-0.46$ for $s=1/4$, $\mu=\mu_G$ (about $-0.50$ to $-0.55$ after scaling by
$(\mu+s)/\mu$), and down to about $-0.7$ as $s\to0$, $\mu=5/2$, not $\ge-2s$ (values from the
review, F1). That breaks Corollary F1,
though not Theorem G (see §4.5).

*Repair.* The term is non-zero only when $s_e\le t$ and $l_a(L)>t+\mu$, that is, for
$t\in[s_e,\,s_e+\ell-\mu)$. So its average is $(\ell-\mu)^+/\mu$, not $\ell/\mu$. With this
charge:
- a long double bounce gets
  $$2\,\mathrm{lvl}-2s\kappa_3+\kappa_3(\ell-2\,\mathrm{lvl}-2+2s)-\frac{\ell-\mu}{\mu+s};$$
- this expression increases in $\ell$, because $\kappa_3-\frac1{\mu+s}=\frac{\mu+s-2}{\mu+s}\ge0$;
- at $\ell=\mu$ it is at least $2\,\mathrm{lvl}-2s\kappa_3$, since
  $\mu-2+2s-2\,\mathrm{lvl}\ge0$.

So $\varphi_2\ge2\,\mathrm{lvl}-2s\kappa_3$ holds for every double bounce, long or not. For
a long non-double bounce the coefficient becomes $\kappa_3\ell\ge0$. Theorem F holds as
stated. ∎

*Sanity checks.*
- Family 1 gives $\mu\ge3-s$.
- On family 2, the surcharges of $R(h)$ and $L(1-h)$ cancel exactly, $(2h-1)+(1-2h)=0$, and
  the bound is tight as $s\to0$.
- `sub/check_F_fam2.py` evaluates both sides of (F) on family 2 for $h=0.1,\dots,0.9$ and all
  $(a,a')$ on a grid. It finds no violation, and the minimal slack is 0.

**Corollary F1.** Let $\eta\in[\delta',1/8]$. If, from some time on, no bounce has depth in
$[\eta,1/2)$, then $\mu\ge3-3.72\eta$. (The notes also write $3-4\eta$ and $3-7\eta$; the
constant $3.72$ is the one checked.) Hence $\mu\ge3$ when the late shallow depths tend to 0, and in particular
when every late bounce is deep.

*Proof.* Take $a=a'=\eta$ and $\delta'<\eta$.
- Shallow bounces are then invisible.
- Deep non-double bounces have $\varphi\ge0$.
- Double bounces have $\varphi_2\ge2\eta(1-2\kappa_3)\ge-0.77\eta$, and there are at most
  $3.43$ of them per window, since each lasts at least $2(1-\eta)$.
- So $2\mu-6+4\eta\ge-1.3\cdot2.64\,\eta$. ∎

**Corollary F2.** $\mu\ge3+\frac12\limsup_{a\to0}\sigma(a)$, where $\sigma(a)$ is the
average per window of $\sum(2D-1)$ over the visible non-double bounces at levels $(a,a)$. Here $\sigma$ is a liminf over horizons. So $\mu\ge3$ whenever the surcharges balance on
average, as they do in family 2.

Two lines justify this (F2):
- For a non-long bounce,
  $\frac{\mu+s}{\mu}\bigl(2D-1+\frac s{\mu+s}\bigr)=2D-1+\frac{2sD}{\mu}\ge2D-1$, so a negative
  $\sigma$ is not amplified by the factor $(\mu+s)/\mu$.
- A long bounce has $\varphi\ge\kappa_3\ell\ge0.6\cdot2.5>1\ge2D-1$. So long bounces also
  satisfy $\varphi\ge2D-1$, and need no special treatment.

### 4.4 The averaged level-1/2 count (M)

At level $1/2$,
$$\#\text{visitors}(W)\le\#\{\text{turns starting in }W\}+\#\{\text{robots hovering at }1/2\text{ at }t+\mu\}.$$
This is an inequality (M1): a deep bounce with $f\le t$ and $l>t+\mu$ that is away from $1/2$
during $W$ is counted as hovering but is not a visitor. This is the direction the proof uses. Turns cost $1+\text{excess}$. A shallow bounce adds $2D$ to the excess of its turn,
and a deep bounce is a $1/2$-visitor whose hover is at least $2D-1$. Averaging as in §4.3:
$$2\mu-5\ \ge\ \overline{\textstyle\sum_{\text{shallow}}2D+(1-\frac1\mu)\sum_{\text{deep}}\mathrm{hov}_{1/2}}.\tag{M}$$
I re-derived this.

### 4.5 Theorem G (a bound for every schedule)

**Theorem G.** $\mu\ge\mu_G=\frac{21+\sqrt{401}}{16}=2.564060\ldots$ Consequently
$\Lambda^4_{12}\ge\frac{21+\sqrt{401}}{37+\sqrt{401}}=0.719421\ldots$

*Proof.* Take (F) at $a=a'=1/8$ (so $s=1/4$), add $\lambda=3-\frac1{4\mu}$ times (M), and check
that each bounce's total coefficient $\Phi\ge0$:
- **Shallow invisible ($D<1/8$):** both parts are $\ge0$.
- **Shallow visible, not long ($D\in[1/8,1/2)$):** $\Phi\ge[(\mu+s)(2D-1)+s]/\mu+2\lambda D$.
  This increases in $D$, and at $D=1/8$ it is $\ge0$ exactly when
  $\lambda\ge3-\frac1{4\mu}$.
- **Shallow visible, long:** $\varphi\ge0$.
- **Deep non-double:** $\varphi\ge2D-1\ge0$, and the (M) part is $\ge0$.
- **Double ($D\ge7/8$):** $\frac{\mu+s}{\mu}\varphi_2\ge\frac s\mu(2-\mu-s)\ge-0.08$, while
  $\lambda(1-\frac1\mu)(2D-1)\ge2.9\cdot0.6\cdot0.75=1.305$ for $\mu\in[5/2,\mu_G)$.
  - This holds even under the uncorrected charge for long doubles, at worst about $-0.55$
    after scaling (F1): $-0.55+1.305>0$. So Theorem G does not depend on the correction.

So $(2\mu-\tfrac{11}2)+(3-\tfrac1{4\mu})(2\mu-5)\ge0$, that is, $32\mu^2-84\mu+5\ge0$. This
fails for $5/2\le\mu<\frac{84+\sqrt{6416}}{64}=\mu_G$. Scaling gives
$\Lambda\ge\mu_G/(1+\mu_G)$. ∎

**The limit of the method.** The subagent solved an LP over all the averaged inequalities
(F at every pair of levels on a grid, (M), and Lemma 3′). Its optimum is $2.6228$, or
$2.7495$ when shallow bounces are confined to one side. These are floating-point values on a
grid and are not certified. The LP's adversary spreads shallow bounces over depths up to
about $0.31$. So averaged inequalities alone cannot reach 3. A full proof needs non-averaged
structure, of the kind used in Theorem N.

### 4.6 Proposition P (family 2's local pattern) — not re-derived

The subagent also claims (`sub/notes.md` §5b) that, when $\varepsilon>0$, the merged sides at
level $1/2$ cannot run $RR\,|\,LLL\,|\,RR\,|\,LL(L)$, where the triple carries a deep bounce.
This is family 2's pattern, so the claim would explain why family 2 dies for $\varepsilon>0$.
The argument is a coverage step ($H_R+D_P\ge1$) followed by three instances of $(*)$. I have
**not** re-derived its reach computations, and it covers only this one pattern. It is
recorded as a claim, not a result (subagent's confidence about 80 %).

## 5. Computer checks

These ran on one core. Mine took about 3 CPU-minutes; the subagent's took about 2.1.

| script | what | result |
|---|---|---|
| `middle_even/profile.py` | per-level profile of family 2, $h=0.3,0.5,0.7$ | $\mu_b=3.000$ at **every** level |
| `middle_even/ratio_search.py` (2 seeds, 180 s) | two lanes with **unequal** periods in ratio $1{:}2$, $2{:}3$, $1{:}3$, $3{:}4$ or $3{:}5$; random waypoints and waits; local search; re-evaluated with 400 levels | about 20,700 patterns, min **3.0007**, which is two alternations; nothing below 3 |
| `sub/shallow_search.py` | lanes with shallow bounces only | converges to family 1 (3.000004) |
| `sub/shallow_forced.py` | shallow bounces forced to depth $\ge0.05$ | min 3.076 |
| `sub/scan_xryl.py`, `profile_xyl.py`, `waits.py` | structured bounce and wait families | all above 3 |
| `sub/check_F_fam2.py` | Theorem F on family 2, all $(a,a')$ on a grid | no violation; slack 0 |
| `sub/lp_bound*.py`, `lp_dual.py` | the LP of §4.5 | 2.6228 (two sides), 2.7495 (one side) |

**The referee's independent checks** (`middle_even/review/`, own evaluator `rev.py` written
from scratch, about 8.5 CPU-minutes):
- `fm_check.py A`: Lemma A (i), (ii) and (*) at level $1/2$. About $9\times10^5$ evaluations,
  no violation; (*) is attained (slack $0$ to $10^{-14}$).
- `fm_check.py F`: Theorem F with the per-bounce coefficients computed from the path, at
  $(a,a')=(1/8,1/8),(0.05,0.2),(0.05,0.05)$. About $1.5\times10^6$ evaluations, no violation;
  family 1 is tight, and family 2's slack tends to 0 as $s\to0$ (`fam_fm.py`).
- `fm_check.py M`: (M). About $9\times10^5$ evaluations, no violation (minimum slack
  $5\times10^{-5}$).
- `search.py g3`: the three-level form of Theorem G ($\max(\mu_{1/8},\mu_{1/2},\mu_{7/8})\ge\mu_G$).
  About $10^6$ evaluations, minimum $2.875$, consistent with G.
- Calibration: family 1 gives 3 and family 2 gives $3.000$ at every level. Nothing went below 3
  in the referee's searches.

All my evaluations use the exact evaluator `middle_general/vev.c`, in which every segment of
every period is a distinct visitor. Together with the earlier searches (`middle_general/`
and its review), nothing has ever gone below $m+1=3$ for $K=5$.

## 6. Caveats

- **Refereed once** (`proof/patrolling-middle-lemma-even-review.md`). Theorems N and F were
  found by a subagent and re-derived by me. I found and repaired one gap in F (§4.3), and the
  referee confirmed the repair. The delicate steps are:
  - the Claim in Theorem N, with its two reach computations;
  - the cost bound for crossings that wiggle;
  - the long and double bookkeeping in Theorem F.
- Theorem G's value is modest: $0.71942$ against $0.71429$.
- Everything is in the token model. For $\Lambda^4_{12}$ it also rests on Lemma T and on the
  reduction, both refereed. "No deep bounces" in Theorem N refers to the virtual robots, that
  is, to returning sub-excursions of real robots into the middle interval.
- The LP numbers are not certified, and Proposition P has not been checked.

## 7. What remains open

- **$\mu\ge3$ for $K=5$**, that is, $\Lambda^4_{12}=3/4$. By Theorem N and Corollaries F1–F2,
  a counterexample (or the missing case of a proof) needs, infinitely often:
  - deep bounces, to swap the roles of the two robots, at least every $2/\varepsilon$
    pairs of turns at level $1/2$;
  - shallow bounces of depth at least $\varepsilon$ in almost every pair, with an uncompensated
    surcharge.

  The suggested route (`sub/notes.md` §6) is to classify the local patterns of turn sides at
  level $1/2$ and close each one by coverage plus $(*)$, or by a time balance. The patterns
  are singletons, blocks of 4 or more, pairs next to triples, and deep bounces of depth near 1.
  Each pattern is a linear feasibility question. This looks finite but sizable, and probably
  computer-assisted.
- Certify the LP value $2.6228$ (exact piecewise-linear check), which would give
  $\Lambda^4_{12}\ge0.7240$.
- Larger even $m$ ($f=8,12,\dots$). Lemma A, Theorem N and Theorem F generalise in form, but
  the constants were worked out only for $m=2$.
