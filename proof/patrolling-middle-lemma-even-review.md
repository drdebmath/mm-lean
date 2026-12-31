# Referee report: the middle lemma for even m, case m = 2 (f = 4, k = 12, K = 5)

Report refereed: `proof/patrolling-middle-lemma-even.md`. I also read the working notes
`search/patrolling-faulty/middle_even/sub/notes.md`. Background, already refereed:
`proof/patrolling-middle-lemma-r2.md` (Lemma T, (0a)–(0d), G2), `proof/patrolling-middle-lemma-general.md`
(G1′, the area bound, Lemma 3′, Theorem E) and their reviews.

My scripts are in `search/patrolling-faulty/middle_even/review/`. They use my own evaluator `rev.py`,
written from scratch; it does not use `vev.c` or `vev.py`. In total they used about 8.5 CPU-minutes on
one core.

## 0. Verdict per claim

| claim | verdict |
|---|---|
| Lemma A (i), (ii), (iii) = (*) | **Correct.** I re-derived every line. Two small omissions (A1, A2). |
| Theorem N | **Correct.** I re-derived Steps 1–5, including both reach computations of the Claim. Its constant is conservative (N1). |
| Theorem F (with the repair of §4.3) | **Correct.** I re-derived (a)–(e). The repair $(\ell-\mu)^+/\mu$ is right, and so is its algebra. |
| The uncorrected charge for long doubles | It really is negative, so the gap was real. The number quoted for it is off (F1). |
| Corollary F1 | **Correct**, given the repair. Constants checked: $\mu\ge3-3.72\eta$ for $\eta\le1/8$. |
| Corollary F2 | **Correct.** The factor $(\mu+s)/\mu$ is harmless, which needs one line of justification (F2). |
| (M) | **Correct.** "Exactly" should read "at most" (M1); that is the direction the proof uses. |
| Theorem G: certificate and algebra | **Correct, verified exactly.** $\mu_G=\frac{21+\sqrt{401}}{16}$. One numerical slip that does not matter (G1). |
| Theorem G does not need the repair | **True.** Even the uncorrected long-double coefficient is far above the threshold (G2). |
| Scaling: $\Lambda^4_{12}\ge\frac{21+\sqrt{401}}{37+\sqrt{401}}=\frac{47+2\sqrt{401}}{121}=0.719421\ldots>5/7$ | **Correct.** It is conditional on Lemma T and the reduction, as stated. |
| Proposition P | Not claimed, so not refereed. |

**Overall.** I find no error that affects a stated result. My confidence is about 92 % for Lemma A,
85 % for Theorem N, 85 % for Theorem F with Corollaries F1 and F2, and 88 % for Theorem G. Theorem G
needs only (F) at $a=a'=1/8$ and (M), so it is somewhat safer than F in general. The "not refereed"
banner can be replaced by a pointer to this review.

## 1. Lemma A

- **Count per robot.** For $q\ge2$ visitors in $(t,t+\mu]$, we have $t<l(S_1)<f(S_q)\le t+\mu$.
  Each turn at $1/2$ lasts at least 1, so $q-1<\mu<3$ and $q\le3$. In the window anchored at $x$,
  $f(S_p)-x\ge p$, so $p\le2$ and $Q$ has exactly 3 visitors. Since $f(U_3)-l(U_1)\ge2$,
  $l(U_1)\le x+1-\varepsilon$. ✓
- **(i).** The argument is correct. Simultaneous last visits are also excluded, because they would
  give $Q$ two last visits less than 1 apart. The report writes $x_0<x_1<\dots$ without saying
  this (**A1**, cosmetic).
- **(ii).** ✓
- **(iii).** $U_1,U_2,U_3$ are the segments ending at $x_{j+1},x_{j+3},x_{j+5}$. The segment ending
  at $x_{j-1}$ has no visit after $x_j$, and $x_{j+1}\in(x_j,x_j+1-\varepsilon]$. Then
  $f_{j+5}=x_{j+1}+2+e_{j+1}+h_{j+3}+e_{j+3}$, which gives (*). (*) at $j-1$ gives
  $\omega_j\le1-\varepsilon-d_{j-1}-e_{j+2}$. ✓
- **Use of Lemma T.** Lemma A needs (H3′) only at level $1/2$, in half-open windows (fact (0b)),
  with 1-Lipschitz paths whose consecutive segments are separated by touches of $\{0,1\}$. All of
  this holds for the truncated tokens of Lemma T with $\delta'<1/2$ (G1′). One case is missing
  (**A2**). Lemma T allows an infinite segment, that is, a parked token. The report's proof
  silently assumes that both robots have infinitely many late last visits. Notes §1 handles the
  parked case: such a robot gives at most 1 visitor per window and the other at most 3, which is
  fewer than 5. Copy that sentence into §4.1.
- **Test.** `fm_check.py A` searched for schedules with $\mu_{1/2}<3$, evaluated at level $1/2$
  only, and checked (i), (ii) and (*) at every late index. Over about $9\times10^5$ evaluations
  there was no violation. The minimum slack of (*) is $0$ up to $10^{-14}$, so (*) is attained.

## 2. Theorem N

- **Step 1.** $\sigma_{j+2}=\lnot\sigma_j$. Both phases give $\dots LLRR\dots$, and the first
  indices of all pairs have the same parity, so they belong to one robot $A$. ✓
- **Step 2.** In (1), $X_j$ never returns to $1/2$ after $x_{j+2}$, so $l_a(X_j)<x_{j+2}$ and it
  then still has to climb $1/2-a$. ✓ $f_a(Y_j)\ge f_{1/2}(Y_j)+\tfrac12-a$. ✓ R-turns have no
  $a$-visits. ✓
- **Step 3 (the Claim).** I recomputed both reach bounds line by line:
  - Case $\beta=\beta'_i$:
    - $f_a(Y_{i+8})-\beta-\mu\ge1+\varepsilon-2a+\omega_{i+2}+\omega_{i+4}+e_{i+6}$;
    - $f_a(Y_{i+9})-\beta-\mu\ge d_i+1+\varepsilon-2a-\omega_i\ge d_{i-1}+d_i+2\varepsilon-2a\ge1+2\varepsilon-2a$.
  - Case $\beta=\beta'_{i+1}$:
    - $f_a(Y_{i+8})-\beta-\mu\ge1+\varepsilon-2a-(d_i+\omega_{i+1})+\omega_i+\omega_{i+2}+\omega_{i+4}+e_{i+6}$;
      by (*) at $i$, $d_i+\omega_{i+1}\le1-\varepsilon-e_{i+3}$, which gives the form of
      $(\Gamma)$;
    - $f_a(Y_{i+9})-\beta-\mu\ge1+\varepsilon-2a$. In this case it is not "the same computation"
      as in the first case, but it is easier.

  All $a$-visits of either robot up to $X_i$ (resp. $X_{i+1}$) are at most $\beta$, and nothing
  else can enter the window. ✓
- **Step 4.** $H$ is attained, because every token bounce has depth at least $\delta'$ and a turn
  is bounded ($e\le1-\varepsilon$). $H\le\delta'$ is excluded because $\delta'<\varepsilon$. A
  bounce in $A$'s turn would give $\omega_{i+4}\ge2H$. ✓ The mirror image for R-pairs has the same
  form. ✓
- **Step 5.** ✓
  - **N1.** The boundary loss is at most $3(1-\varepsilon)$, not $6(1-\varepsilon)$. Only the
    last A-index loses two of its three occurrences and the one before it loses one. The stated
    bound is conservative.
  - $\sum_B\omega-\sum_A\omega=d_{j_0+2n}-d_{j_0}\le1-2\varepsilon$. ✓

## 3. Theorem F

I re-derived it independently:

- **(a) The event chain.**
  - After an $X$ departure, the next event is the top event at $l_c(X)$. Between them there is
    only an R-turn at $a$, which is not an event.
  - After a double left bounce $L$, the next event is the bottom event at $l_a(L)$. No R-turn at
    $c$ occurs inside $L$, because turns lie between distinct segments.
- **(b) Costs.**
  - The wiggle case: from $B\ge O+(1-s)$ and $C\ge O+(1-s)$ we get
    $B+C-O\ge(1-s)+(B+C)/2$. ✓
  - Non-double: $A_e+2(D-\mathrm{lvl})\ge2D$. ✓
  - Double: $A_e+2(1-s)+\mathrm{hov}$. ✓
- **(c) The count.** I checked every case of the mapping, including hovering left bounces whose
  entry event is in $W$ (absorbed by the free slot) or before $t$ (long). Every right bounce
  through $a$ is double, because $1-a\ge a'$. ✓
- **(d) Averaging.** A segment whose visits span $h$ meets $1+h/\mu$ tiling windows in
  expectation. The zones add up to $Z=\sum_c(A_e+B_e+C_e)$: the L-zone gives $A+B$, the $Y$-hover
  at $a$ is $C$ of the top event. ✓
- **(e) Combination.** The derivation is correct:
  - $N_c\ge\frac{\mu}{\mu+s}[6J-(I_c+Q+\Lambda)/\mu-N_v-N_w-RB]$;
  - substituting into $2(J+1)\mu\ge N_c+I_c+Q/2+\sum_v+\sum_w$, the coefficients are $\kappa_3$
    on $I_c$ and $\tfrac12-\tfrac1{\mu+s}\ge0$ on $Q$;
  - a non-long visible bounce gets $2D-1+\frac s{\mu+s}$;
  - a double gets $2\,\mathrm{lvl}-2s\kappa_3+\kappa_3\mathrm{hov}$.
- **The repair.** Under the definition of $\mathrm{long}_a$ that the count actually needs
  ($s_e\le t$ and $l_a(L)>t+\mu$), the time average is $(\ell-\mu)^+/\mu$. ✓
  - With $\mathrm{hov}\le\ell-2\,\mathrm{lvl}-2+2s$, a long double gets
    $\frac{(\mu+s-2)\ell-\mu-2s+2+2\,\mathrm{lvl}}{\mu+s}$. This is exactly the report's
    expression. It increases in $\ell$ and is at least $2\,\mathrm{lvl}-2s\kappa_3$ at
    $\ell=\mu$. ✓
  - A long non-double gets $\kappa_3\ell\ge0$. ✓
- **F1 (number quoted).** Without the repair, a long double gets
  $\frac{(\mu+s-2)\ell-2\mu+2-2s+2\,\mathrm{lvl}}{\mu+s}$.
  - At $\ell\downarrow\mu$ this is about $-0.46$ for $s=1/4$, $\mu=\mu_G$ (about $-0.50$ after
    scaling), and down to about $-0.7$ as $s\to0$, $\mu=5/2$.
  - The report's "about $-1/3$" (§4.3) and "about $-0.41$ after scaling" (§4.5) are
    underestimates. The conclusions do not change: Corollary F1 does need the repair, and
    Theorem G does not (G2).
- **Range of $\mu$.** F uses $\mu<3$ only to bound costs (each robot has at least 2 visitors of
  $1/2$ per window). It uses $\mu+s\ge2$ for the sign of $Q$ and of the long terms.
- **Tests (`fm_check.py F`).** Adversarial local search over two random lanes, independent,
  mirrored or copied, with waits, wiggles, deep and shallow bounces. I set
  $\mu:=\max(\mu_a,\mu_c,\mu_{1/2})<3$ and computed the stated lower-bound coefficients of every
  bounce directly from the path, including $\ell$ and the double/long classification.
  - At $(a,a')=(1/8,1/8)$, $(0.05,0.2)$ and $(0.05,0.05)$, about $1.5\times10^6$ evaluations
    gave no violation. The minimum slack was $2s$, attained by alternations.
  - Family 1 is tight (slack $0$ to $10^{-15}$). Family 2 has slack $\to0$ as $s\to0$
    (`fam_fm.py`).

**Corollary F1.**
- With $s=2\eta\le1/4$ and $\mu<3$: $\kappa_3\le0.692$, so $\varphi_2\ge-0.77\eta$.
- At most $\mu/(1-\eta)\le3.43$ doubles per window, and $(\mu+s)/\mu\le1.3$. Together these give
  $\mu\ge3-3.72\eta$. ✓
- State $\eta\le1/8$ in the corollary. The notes also say $3-4\eta$ and $3-7\eta$ in other places;
  harmonise them.

**Corollary F2 (F2).**
- For a non-long bounce, $\frac{\mu+s}{\mu}(2D-1+\frac s{\mu+s})=2D-1+\frac{2sD}{\mu}\ge2D-1$.
  So a negative $\sigma$ is not amplified. Without this identity the factor $1+s/\mu$ times a
  possibly $\Theta(1/a)$ count would break the limit.
- A long bounce has $\kappa_3\ell\ge0.6\cdot2.5>1\ge2D-1$, so the notes' caveat "long counted as
  $\min(2D-1,0)$" is unnecessary.
- Add these two lines, and say that $\sigma$ is a liminf over horizons.

## 4. (M)

- The identity is an inequality. A segment with $f\le t$, $l>t+\mu$ and no visit in $W$ (a deep
  bounce that is away from $1/2$ during $W$) is counted as "hovering" but is not a visitor. So
  $\#\text{visitors}\le\dots$ (**M1**). That is the direction used. ✓
- The algebra $5J\le N+H/\mu$, $2J\mu\ge N+E+H$ gives (M). ✓
- A shallow bounce adds $2D$ to the excess of its turn (0c). ✓ A deep bounce has hover at least
  $2D-1$ (G2). ✓
- **Test (`fm_check.py M`).** With $\mu:=\mu_{1/2}<3$, about $9\times10^5$ evaluations. The
  minimum slack was $5\times10^{-5}$, at $\mu\to5/2$, and there was no violation.
- **A bug of mine, recorded so the reader is not misled.** A first run reported negative slack.
  The cause was a segment counted twice at the period boundary in my checker. After the fix, the
  apparent violation gives slack $+0.071$, which I also verified by hand.

## 5. Theorem G

**The certificate.** With $a=a'=1/8$ ($s=1/4$, $2\,\mathrm{lvl}=s$) and $\lambda=3-\frac1{4\mu}$:
- **Shallow visible, not long.** $\Phi\ge\frac{(\mu+s)(2D-1)+s}{\mu}+2\lambda D$, which increases
  in $D$. At $D=1/8$, $\Phi\ge0\iff\lambda\ge3+\frac3{4\mu}-\frac1\mu=3-\frac1{4\mu}$. ✓ It is
  an equality there, so $\lambda$ is forced.
- **Shallow visible, long; shallow invisible; deep non-double.** All terms are $\ge0$. ✓
- **Double ($D\ge7/8$).** The F part is $\frac{s(2-\mu-s)}{\mu}\ge-0.08$, and the M part is
  $\lambda(1-\frac1\mu)\cdot\frac34$.
  - **G1.** For $\mu\in[5/2,\mu_G)$ the M part is at least $2.9\cdot0.6\cdot0.75=1.305$. The
    report's factor $0.61$ holds only at $\mu=\mu_G$. Harmless.
- **The sum.** $(2\mu-\tfrac{11}2)+(3-\tfrac1{4\mu})(2\mu-5)=8\mu-21+\tfrac5{4\mu}$, so
  $32\mu^2-84\mu+5\ge0$. Its roots are $\frac{84\pm\sqrt{6416}}{64}$ with $6416=16\cdot401$, so
  the larger root is $\frac{21+\sqrt{401}}{16}=2.5640603\ldots$ ✓ The smaller root is
  $\approx0.061$, so the quadratic is negative on $[5/2,\mu_G)$. ✓
- **G2.** Even with the uncorrected long-double coefficient, at worst about $-0.55$ after
  scaling (§3, F1), $\Phi\ge-0.55+1.305>0$. So Theorem G does not depend on the repair. ✓
- **Other inputs.** G uses the area bound only to restrict $\mu$ to $[5/2,3)$. The certificate in
  fact works for every $\mu\ge1.75$ with $\mu+s\ge2$.
- **Scaling.** $\mu_s\ge c\iff\Lambda\ge c/(1+c)$, so
  $\Lambda^4_{12}\ge\frac{21+\sqrt{401}}{37+\sqrt{401}}=\frac{47+2\sqrt{401}}{121}=0.7194212\ldots$,
  against $5/7=0.7142857$. ✓
- **Test of the three-level form.** Theorem G uses (H3′) only at levels $1/8,1/2,7/8$, so it
  implies that $\max(\mu_{1/8},\mu_{1/2},\mu_{7/8})\ge\mu_G$. `search.py g3` (90 s, about
  $10^6$ evaluations) found minimum $2.8750$. That schedule scores $3.12$ on a 401-level grid.
  This is consistent with G.

## 6. My own evaluator: adversarial tests of the main conjecture

- **The evaluator.** `rev.py` works on unrolled piecewise-linear lanes. It treats every segment
  as a distinct visitor and takes windows that start just after each visit.
- **Calibration.** It reproduces the two tight families: family 1 gives $3$ (at $1/2$); family 2
  gives $3.000$ at every level, for $h=0.3,0.5,0.7$.
- **Searches for $\mu<3$.** `search.py` mixes deep and shallow bounces, wiggles and waits, with
  independent, mirrored or copied lanes. Apart from the three-level runs above, my budget went to
  the F, M and Lemma A tests. I found nothing below 3, but my full-grid search was small, so it
  adds little beyond the report's searches.

## 7. Required and suggested corrections

1. **A2:** in Lemma A, add the parked-token case (notes §1).
2. **M1:** in §4.4, change "exactly" to "at most".
3. **F1:** in §4.3 and §4.5, correct the values for the uncorrected long-double charge: about
   $-0.46$ unscaled at $\mu_G$, $s=1/4$; about $-0.50$ to $-0.55$ scaled; down to about $-0.7$ as
   $s\to0$. The conclusions are unchanged.
4. **F2:** in Corollary F2, add the identity
   $\frac{\mu+s}{\mu}(2D-1+\frac s{\mu+s})=2D-1+\frac{2sD}\mu$ and the remark on long bounces.
5. **G1:** $0.61\to0.6$.
6. **Minor:**
   - **N1:** the constant $6(1-\varepsilon)$ can be $3(1-\varepsilon)$;
   - **A1:** say that simultaneous last visits are excluded;
   - state $\eta\le1/8$ in Corollary F1;
   - in the Claim, the bound for $Y_{i+9}$ in the second case is $1+\varepsilon-2a$, by a separate
     (easier) computation.

## 8. Literature

I ran one more web search (fault-tolerant or unreliable patrolling of a segment, improvement over
5/7). It returned only the known sources: Czyzowicz et al. ("When patrolmen become corrupted",
ISAAC 2015 / Algorithmica 2017), fence patrolling without faults (arXiv 1401.6070), and
high-priority segments (arXiv 1910.01250). I agree with the report's verdict: no known improvement
of $5/7$ for $f=4$, $k=12$. Confidence about 85 %.
