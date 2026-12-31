# Scaled middle lemma, r = 2, K = 5 (m = 2): working notes (subagent)

## 0. Status

The claim (mu >= 3 for two 1-Lipschitz virtual robots with 5 distinct segments per window)
is **not proved in full**. Proved here, at the level of rigour of Theorem O, for the token model
(two 1-Lipschitz paths V1, V2, hypothesis (H3') on [delta', 1 - delta'], delta' chosen after mu):

- **Lemma A (level 1/2 is rigid and alternating).** If mu = 3 - eps < 3, the last visits of
  1/2 by the two robots strictly alternate in time, consecutive ones are between eps and
  1 - eps apart, and one explicit waste inequality (*) holds in every anchored window.
- **Theorem N (no deep bounces).** If from some time on every bounce has depth < 1/2, then
  mu >= 3. Bounces of every depth in (0, 1/2), waits and wiggles are allowed. Quantitative
  form: in any schedule with mu = 3 - eps, a stretch of consecutive "pairs" (Section 3) free of
  deep bounces has length at most about 7/(2 eps).
- **Theorem F (two-level count).** For any two levels a (bottom) and c = 1 - a' (top),
  2mu - 6 + 2(a + a') >= ((mu + s)/mu) * (average per window of a sum over bounces), s = a + a',
  where a bounce visible at exactly one of the two levels contributes about 2D - 1 (its
  "surcharge"), an invisible one contributes >= 0, and a bounce visible at both contributes
  >= -2s. It is sharp on both tight families as a, a' -> 0.
  - **Corollary F1 (no shallow bounces).** If from some time on no bounce has depth in
    [eta, 1/2), then mu >= 3 - 4 eta. So mu >= 3 when the late shallow bounces have depths
    tending to 0, in particular when all late bounces are deep (depth >= 1/2), any depths.
  - **Corollary F2 (balanced bounces).** mu >= 3 + (1/2) liminf_{a -> 0} (average surcharge per
    window of the bounces of depth in [a, 1 - a)). Family 2 has surcharge sum exactly 0
    (R(h) gives 2h - 1, L(1 - h) gives 1 - 2h), which is why it is tight.
- **Proposition P (family 2's pattern dies for eps > 0).** The pattern of sides at level 1/2
  ... RR | LLL | RR | LL(L) | R ..., in which the triple carries a deep bounce, cannot occur
  late when mu < 3. Family 2 has exactly this pattern. The proof is local:
  - "coverage": the shallow right bounce and the deep left bounce must together cover all
    levels, so H_R + D_P >= 1;
  - three instances of (*) then contradict Lemma A.
- **Theorem G (explicit general bound).** For every schedule,
  **mu >= (21 + sqrt(401))/16 = 2.56406...** (hand-checkable certificate: Theorem F at
  a = a' = 1/8 plus the level-1/2 rate inequality (M)). In original units this is
  mu_orig >= (21 + sqrt 401)/(37 + sqrt 401) = 0.71941..., above the published 5/7 = 0.71429
  (target 3/4). The best bound obtainable from the family {Theorem F at all (a, a')} + (M) +
  Lemma 3' is **2.6228** (LP optimum, numerically certified on a grid, not verified exactly);
  with shallow bounces on one side only it is 2.7495.

**What is left.** By Theorem N and Corollary F1, a counterexample (or the missing case of a
proof) must have, infinitely often, both deep bounces (depth >= 1/2) and shallow bounces
(depth < 1/2), with the shallow ones not compensated in surcharge (Corollary F2). Theorem N's
proof shows more: in every stretch without deep bounces, every pair of turns at level 1/2 must
contain a shallow bounce of depth >= eps, always in the turn of the same robot ("B"), and B
then falls behind; deep bounces are needed at least every ~7/(2 eps) pairs to swap the roles.
Family 2 is exactly the structure where the roles swap every period, and Proposition P shows
that this structure itself dies for eps > 0. The missing piece is a classification of the
remaining local patterns of the turn sides at level 1/2:
- singletons;
- blocks of size >= 4;
- pairs next to triples in other arrangements;
- deep bounces of depth very close to 1.
Each must be closed by "coverage" plus (*), or by a time balance. Section 6 describes this. I
did not finish it.

**Confidence.** Lemma A: high (about 95 %). Theorem N: about 85 % (new, short, but the window
bookkeeping in the Claim of Section 3 is the place to check). Proposition P: about 80 % (same
kind of bookkeeping). Theorem F: about 85 % (the
counting and the cost bookkeeping are long; the constants were checked on family 2 for all
(a, a') on a grid, `check_F_fam2.py`). Theorem G: same as Theorem F (the certificate itself is a
two-line computation). Numerics: nothing below 3 in about 2 CPU-minutes of searching
(Section 7).

## 1. Setting and notation

V1, V2 : [T0, inf) -> [0, 1] are 1-Lipschitz (Lemma T). A **segment** is the closure of a
component of {t : V_i(t) in (0, 1)}: a crossing X (0 to 1) or Y (1 to 0), a left bounce (0 to
0) or a right bounce (1 to 1). Depth D: max V for a left bounce, 1 - min V for a right bounce.
A bounce is **deep** if D >= 1/2 (it visits 1/2) and **shallow** if D < 1/2.

(H3'): every level b in [delta', 1 - delta'] has >= 5 distinct visiting segments in every
closed late window of length mu. By (0a)-(0b) of the r2 report, every half-open window
(t, t + mu] with t late also has >= 5. Throughout, **mu = 3 - eps with eps > 0** (towards a
contradiction), mu >= 5/2 by the area bound, and **delta' < eps/2** (allowed: delta' is chosen
after mu).

For a level b and a segment S visiting b: f_b(S), l_b(S) are its first and last visits. For
consecutive b-visiting segments S, S' of one robot, the **turn** (l_b(S), f_b(S')) lies
strictly on one side of b and touches only that end; it lasts >= 2 d(b, side) plus the durations
of the bounces inside it (fact (0c)). A bounce through b of depth D on side sigma has
l_b - f_b >= 2(D - d(b, sigma)) (fact (G2)).

A robot that is eventually parked inside (0, 1) gives at most 1 visitor per window at 1/2,
while the other gives at most 3 (a turn at 1/2 costs >= 1, and q visitors need q - 1 turns,
so q - 1 < mu < 3). Hence both robots touch {0, 1} at arbitrarily late times; more strongly,
each robot has >= 2 distinct 1/2-visitors in every window, so it starts a new segment in every
window of length mu.

## 2. Level 1/2: rigidity and alternation

**Lemma A.** Let mu = 3 - eps < 3. List the late last visits of 1/2 of both robots in time
order, x_0 < x_1 < x_2 < ... (the last visit of each 1/2-visiting segment). Then:
- (i) the robots alternate: x_j and x_{j+1} belong to different robots;
- (ii) eps <= d_j := x_{j+1} - x_j <= 1 - eps;
- (iii) write, for the robot owning x_j, e_j for the excess of its turn after x_j over 1 (the
  turn runs from x_j to f_{j+2}, the first visit of its next 1/2-visitor) and h_{j+2} =
  x_{j+2} - f_{j+2} for the hover of that visitor. Then x_{j+2} = x_j + 1 + omega_j with
  omega_j := e_j + h_{j+2}, and

  (*)   d_j + e_{j+1} + h_{j+3} + e_{j+3} <= 1 - eps     for every late j.

In particular omega_j <= 1 - eps for every late j.

*Proof.* At level 1/2 every turn costs >= 1 and every hover >= 0. In a window (t, t + mu] a
robot's visitors S'_1..S'_q satisfy f(S'_q) - l(S'_1) < mu and cost >= q - 1, so q <= 3. Anchor
at a last visit x of robot P: P's visitors S_1..S_p after it satisfy f(S_p) - x >= p, so p <= 2.
Since the window has >= 5 visitors, P has exactly 2 and the other robot Q exactly 3 (Lemma 3').
Let Q's three visitors be U_1, U_2, U_3. Then l(U_1) > x and f(U_3) <= x + mu, and
f(U_3) - l(U_1) >= 2, so l(U_1) <= x + 1 - eps: Q has a last visit in (x, x + 1 - eps].
- (i) Consecutive last visits of one robot are >= 1 apart (turn >= 1). So between two
  consecutive last visits of P there is at least one of Q. If there were two, l and l' >= l + 1,
  then the window anchored at l needs a last visit of P in (l, l + 1 - eps], but the next one
  after l is after l' >= l + 1. Contradiction.
- (ii) The upper bound is the previous paragraph. The lower bound: d_j = (x_{j+1} - x_{j-1}) -
  d_{j-1} >= 1 - (1 - eps).
- (iii) In the window anchored at x_j, by (i) the three visitors of the other robot are the ones
  with last visits x_{j+1}, x_{j+3}, x_{j+5}, and f_{j+5} <= x_j + mu. Now
  f_{j+5} = x_{j+3} + 1 + e_{j+3} = x_{j+1} + 2 + e_{j+1} + h_{j+3} + e_{j+3}. This is (*).
  Applying (*) at j - 1 gives omega_j = e_j + h_{j+2} <= 1 - eps - d_{j-1} - e_{j+2}. ∎

Each shallow bounce lies inside one turn at 1/2 and adds >= 2D to its excess e. A deep bounce
is a 1/2-visitor whose hover is >= 2D - 1 (G2).

## 3. Theorem N: no deep bounces implies mu >= 3

**Theorem N.** If from some time on every bounce of V1, V2 has depth < 1/2, then mu >= 3.

*Proof.* Suppose mu = 3 - eps with eps > 0; recall delta' < eps/2.

**Step 1 (the side pattern).** With no deep bounce, every late 1/2-visitor is a crossing, so each
robot's crossings alternate X, Y and its turns at 1/2 alternate sides L, R. Let sigma_j be the
side of the turn after x_j. By Lemma A(i) the turns after x_j and x_{j+2} belong to the same
robot, so sigma_{j+2} = not sigma_j, and sigma has period 4 in j with two L's and two R's per
period. In both possible phases the L's are consecutive: the merged sequence of sides is
... L L R R L L R R ... . Fix the indexing so that the **L-pairs** are (i, i+1), (i+4, i+5), ...
and the **R-pairs** are (i+2, i+3), (i+6, i+7), ... . Call A the robot owning the even
indices i, i+2, ... and B the other one. **A owns the first turn of every pair, B the second.**

**Step 2 (clusters at a level a < 1/2).** Fix a in [delta', 1/2). In an L-turn j, the robot
descends on the crossing Y_j (the visitor with last 1/2-visit x_j), stays below 1/2 doing
shallow left bounces and waits, and ascends on the crossing X_j (the visitor with last 1/2-visit
x_{j+2}). Put beta'_j := l_a(X_j). Since after its last a-visit X_j must still reach 1/2 by
x_{j+2},

    beta'_j <= x_{j+2} - (1/2 - a) = x_j + 1/2 + a + omega_j.            (1)

The robot has no a-visit during an R-turn (it stays above 1/2, and shallow right bounces stay
above 1/2). The a-visiting segments of robot rho are therefore, turn by turn: Y_j, the shallow
left bounces of depth >= a in turn j (call their number v_j(a)), and X_j, for its L-turns j.
The first a-visit of Y_j is at least f_j + (1/2 - a) where f_j is the first 1/2-visit of Y_j
(Y_j starts at 1 after the robot's previous R-turn).

**Step 3 (the Claim).** Let (i, i+1) be a late L-pair, beta := max(beta'_i, beta'_{i+1}), and
W := (beta, beta + mu]. Then, at level a,

    visitors(W) <= 4 + v_{i+4}(a) + v_{i+5}(a) + [contribution of the L-pair (i+8, i+9)],

and the last bracket is nonzero only if beta = beta'_{i+1} and

    (Gamma)   2a >= 2 eps + e_{i+3} + omega_i + omega_{i+2} + omega_{i+4} + e_{i+6}.

*Proof of the Claim.*
- Nothing from the pair (i, i+1) is in W: all a-visits of Y_i, X_i and of the bounces in turn i
  are <= beta'_i <= beta, and likewise for i+1.
- The R-turns i+2, i+3 give nothing.
- The pair (i+4, i+5) gives at most Y_{i+4}, X_{i+4}, Y_{i+5}, X_{i+5} and the v_{i+4}(a) +
  v_{i+5}(a) shallow bounces. (Their a-visits are all after beta: the first a-visit of Y_{i+4}
  is >= x_{i+2} + 1/2 + (1 - a), while by (1) and Lemma A
  beta <= max(x_{i+2}, x_{i+3}) - 1/2 + a <= x_{i+2} + 1/2 - eps + a. This is not needed for the
  upper bound but shows the bound is the right count.)
- The pair (i+8, i+9). The first a-visit of Y_{i+8} is >= f_{i+8} + 1/2 - a, and
  f_{i+8} = x_{i+6} + 1 + e_{i+6} = x_i + 4 + omega_i + omega_{i+2} + omega_{i+4} + e_{i+6}.
  - If beta = beta'_i, then by (1) beta <= x_i + 1/2 + a + omega_i, so the first a-visit of
    Y_{i+8} exceeds beta + mu by >= 1 + eps - 2a > 0. For B's Y_{i+9}: its first a-visit is
    >= x_{i+1} + 9/2 - a + omega_{i+1} + omega_{i+3} + omega_{i+5} + e_{i+7}; subtracting
    beta + mu and using omega_i <= 1 - eps - d_{i-1} (Lemma A(iii)) leaves
    >= d_{i-1} + d_i + 2 eps - 2a >= 1 + 2 eps - 2a > 0.
  - If beta = beta'_{i+1} <= x_{i+1} + 1/2 + a + omega_{i+1} = x_i + d_i + 1/2 + a +
    omega_{i+1}, the first a-visit of Y_{i+8} minus (beta + mu) is
    >= 1 + eps - 2a - (d_i + omega_{i+1}) + omega_i + omega_{i+2} + omega_{i+4} + e_{i+6}.
    By (*) at i, d_i + omega_{i+1} = d_i + e_{i+1} + h_{i+3} <= 1 - eps - e_{i+3}. So this is
    >= 2 eps - 2a + e_{i+3} + omega_i + omega_{i+2} + omega_{i+4} + e_{i+6}, positive unless
    (Gamma). B's Y_{i+9} is again too late, by the same computation as before.
- Later pairs are later still. A hover at the window end in a Y can only come from a Y whose
  first a-visit is <= beta + mu, i.e. from the cases already listed. ∎

**Step 4 (every pair has its deepest shallow bounce in B's turn).** Let (i+4, i+5) be a late
L-pair and let H be the largest depth of a shallow left bounce in the turns i+4, i+5 (H = 0 if
there is none; the maximum exists because only finitely many bounces of depth >= delta' fit in a
turn). For every level a in (max(H, delta'), 1/2) we have v_{i+4}(a) = v_{i+5}(a) = 0, so the
Claim and (H3') force (Gamma) at level a. The right side of (Gamma) does not depend on a, so
letting a decrease to max(H, delta'):

    2 max(H, delta') >= 2 eps + e_{i+3} + omega_i + omega_{i+2} + omega_{i+4} + e_{i+6}.

Since delta' < eps, this forces H > delta' and

    (spade)   2H >= 2 eps + omega_i + omega_{i+2} + omega_{i+4}.

If the bounce of depth H were in A's turn i+4, then omega_{i+4} >= e_{i+4} >= 2H and (spade)
would give 2H >= 2 eps + 2H. So **the deepest shallow bounce of every late L-pair lies in B's
turn**, and e_{i+5} >= 2H. The mirror image (x -> 1 - x exchanges L and R, and Lemma A and (*)
are symmetric) gives the same for every late R-pair: its deepest shallow right bounce has depth
H with 2H >= 2 eps + (A's three omegas ending at the pair's first turn), and it lies in B's
turn.

(Also: for a < eps, (Gamma) is impossible, so every late pair has a visible bounce at every
level a < eps, hence a shallow bounce of depth >= eps.)

**Step 5 (B falls behind).** Number the pairs by their first index j = j0, j0 + 2, ...,
j0 + 2(n - 1) (an A-index; L- and R-pairs alternate). Step 4 gives, for each pair,
2H_j >= 2 eps + omega_{j-4} + omega_{j-2} + omega_j and e_{j+1} >= 2H_j. Summing,

    sum_{B-turns} omega >= sum_j 2H_j >= 2 eps n + 3 sum_{A-turns} omega - 6(1 - eps)

(each A-index occurs three times; the boundary loss uses omega <= 1 - eps). But A's and B's
turns tile time: sum_{k<n} (1 + omega_{j0+2k}) = x_{j0+2n} - x_{j0} and the same for B with
x_{j0+2n+1} - x_{j0+1}, so sum_B omega - sum_A omega = d_{j0+2n} - d_{j0} <= 1 - 2 eps. Hence

    2 eps n + 2 sum_A omega <= 1 - 2 eps + 6(1 - eps),

so n <= 7/(2 eps). Since without deep bounces the pairs go on forever, this is a
contradiction. ∎

**Remarks.**
- Where eps > 0 enters: (Gamma) needs 2a >= 2 eps + (A's waste), so a bounce in A's turn cannot
  rescue the window; and d_j <= 1 - eps bounds how far B may fall behind.
- The argument uses (H3') only at levels a in [delta', 1/2) and their mirrors, plus level 1/2.
- Waits, wiggles (hovers), accumulating touches: all enter as non-negative e_j, h_j. Bounces of
  depth < delta' are invisible at every level used and are just waste.
- The same computation inside any stretch of pairs not disturbed by deep bounces gives the
  quantitative statement in Section 0 (n <= 7/(2 eps) + O(1)); I did not check how far the
  disturbance of one deep bounce reaches, so this is stated only as a remark.

## 4. Theorem F: the two-level count

### 4.1 Statement

Fix levels a (bottom) and c = 1 - a' (top) with a, a' in [delta', 1/4], and put s = a + a'.
**Events**: the L-turns at level a (bottom events) and the R-turns at level c (top events) of
both robots. For an event e: s_e is the last visit (at its level) of the arriving segment
arr(e), f_e the first visit of the departing segment dep(e). A bounce is **visible** if it is
the departing segment of an event: a left bounce of depth D in [a, 1) or a right bounce of
depth D in [a', 1). A visible left bounce with D >= c (right bounce with D >= 1 - a) visits both
levels: call it **double**. Other bounces are **invisible** (they lie inside a turn).

**Theorem F.** Let mu = 3 - eps < 3 (so mu >= 5/2). For every late S and every J >= 1, over the
horizon [S, S + (J+1) mu]:

    2(J+1) mu >= 6 J mu/(mu + s) + sum over visible non-double bounces of phi
                 + sum over double bounces of phi_2  - C,

with C independent of J, where
- phi >= 2D - 1 + s/(mu + s) for a bounce whose event interval [s_e, l(dep e)) has length
  <= mu, and phi >= 0 otherwise ("long" bounce);
- phi_2 >= 2 lvl - 2 s kappa3 >= -2s, with lvl in {a, a'} the level of its own side and
  kappa3 = (mu + s - 1)/(mu + s);
- invisible bounces, waits and wiggles contribute >= 0 (more precisely, >= kappa3 * 2D for an
  invisible bounce; not needed below).

Dividing by J and multiplying by (mu + s)/mu, in per-window averages:

    (F_{a,a'})   2mu - 6 + 2s >= ((mu + s)/mu) * [avg per window of sum phi + sum phi_2] - O(1/J).

### 4.2 Proof

**(a) Events per robot.** Bottom events of one robot are separated by >= 2a (a segment through
a between two touches of 0), top events by >= 2a'; so events are locally finite. arr(e) of a
bottom event exits L at level a (a Y or a left bounce through a), dep(e) enters from L (an X or
a left bounce through a); mirror for top events. For a robot, let next(e) be its next event:
- if dep(e) = X, next(e) is the top event whose arrival is X, and s_next = l_c(X);
- if dep(e) is a visible left bounce L, next(e) is the bottom event whose arrival is L, and
  s_next = l_a(L);
- mirror for top events.
Define cost(e) := s_next(e) - s_e. These intervals tile the robot's time, so over the horizon
sum_e cost(e) <= 2(J+1) mu + O(1) (both robots; at most one event per robot is cut off). Costs
are bounded because each robot starts a segment in every window (Section 1).

**(b) Costs.** Let A_e = f_e - s_e be the turn (>= 2a or >= 2a', plus invisible bounces and
waits inside it).
- dep(e) = X (bottom): split [s_e, l_c(X)) into the turn A_e, X's hover at a, B_e :=
  l_a(X) - f_e, X's hover at c, C_e := l_c(X) - f_c(X), and the travel. If f_c(X) >= l_a(X), the
  pieces are disjoint and the travel from a to c is >= c - a = 1 - s, so
  cost >= (1 - s) + A_e + B_e + C_e. If f_c(X) < l_a(X) (X went up to c and back to a), then X
  travels a -> c -> a -> c, the overlap O = l_a(X) - f_c(X) is >= 1 - s, B_e >= O + (1 - s),
  C_e >= O + (1 - s), and cost = A_e + B_e + C_e - O >= (1 - s) + A_e + (B_e + C_e)/2.
  In all cases **cost(e) >= (1 - s) + A_e + (B_e + C_e)/2**. Mirror for dep(e) = Y.
- dep(e) a visible non-double bounce of depth D: cost(e) >= A_e + 2(D - lvl) >= 2D (G2).
- dep(e) a double bounce: cost(e) >= A_e + 2(1 - s) + hov, where hov is its hover at the far
  level (it goes from its own level to the far one and back).

**(c) The count at level a.** For a window W = (t, t + mu]:

    visitors_a(W) <= 2 n_a(W) + z_a(t) + y_a(t + mu) + rb_a(W) + long_a(t),

where n_a(W) is the number of bottom events with s_e in W; z_a(t) the number of robots in an
**L-zone** [s_e, l_a(X)) (for a bottom event e with dep(e) = X) at time t; y_a(t + mu) the number
of robots hovering at a in a Y at time t + mu (f_a(Y) <= t + mu < l_a(Y)); rb_a(W) the number of
right bounces through a (D >= 1 - a, these are double) with an a-visit in W; long_a(t) the
number of robots that are, at time t, inside [s_e, l_a(L)) for a bottom event e whose departing
left bounce L has this interval longer than mu.

*Proof.* Map each a-visitor to a bottom event: a Y or a left bounce to its exit event (the event
whose arrival it is), an X to its entry event (the event whose departure it is), right bounces
to rb. An event with s_e in W receives its arrival and, if its departure is an X, that X: at most
2, and at most 1 if its departure is a bounce (n'_a(W) such events). An event with s_e <= t
receives at most its departing X, and only if t is in its L-zone. An event with s_e > t + mu
receives at most its arrival, and only if the robot hovers in it at t + mu. A robot hovering in
a left bounce L at t + mu: if L's entry event is in W, it is one of the n'_a(W) events whose
"missing" visitor cancels this one; otherwise the robot is in [s_e, l_a(L)) at both t and
t + mu, which is long_a(t). Each robot is in at most one zone and one segment at a time. ∎

With visitors >= 5 and 2n >= 5 - k (k the boundary terms), n_a(W) >= ceil((5 - k)/2) >= 3 - k.
The mirror holds at level c (R-zones, hovers in an X at c, left bounces through c).

**(d) Averaging.** Tile (t0, t0 + J mu] by J windows and average t0 uniformly over [S, S + mu).
A function evaluated at the points t0 + j mu has average (1/mu) x (its integral). A segment whose
visits at a level lie in an interval of length h meets on average <= 1 + h/mu tiling windows.
Hence, with N = number of events in the horizon,

    N >= 6J - Z/mu - RB - Lambda/mu - C1,

where Z = total time (with multiplicity) in L-zones, Y-hovers at a, R-zones and X-hovers at c;
RB = sum over double bounces of (1 + hov/mu); Lambda = total time in long-bounce intervals.

**(e) Combination.** Split N = N_c + N_v + N_w (crossing departures, visible non-double, double).
For crossing departures, Z collects exactly A_e + B_e + C_e. Write A_e = 2 lvl_e + I_e (I_e >= 0,
the turn's excess: invisible bounces, waits). Since X's and Y's alternate per robot,
sum over crossing departures of 2 lvl_e = s N_c + O(1). Let I_c = sum I_e and Q = sum (B_e + C_e).
Then Z = s N_c + I_c + Q + O(1), and the count gives

    N_c >= (mu/(mu + s)) [6J - (I_c + Q + Lambda)/mu - N_v - N_w - RB] - C2.

The time bound from (a)-(b) gives

    2(J+1) mu >= N_c + I_c + Q/2 + sum_v cost + sum_w cost - C3.

Substituting:

    2(J+1) mu >= 6J mu/(mu + s) + kappa3 I_c + (1/2 - 1/(mu + s)) Q - Lambda/(mu + s)
                 + sum_v [cost - mu/(mu + s)] + sum_w [cost - (mu/(mu + s))(2 + hov/mu)] - C.

- Q has coefficient >= 0 because mu + s >= 2.
- A non-long visible bounce: cost - mu/(mu + s) >= 2D - 1 + s/(mu + s).
- A long one has cost = l, its interval length, which is > mu, and it also carries -l/(mu + s)
  from Lambda: l (mu + s - 1)/(mu + s) - mu/(mu + s) >= mu (mu + s - 2)/(mu + s) >= 0.
- A double bounce: 2 lvl + 2 - 2s + hov - 2mu/(mu + s) - hov/(mu + s)
  = 2 lvl - 2s kappa3 + kappa3 hov >= 2 lvl - 2s kappa3.

This is Theorem F. ∎

**Sanity checks.**
- Family 1: no bounces, all turns minimal. (F) reads 2mu - 6 + 2s >= 0, i.e. mu >= 3 - s,
  attained in the limit a, a' -> 0.
- Family 2 (any h): per window one L(1 - h) and one R(h). For small a, a' both are visible and
  non-double: (2(1-h) - 1) + (2h - 1) = 0, so (F) reads 2mu - 6 + 2s >= (2s/mu)(...) and is tight
  as s -> 0.
- `check_F_fam2.py` evaluates both sides of (F) for h = 0.1, ..., 0.9 and every (a, a') on a
  0.01 grid of [0, 0.5)^2, with the exact classification (visible / double / invisible): the
  minimal slack is 0, with no violation.

### 4.3 Corollaries

**Corollary F1.** If from some time on no bounce has depth in [eta, 1/2) (eta in [delta', 1/8]),
then mu >= 3 - 7 eta. Hence mu >= 3 if the late shallow bounces have depths tending to 0, in
particular if every late bounce is deep, of any depths in [1/2, 1).

*Proof.* Take a = a' = eta, s = 2 eta <= 1/4.
- Shallow bounces have depth < eta, so they are invisible at both levels and contribute >= 0.
- A visible non-double bounce is deep, so phi >= 0, or phi >= 0 if it is long.
- A double bounce has depth >= 1 - eta and phi_2 >= 2 eta - 2 s kappa3 = 2 eta (1 - 2 kappa3).
  For 5/2 <= mu < 3 and s <= 1/4 we have kappa3 = (mu + s - 1)/(mu + s) <= 0.693, so
  phi_2 >= -0.77 eta.
- A double bounce lasts >= 2(1 - eta). So there are at most 2mu/(2(1 - eta)) <= 3.43 of them per
  window, contributing >= -2.64 eta in total.
- With (mu + s)/mu <= 1.3, (F) gives 2mu - 6 + 4 eta >= -3.43 eta. Hence **mu >= 3 - 3.72 eta**.

Letting eta -> 0 gives mu >= 3. This is allowed when the shallow depths tend to 0, because
delta' can be taken below any eta, being chosen after mu. ∎

**Corollary F2.** Let sigma(a) := liminf over horizons of the average per window of
sum (2D - 1) over late visible non-double bounces at levels (a, a), long ones counted as
min(2D - 1, 0). Then mu >= 3 + (1/2) limsup_{a -> 0} sigma(a). In particular mu >= 3 whenever
shallow and deep bounces balance (sigma(a) >= -o(1)), as in family 2.

(Double bounces at levels (a, a) cost at most 2a each, at most 3.5 per window: an O(a) term.)

## 5. Theorem G: an explicit bound for all schedules

**(M) (level 1/2, averaged).** At 1/2, visitors(W) = (number of 1/2-turns starting in W) +
(number of robots hovering at 1/2 at t + mu), exactly. Averaging as in Section 4.2(d) and using
turn >= 1 + excess:

    2mu - 5 >= avg per window of [ sum_{shallow} 2D + (1 - 1/mu) sum_{deep} (hover) ]  - O(1/J),

and a deep bounce has hover >= 2D - 1.

**Theorem G.** mu >= mu_G := (21 + sqrt 401)/16 = 2.564060... for every schedule.

*Proof.* Take Theorem F at a = a' = 1/8 (s = 1/4) and (M), and add lambda times (M) to (F).
For each bounce beta, the combined coefficient is
Phi(beta) = ((mu + s)/mu) phi_F(beta) + lambda phi_M(beta). We show Phi >= 0:
- **Shallow, invisible:** phi_F >= 0 and phi_M = 2D >= 0.
- **Shallow, visible, not long** (D in [1/8, 1/2)): Phi >= [(mu + s)(2D - 1) + s]/mu + 2 lambda D.
  This is increasing in D. At D = s/2 it is >= 0 iff
  lambda >= [(mu + s)(1 - s) - s]/(mu s) = 3 - 1/(4mu).
- **Shallow, visible, long:** phi_F >= 0.
- **Deep, non-double:** phi_F >= 0 and phi_M >= 0.
- **Double** (D >= 7/8): ((mu + s)/mu) phi_2 >= (s/mu)(2 - mu - s) and
  phi_M >= (1 - 1/mu)(2D - 1) >= (1 - 1/mu)(3/4). So Phi >= 0 iff
  lambda >= (mu - 7/4)/(3(mu - 1)) (< 0.3).

Take lambda = 3 - 1/(4mu). Then (F) + lambda (M) gives, as J -> infinity,

    (2mu - 6 + 1/2) + (3 - 1/(4mu))(2mu - 5) >= 0,   i.e.   32 mu^2 - 84 mu + 5 >= 0,

which fails for 5/2 <= mu < (84 + sqrt 6416)/64 = (21 + sqrt 401)/16. ∎

Since mu_s >= c is equivalent to mu_orig >= c/(1 + c), this gives
Lambda^4_{12} >= (21 + sqrt 401)/(37 + sqrt 401) = 0.71941, against 5/7 = 0.71429. This is
conditional on Lemma T and the reduction, exactly as the earlier corollaries.

**The LP limit of this method** (`lp_bound2.py`, `lp_dual.py`). Take the "adversary"
variables: per-window counts of bounces of each depth and side. The constraints are (F_{a,a'})
for all (a, a') on a grid of [0, 1/2)^2 with the exact coefficients (including kappa3 for
invisible bounces and the double class), (M), and Lemma 3' (shallow depths <= (mu - 2)/2).
- The smallest mu that the adversary cannot meet is **2.62285** (grid 0.01) and **2.62283**
  (grid 0.005), so the method is converged. Dropping kappa3 gives 2.6029.
- The optimal adversary spreads shallow bounces over all depths in (0, ~0.31), about 0.5 per
  window on each side, with no deep bounces.
- A Farkas certificate at mu = 2.62 (grid 0.02) has 23 nonzero multipliers.
- With shallow bounces on one side only, the bound is **2.7495**.

These numbers are not verified exactly, since the coefficients are piecewise linear in D and a
rigorous check would test each piece. Only mu_G above is claimed as proved.

**Why averaging cannot reach 3.** The LP adversary satisfies every averaged inequality used here,
at every pair of levels, with mu = 2.62. A bounce of depth D helps at levels a < D with
surcharge 2D - 1 < 0. At levels a > D it is only waste. But the count at level a loses s = a + a'
(family 1 really has mu_a = 3 - 2a there), and this loss absorbs the waste. A proof of mu >= 3
must therefore use non-averaged structure. Theorem N is an example of such an argument.

## 5b. Proposition P: family 2's pattern cannot occur when eps > 0

The side sequence at 1/2 of family 2 is ... RR LLL RR LLL ... (merged order). In an L-triple
(p+2, p+3, p+4), with robots P, Q, P alternating, robot P has two consecutive L-turns, so its
1/2-visitor between them is a deep left bounce L_P of depth D_P >= 1/2.

**Proposition P.** Let mu = 3 - eps < 3. No late stretch of the merged 1/2-turn sequence has
sides

    p, p+1 : R R  |  p+2, p+3, p+4 : L L L  |  p+5, p+6 : R R  |  p+7, p+8 (, p+9) : L L (L)

followed eventually by R (that is, after the second R-pair comes an L-block of size >= 2;
the display shows sizes 2 and 3). The mirror
statement (L and R exchanged) holds too. In particular family 2's pattern does not survive any
eps > 0.

*Proof.* The robots are P (indices p, p+2, p+4, p+6, p+8) and Q (indices p+1, p+3, ...). The
1/2-visitors are:
- P: Y after turn p, L_P after p+2, X after p+4, Y after p+6;
- Q: Y after p+1, X after p+3, Y after p+5 (and a deep left bounce L_Q after p+7 if the last
  block is a triple).

Work at a top level c = 1 - a', a' in [delta', 1/2), and anchor at the last c-departure of the
pair (p, p+1): beta := max(l_c(Y_p), l_c(Y_{p+1})). By the mirror of (1),
beta <= max(x_p + 1/2 + a' + omega_p, x_{p+1} + 1/2 + a' + omega_{p+1}).

**Coverage.** The c-visitors in (beta, beta + mu] are at most:
- the four crossings of the pair (p+5, p+6) (Q's X, Q's Y, P's X, P's Y);
- the shallow right bounces in turns p+5, p+6 of depth >= a' (v of them);
- L_P, if D_P >= 1 - a'.

Indeed:
- (a) the pairs before beta contribute nothing;
- (b) the next R-block after (p+5, p+6) is out of reach. Its first c-visit (Q's X in
  turn p+9 if the L-block has size 2, P's X in turn p+10 if size 3, later for larger sizes)
  exceeds beta + mu by >= 1 + eps - 2a' in both cases for the anchor. The computation is as
  in Theorem N, Step 3, with (*) at p or p - 1;
- (c) the deep bounce L_Q of a following triple has its first c-visit
  >= x_{p+7} + 3/2 - a', which again exceeds beta + mu by >= 1 + eps - 2a' (both cases of the
  anchor), so it is out of reach;
- (d) there are no deep right bounces in this stretch.

Since 4 < 5, for every a' in [delta', 1/2) either some shallow right bounce in turns p+5,
p+6 has depth >= a', or D_P >= 1 - a'. With H_R the largest such shallow depth, this gives
H_R + D_P >= 1 - delta' (or H_R = 0 and D_P >= 1 - delta').

**Contradiction from (*).** The hover of L_P at 1/2 is h_{p+4} >= 2 D_P - 1 (G2).
- (*) at p+1: d_{p+1} <= 1 - eps - h_{p+4} <= 2 - eps - 2 D_P <= 2 H_R + 2 delta' - eps.
- If the bounce of depth H_R is in Q's turn p+5, (*) at p+2 gives d_{p+2} <= 1 - eps - 2 H_R.
  So d_{p+1} + d_{p+2} <= 1 - 2 eps + 2 delta' < 1. But d_{p+1} + d_{p+2} = 1 + omega_{p+1}
  >= 1.
- If it is in P's turn p+6, (*) at p+3 gives d_{p+3} <= 1 - eps - 2 H_R. Since
  d_{p+2} + d_{p+3} = 1 + omega_{p+2} >= 1 + h_{p+4} >= 2 D_P, we get
  d_{p+2} >= 2 D_P - 1 + eps + 2 H_R >= 1 + eps - 2 delta' > 1 - eps, against Lemma A(ii).
- If H_R = 0, then d_{p+1} <= 2 delta' - eps < eps <= d_{p+1}.

All cases are contradictory (recall delta' < eps/2). ∎

So family 2 is tight for a "local" reason. At eps = 0, every inequality above holds with
equality: H_R + D_P = h + (1 - h) = 1 (the shallow R(h) and the deep L(1 - h) cover
complementary ranges of levels), and (*) is tight at 8 of every 10 indices.

## 6. Towards the general case: what is missing

Combining Theorem N, Corollary F1 and F2: a schedule with mu = 3 - eps must have both deep and
shallow bounces infinitely often, and the shallow ones must win in surcharge. Theorem N's proof
locates them more precisely:
- Between deep bounces, the turns at 1/2 come in L-pairs and R-pairs (pattern LLRR).
- Every such pair contains a shallow bounce of depth >= eps, and its deepest one is in the turn
  of the robot that comes second in the pairs (B).
- B therefore drifts behind A by >= 2 eps per pair. Since d stays in [eps, 1 - eps], a deep
  bounce must occur within about 7/(2 eps) pairs.
- A deep bounce of robot rho makes rho repeat a side: an L-block of three turns L L L appears,
  and after it the pairs have the other robot first. So **deep bounces swap the roles of A and
  B**.

Family 2 is exactly the extreme case. Its pattern of sides at 1/2 is LLL RR LLL RR ... (period 5
in the merged order):
- every L-block is a triple carrying a deep bounce;
- every R-block is a pair carrying the shallow bounce;
- the roles swap every period.

Proposition P (Section 5b) shows that this structure dies for eps > 0. Around a triple the
next R-block is out of reach, so the analogue of (Gamma) never helps. The fifth top visitor must
come from the pair's shallow right bounce (levels below H_R) or from the triple's deep left
bounce (levels above 1 - D_P). This forces H_R + D_P >= 1, which three instances of (*) cannot
accommodate when eps > 0.

**The common mechanism ("coverage").** Take the window anchored after the last departure of a
block of equal sides at 1/2.
- If the next block of the same side has size >= 3, it supplies 5 visitors by itself: an
  L-block of r >= 2 turns gives r + 2 + v visitors at small levels, because its internal deep
  bounces are shared.
- If it is a pair, the fifth visitor at level a must come from one of:
  - (i) a shallow bounce in the pair of depth >= a, which covers the levels [delta', H] at cost
    2H;
  - (ii) a deep bounce of the other side, within reach, of depth >= 1 - a, which covers
    [1 - D, 1/2) at cost >= 2D - 1;
  - (iii) the next block within reach, which covers levels above a threshold set by the timing.
- Every level in [delta', 1/2) must be covered.

Theorem N is the case "only pairs": coverage by (i) and (iii), closed by a global time
balance. Proposition P is the case "pair after a triple": coverage by (i) and (ii), closed
locally by (*).

**Suggested route.**
1. Classify the local block patterns. Blocks of size 1, blocks of size >= 4, deep bounces that
   jump over a single opposite turn, and deep bounces through a level very near 0 or 1 are not
   yet treated.
2. For each pattern, (H3') at the covering levels, (*) and the cost identities are linear in
   (d, e, h, D). So "the pattern is impossible for eps > 0" is an LP feasibility question per
   pattern.
3. Patterns that are only globally impossible, like the all-pairs stretches of Theorem N, need a
   discharging or potential argument. Theorem N, Step 5, is the prototype: the second robot
   accumulates delay >= 2 eps per pair. A role swap needs a deep bounce, and a deep bounce next
   to a pair is what Proposition P kills.

I did not do this classification. It looks finite but sizable. Given Theorem N and
Proposition P, I now think a complete proof along these lines is likely. That is an opinion,
not a result.

## 7. Computations (one core, about 126 CPU-seconds in total)

All use the caller's exact evaluator `../../middle_general/vev.py` (via `common.py`) or a small
pure-Python version for per-anchor detail (`pyev.py`).

| script | what | result |
|---|---|---|
| `fam2_windows.py`, `fam2_detail.py` | family 2: per-anchor window lengths and visitor lists at several levels (h = 0.25, 0.7) | tight anchors at small b are the X right after the deep bounce and the Y right before it; for h > 1/2 one robot supplies all 5 visitors (word LLRL with the shallow L(1 - h)) |
| `scan_xryl.py` | X, [R(D)], Y, L(D) lanes against shifted copies or the mirror, D = 0.01 to 0.15, 121 phases | min 3.023 (D = 0.01), increasing with D |
| `profile_xyl.py` | per-level profile of X, Y, L(D) against its mirror | fails at level D^+ (3.07) and at 1/2 (3.08) |
| `waits.py` | mirrored alternation with waits w at the ends | about 3 + 1.5w, worst at 1/2 |
| `shallow_search.py 1 25` | local search, lanes of 1-3 crossing cycles with shallow bounces (depth < 1/2) and waits, 427 patterns | converges to the mirrored alternation, **3.000004** |
| `shallow_forced.py 7 20` | the same with shallow bounces forced to depth >= 0.05, 246 patterns | min **3.076**; the optimiser pushes the depths to the minimum |
| `lp_bound.py`, `lp_bound2.py`, `lp_dual.py` | the LP of Section 5 | 2.6228 (two-sided), 2.7495 (one-sided), Farkas multipliers |
| `check_F_fam2.py` | Theorem F on family 2, all (a, a') on a grid | no violation; minimal slack 0 |

Nothing went below 3. The searches agree with Theorem N: schedules without deep bounces stay
>= 3, and shallow bounces only hurt.

## 8. Caveats and points to check

1. **Theorem N, Step 3 (the Claim)** is the delicate part.
   - The bound (1) uses omega_j (turn excess plus hover) so that wiggles of X_j back to level a
     after reaching 1/2 are covered.
   - The reach computation for the pair (i+8, i+9) uses (*) at i and at i - 1. In the case
     beta = beta'_{i+1} it uses the exact form of (*), not a weakening.
   - Please re-derive the two inequalities "first a-visit of Y_{i+8} minus (beta + mu)" line by
     line.
2. **Theorem N, Step 4** takes a decreasing to max(H, delta') and needs delta' < eps (we take
   delta' < eps/2). This is allowed because delta' is chosen after mu, and Lemma T works for
   every delta' in (0, 1/2).
3. **Theorem F** is long.
   - The two places most likely to hide an error are the cost bound in the "wiggle" case
     (coefficient 1/2 on the hover parts) and the double-bounce bookkeeping.
   - The result was checked numerically only on family 2 (and on family 1 by hand).
   - The constants in Corollary F1 are generous; only "mu >= 3 - O(eta)" is used.
4. **Theorem G** depends on Theorem F and (M) only. It does not use Lemma A or Lemma 3'.
4b. **Proposition P** has two delicate points. One is the reach computations (b) and (c),
   which show that nothing beyond the second R-pair and L_P can supply the fifth top visitor.
   The other is the use of (*) at p+1, p+2 and p+3. It assumes the L-block after the second
   R-pair has size >= 2. Other continuations (size 1, or a deep right bounce jumping a single
   L) are not covered.
5. The LP numbers 2.6228 and 2.7495 come from a finite grid LP solved in floating point. They are
   not certified.
6. All statements are in the token model. For the original problem they need Lemma T and the
   parent reduction, as for Theorem O.
   - "No deep bounces" means: no real robot's sub-excursion into the middle interval M, between
     consecutive touches of the boundary of M, returns to its entry side after reaching the
     midpoint of M.
   - "No shallow bounces of depth >= eta" means: every such returning sub-excursion either
     reaches the midpoint or stays within eta D of its entry side.
7. No literature search was made for this sub-question. The caller's reports cover it.
