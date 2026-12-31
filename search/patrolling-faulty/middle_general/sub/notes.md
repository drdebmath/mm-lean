# Middle lemma for r = 2, general K = 2m + 1: working notes (subagent)

## 0. Status

- **m odd (K = 3, 7, 11, ...; f = 2m ≡ 2 mod 4): the claim mu >= m + 1 is proved below
  (Theorem O), for all schedules in the token model.** No assumption on bounces, waits or
  wiggles. For m = 1 it re-proves Theorem D by a different route. With Lemma T and the parent
  reduction this gives Lambda^f_{2f+4} = (f+2)/(f+4) for every f ≡ 2 (mod 4)
  (f = 2, 6, 10, ...).
- **m even (K = 5, 9, ...; f ≡ 0 mod 4): still open.** Section 6 records what survives (a
  rigidity lemma at level 1/2, a two-window chain inequality, a conditional descent) and why the
  odd-m argument does not carry over: the anchored robot's span has even length, so there is no
  forced expensive turn.
- The caller's Theorem E was re-derived and is correct (Section 5). A sharper parity form is
  noted there.
- Numerics (about 2 CPU-minutes, one core): structured and random searches for K = 5 and
  K = 7 never went below m + 1 (Section 7).

The key new ideas are:
1. a **cost formula for turn words** (Lemma 1): a bounce through level b costs a
   "surcharge" 2D - 1, the same on both sides;
2. **rigidity for odd m** (Lemma 2): in a window anchored at the last visit of a right-exiting
   segment, the two robots can supply at most (2s - 1) + 2s = 2m + 1 visitors, so equality is
   forced and the anchored robot's span is tight;
3. a **reach with margin**, reach(D) = D for D < 1/2 and kappa - D for D >= 1/2,
   kappa = 1 - eps/2; and a level-1/2 lemma (Lemma 3) that keeps all reaches <= (1 - eps)/2;
4. a **descent** in the spirit of Theorem D (Lemma 4 and Section 4), finished by a
   tie-breaker.

## 1. Setting and notation

V1, V2 : [T0, inf) -> [0,1] are 1-Lipschitz (the virtual robots of Lemma T). Segments are the
closures of the components of {t : V_i(t) in (0,1)}; a segment is a crossing X (0 -> 1), a
crossing Y (1 -> 0), a left bounce (0 -> 0) or a right bounce (1 -> 1). The depth D of a left
bounce is max V, of a right bounce 1 - min V. Hypothesis (H3'): for every level b in
[delta', 1 - delta'] and every closed window of length mu (late), at least K = 2m + 1 distinct
segments visit b. By (0a)-(0b) of Theorem D, every half-open window (t, t + mu] also has K
visitors.

Fix a level b. For a b-visiting segment S, f(S) and l(S) are its first and last visits of b
(f_b, l_b). Two facts from Theorem D are used throughout.

- (0c) If S, S' are consecutive b-visiting segments of one robot, then on (l(S), f(S')) the
  robot stays on one side sigma of b and touches only that end. The interval is a **turn** of
  side sigma, and its length is at least 2 d(b, sigma) plus the total duration of the bounces
  inside it, which all miss b. Here d(b, L) = b and d(b, R) = 1 - b.
- (G2) A bounce through b of depth D on side sigma has hover l(S) - f(S) >= 2(D - d(b, sigma)).

The side of the turn after S is the **exit side** of S. It is the end at which S finishes,
because after l(S) the segment stays strictly on one side of b. Similarly the turn before S
has the entry side of S. A segment entering and exiting on the same side is a bounce through b.

**Odd m.** Write m = 2s - 1 (s >= 1), so K = 4s - 1, and suppose mu = 2s - eps with eps > 0.
Put kappa := 1 - eps/2.

## 2. Two lemmas on turn words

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

## 3. One descent step (odd m)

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
  rho. By (ii), A visits b before and after rho. Let S_0 be A's last b-visitor before rho. After
  l(S_0) the robot A is above b until it touches 1, so S_0 exits right, and rho lies in the
  turn tau_0 = (l(S_0), f(S_1)).
  - If l(S_0) < T, then (T, T + mu] lies inside tau_0, because f(S_1) > end(rho) > T + mu.
    That contradicts (ii). So t := l(S_0) >= T.
  - So the window (t, t + mu] is free, and Lemma 2(c) gives 2D <= W_A < 2b. Hence D < b.
- For the consequence: if min(D, 1 - D) > beta, pick b in (beta, min(D, 1 - D)). Then
  b <= D < 1 - b, which contradicts (iii). ∎

## 4. Theorem O (odd m): mu >= m + 1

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
- Choose T with r_L(T), r_R(T) < eps/4, and a level b in (max(r_L(T), delta'), eps/2).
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

### Remarks on the proof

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

## 5. The caller's Theorem E: check

Re-derived; it is correct. With the notation above, in the crossing-only regime at level y,
**visitors(W) = #turns starting in W + h(t + mu)** holds exactly, where h counts the robots in
a hover at t + mu. Since turns alternate per robot, this gives visitors <= 2n(W) + B(W) with
B <= [L-zone at t] + [Y-hover at t + mu]. Two remarks.

- **Sharper parity.** From 2n + B >= 2m + 1, integrality gives n >= m + 1 - ceil(B/2), which is
  stronger than n >= m + 1 - B. It does not improve the bound m + 1 - 2y, which is attained at
  every y < 1/4 by the mirrored alternation.
- **Waste version.** If W_L(y) and W_R(y) are the time fractions (both robots) spent in left
  bounces of depth < y and right bounces of depth < 1 - y, the same computation gives
    mu >= m + 1 - 2y + (w_L + w_R)(mu - 2 + 2y)/2 + w_R.
  The family "R1 = X, Y, Lb(D); R2 = 1 - R1" meets this with equality at y = D+.

The averaged argument cannot handle bounces through y. Relief from a bounce through y is not
linear in the bounce rate, which is what the caller observed. Theorem O avoids averaging for
odd m by using a single rigid window.

## 6. Even m: partial results and why the odd-m proof fails

Write m = 2s, K = 4s + 1, mu = 2s + 1 - eps.

**Lemma 3' (level 1/2, even m; proved).** At b = 1/2, for every late anchor, the anchored
robot has exactly 2s visitors and the other exactly 2s + 1, since 2s + (2s + 1) = K. The
anchored span has waste <= mu - 2s = 1 - eps. Hence late bounces of depth < 1/2 have depth
<= (1 - eps)/2, exactly as for odd m. The proof is that of Lemma 3.

**Why Lemma 2 fails.** At b < 1/2 an X-anchored robot has <= 2s visitors, but its word has even
length 2s and can be balanced (e = 0 is allowed), so there is no forced expensive turn. The
other robot can reach 2s + 2 visitors with the word L R ... L, whose cost is 2s + 2b < mu. The
maxima add up to 4s + 2 > K: one unit of slack, so the window is not rigid. The parity gain
must come from the interaction of the two robots.

**Separation lemma (even m; proved).** Let b < 1/2. Let A right-exit at a (a = l(S_0)), and
let B be "up" at a: its last b-visitor before a right-exits at c_0 <= a, and B has no b-visit
in (c_0, a]. Suppose no left bounce visits b during [c_0, a + mu]. Then
    a - c_0 >= 1 - 2b + eps + W_B(c_0),
where W_B(c_0) is B's waste (bounces missing b and inner hovers) over its next 2s + 1
b-visitors after c_0.

*Proof.*
- A has <= 2s visitors in (a, a + mu]: its word starts with R and has no LL, so n_R >= n_L and
  the cost is >= the number of letters, which is <= mu < 2s + 1.
- Hence B has >= 2s + 1 visitors. B's word from its exit at c_0 starts with R and has no LL.
  - For an odd length 2s + 1 it has n_R - n_L >= 1, so the cost is >= 2s + 2 - 2b + W_B.
  - For a length >= 2s + 2 the cost is >= 2s + 2 + W_B.
- The cost is <= a + mu - c_0. ∎

**Chain corollary (even m; proved for this configuration).** Suppose a_* < c_0 < a, where:
- A right-exits at a_* and at a, and A's visitors between them are S_1 = Y and S_2 = S_0 = X;
- B right-exits at c_0, with A up at c_0 and B up at a;
- no left bounce visits b during [a_*, a + mu].

Then the separation lemma, applied twice, gives
  a - a_* >= 2 - 4b + 2 eps + W_A(a_*) + W_B(c_0).
Moreover a - a_* = 2 + (A's waste in (a_*, a)), and that waste is <= W_A(a_*), because X is an
inner visitor of A's span. Hence

  **W_B(c_0) + (A's span waste after a) <= 4b - 2 eps.**

So at b < eps/2 this configuration is impossible. At larger b, B's right bounces in its first
R-turn after c_0 have depth <= 2b - eps.

**Why the descent stalls for even m.** The odd-m bound "depth < b" becomes "depth <= 2b - eps".
A descent r_R <= 2 r_L - eps and r_L <= 2 r_R - eps only rules out r < eps. That agrees with the
first-order balance found heuristically: in the family "R1 = X, Y, Lb(D), R2 = mirror", each
robot's bounce waste (2D) enters the chain at level D+ with weight 1/2. Both robots' bounces are
needed to reach m + 1, and the family is exactly at m + 1 there (numerically 3.000 at b = D+).
The other configurations also need handling:
- B down at A's X-end;
- skipped crossings via deep right bounces through b, which are non-harmful but change the
  timing.

**Suggested route for even m.**
1. Exhaust the four up/down configurations at each X-end, using Lemma 3' to rule out long
   L-zones. A sketch indicates that at free levels b < eps/2 every configuration without a
   right bounce through b is contradictory, which would give an exact "relief requirement".
2. Combine it with the chain inequality at the level just above the relieving bounces, through
   a global count. Here relief needs about one harmful bounce per two crossings per side, while
   the chain tolerates at most one per span.

This is a substantial project, and I did not complete it. The heuristic balance is exact at
first order, so a proof must be sharp (no averaging slack). I found no counterexample.

## 7. Computations (about 1.7 CPU-minutes in total, one core)

All of them import the caller's exact evaluator `../vev.py`. The scripts are in this directory.

| script | what | result |
|---|---|---|
| `fam1.py` | R1 = X, Y, Lb(D), R2 = 1 - R1 at 40 phases; D = 0.02 to 0.2; K = 5 and 7 | min 3.051 (K = 5) and 4.060 (K = 7), both at D = 0.02; worst level b = D, as Step 2 predicts |
| `fam1b.py` | per-level profile of the same family at phase 0 (K = 5, D = 0.05) | 2.1 below D, 3.000 at b = D+ (the refined Theorem E is tight there), 3.2 = 3 + 4D at b = 1/2 |
| `../search.py 7 11 25` | caller's random lanes, K = 7, 25 s | 80 patterns, best 4.000 |
| `famsearch.py 5 1 40` | 1-2 cycles per lane, each X, [Rb(d)], Y, [Lb(d)] with waits; local search over depths, waits and phase; K = 5, 40 s | 192 patterns, best 3.000 (the mirrored alternation) |
| `famsearch_deep.py 7 3 30` | the same, seeded with deep bounces (0.5 to 0.7); K = 7 | 93 patterns, best 4.000 |
| `wiggle.py` | mirrored alternation whose crossings carry an internal wiggle of height p (hover without a touch); K = 5 | 3.117, 3.297, 3.597 for p = 0.02, 0.05, 0.1; worst at b = 1/2 |
| `check_lemma1.py` | randomised check of Lemma 1 on 400 random unit-speed polygonal paths with waits; 12,000 (level, run) pairs | min(lhs - rhs) = 0 (equality is attained; no violation) |

Nothing went below m + 1. For odd m this is now explained by Theorem O. For even m it is
evidence only.

## 8. Caveats and points to double-check

1. **Theorem O is new and has not been refereed.** The steps I consider most delicate:
   - Lemma 1's surcharge bookkeeping. It uses (G2) for every inner bounce through b, and the
     identity n_R - n_L = delta + #RR - #LL.
   - Lemma 2(a), the case q - 1 = 2s with delta = -1, where the bound is exactly mu. It needs
     the strict inequality f(S'_q) - l(S'_1) < mu, which holds for half-open windows.
   - Lemma 4(iii)'s lateness argument (turns are shorter than mu, so the anchor is late).
   - Step 2's use of the mirror bound on deep left bounces for the case-(II) waste.
   - Step 0(b), which needs s >= 2; for m = 1, Theorem D's Step 1 is used instead.
2. **The truncation delta' must be chosen after eps**, that is, delta' < eps/4. This is allowed
   because Lemma T works for every delta' and mu is fixed first.
3. Theorem O uses neither the side-pool structure nor any property of the virtual robots
   beyond (H3'), 1-Lipschitz paths and the segment definition. It is a statement about two
   arbitrary 1-Lipschitz paths.
4. **Even m remains open.** The partial results in Section 6 are proved only as stated (the
   separation lemma assumes no left bounce visits b in the relevant interval). The "suggested
   route" is a plan, not a proof.
5. No literature search was made for this sub-question (the caller's reports cover it).
