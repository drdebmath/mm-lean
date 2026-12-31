# Referee report: fault-tolerant patrolling of a segment for even f

Report refereed: `proof/patrolling-faulty-even-f.md`, with its code in `search/patrolling-faulty/`.
My scripts are in `search/patrolling-faulty/review/`. Source checked: Czyzowicz, Gąsieniec,
Kosowski, Kranakis, Krizanc and Taleb, Algorithmica 79 (2017) 925–940 (local copy
`Czyzowicz2017Patrolmen.pdf`, read in full for Sections 1–2 and 4).

## Verdicts

| claim | verdict |
|---|---|
| Model and the "f+1 distinct visitors in every window" equivalence (§1) | **Correct.** |
| Paper's bounds as quoted (§1 table) | **Correct.** |
| Lemma 0 (an optimal strategy exists) | **Correct.** |
| Theorem A (even f, f < k/2 − 1: optimum > (f+1)/(k−f−1)) | **Correct.** Only presentational gaps (G1–G3). |
| Reduction "conjecture ⇔ middle lemma" | **Only ⇐ is proved.** The "iff" is overstated, and the lemma's hypotheses are vague (E1). |
| Theorem B (k = 2f+3, f even ≥ 2: Λ = (f+2)/(f+3)) | **Correct.** I re-derived all three cases line by line, Case 2 included. Two small gaps, G4 and G5, are closed below. |
| Numerical claims (§5) | Reproducible and consistent. My independent searches found nothing below the bounds. |
| Literature verdict | **Agree.** No forward citation improves the bounds. |

Confidence that Theorem B is correct: about 95 %. Confidence that Theorem A is correct: about 95 %.

## 1. The model and the equivalence

The paper (§1.1) defines the idle time as the supremum, over the faulty set F (chosen knowing
P), the point p and the time t ≥ 0, of the T such that no reliable robot visits p during
[t, t+T]. The paper takes |F| = f; the report's |F| ≤ f is the same thing, by monotonicity.

The equivalence "Λ(P) ≤ μ ⇔ for every μ' > μ, every closed window of length μ' at every point
has f+1 distinct visitors" holds in both directions:
- (⇐) Every F misses at least one of the f+1 visitors.
- (⇒) If some window has at most f distinct visitors, the adversary makes all of them faulty.

Distinctness of robots is essential, and the report uses it correctly. In Theorem B it is
deliberately weakened to "distinct excursions", which is a necessary condition, so the lower
bound remains sound.

Several proofs restrict to late times. This only discards constraints, so every lower bound
proved this way is valid.

## 2. The paper's bounds

These are confirmed against the PDF:
- **Thm 1:** 2(⌊f/2⌋+1)/(k−2⌈f/2⌉), with I_L = [0, ⌈f/2⌉/(k−2⌈f/2⌉)].
- **Thm 2:** (f+1)/(k−f−1). It is proved through the Claim (f+1 robots in each end interval
  of length (f+1)/(2(k−f−1))) and Lemma 1.
- **Thm 3:** (f+1)|E|/k ≤ Λ ≤ (f+1)CPT/k.
- **§4:** says the problem is open except for odd f with f < k/2 − 1.

The report's quotations and the numerical instances in its §1 are correct.

## 3. Lemma 0 and Theorem A

**Lemma 0.** Correct as written:
- Arzelà–Ascoli gives uniform convergence on compacts, by a diagonal argument.
- Limits of 1-Lipschitz maps are 1-Lipschitz.
- For each fixed window, pigeonhole over the finitely many (f+1)-sets gives the visitors.
- Closedness of the level sets passes the visits to the limit.

**Theorem A, step by step.**
1. Closed windows of length λ*: correct (nested windows; closed visit sets).
2. Ends: correct.
   - The f+1 visitors of 0 in [t0 − λ*/2, t0 + λ*/2] lie in [0, λ*/2] at t0.
   - λ* < 1 because k > 2f+2, so the two groups of f+1 robots are disjoint, and the open
     middle holds at most r robots.
3. Counting: correct.
   - The Banach indicatrix (area formula) applies to Lipschitz curves.
   - The occupancy bound gives Σ_i ∫ 1[π_i ∈ M] |π_i'| ≤ ∫ #{i in M} ≤ rλ*.
   - (f+1)(1−λ*) = rλ* is an identity.
   - The equality cases (a) and (b) follow: Σ n_i(p) = f+1 equals the number of distinct
     visitors a.e., so each n_i ∈ {0, 1}.
4. No turning: correct. Two points need saying (G1):
   - The three times must lie in one stay in M, so the doubly visited points are in M.
   - Monotonicity on every short sub-interval, together with unit speed from (b) (no pauses,
     hence no direction change at a pause), gives monotonicity on the whole stay. A stay cannot
     last forever, so every late stay is a full crossing of duration D.
5. Periodicity: correct.
   - For a good p, visits are locally finite (f+1 per window), so N(t) is a step function
     equal to f+1 on a dense set.
   - Each jump of N(t) has size mult(e+λ*) − mult(e), so it is zero.
   - G2: state that only t ≥ λ*/2 + D (late) is used, and that "good" also excludes the
     countably many points visited at rational times.
6. Direction separation: correct.
   - R_q = R_p + δ and L_q = L_p − δ, because every late visit in M lies on a unit-speed
     straight crossing.
   - The signed measure σ is invariant under translation by 2δ for a.e. δ in an interval, and
     an atom would force uncountably many atoms in a bounded interval.
   - G3: the measures live on a half-line [T0, ∞), so "invariant" means invariance on
     [T0 + 2D, ∞). The atom argument is unaffected.
7. Flow: correct.
   - Every passage through a good p is a counted crossing, and the number of robots left of p
     is bounded, so a = b. Then f+1 = 2a, which is impossible for even f.

Theorem A is rigorous, up to the cosmetic points G1–G3. The case f = 0 is consistent with the
classical value 2/k. For k = 2f+3, Theorem A is superseded by Theorem B.

## 4. The reduction

**E1 (overstatement).** §0 says "optimal if and only if a middle lemma holds", and the heading
of §4 says "conjecture ⇔ middle lemma". Only "middle lemma ⇒ Λ = (f+2)/(k−f)" is proved.

The middle lemma is a statement about abstract configurations in an interval. Some of those
configurations need not extend to strategies on [0,1] with f+1 robots on each side at all
times, so the conjecture does not imply the lemma.

Also, "left and right crossings balance up to k" is not a precise hypothesis. It should be
stated as: at all late times the number of robots left of M lies in [f+1, f+1+r], and
similarly on the right; this is what the strategy actually provides.

Fix: replace "if and only if" with "follows from". Sharpness of the lemma at Theorem 1's
strategy can stay as a remark. State the side-count hypothesis exactly.

The algebra checks: (k−f)μ ≥ f+2 ⇔ rμ ≥ (f+2)(1−μ), with r = k−2f−2.

## 5. Theorem B, re-derived

**Setup.** k = 2f+3, r = 1, K = f+1 = 2m+1, and M = [μ/2, 1 − μ/2], closed.

Using μ' ∈ (Λ(P), μ), each open side region holds at least f+1 robots, so M holds at most one
robot at late times.

A robot changes side only by passing through M, by continuity, and bounces do not change side
counts. So:
- during an excursion both sides hold exactly f+1;
- before an X the left side holds f+2, and after it f+1;
- hence two X's cannot be consecutive among crossings.

Alternation is correct.

**Excursions.** For one robot, the times it spends in M form a closed set, and its components
are closed intervals. Excursions of different robots are disjoint, because two robots cannot be
in M at the same instant.

The components may accumulate: infinitely many depth→0 touches of a boundary point are
possible for a Lipschitz path. The span lemma remains valid if "sum of durations" is read as
"the measure of the union of the excursions in between". This is G4, cosmetic.

**(C) and the span lemma.** Both are correct, as written. Non-monotone crossings are harmless
for two reasons:
- (C) uses first_W and last_V;
- the span lemma uses only that after last_V(b) the robot still has to reach its exit side,
  and before first_W(b) it has to come from its entry side.

**Case 1** (some bounce B of depth 1). The chain at c from the deep excursion before B has 2m
middle visitors:
- B, of duration ≥ 2;
- 2m−1 deep excursions of duration ≥ 1;
- tail and head ≥ 1/2 each.

So μ ≥ 2m+2. ✔

**Case 2** (a right bounce R of depth h ∈ [1/2, 1); left is the mirror image). Set
β = 1 − h − ε.
- R does not visit β.
- V0, the last visitor of β before R, precedes R, and V1 follows R. So R lies strictly
  inside the chain V0 … VK at β.
- The middle visitors of β (2m of them) are:
  - crossings;
  - left bounces of depth ≥ β: shallow (s of them, duration ≥ 2β) or deep;
  - right bounces of depth ≥ 1−β > 1/2: deep.
- The deep non-visitors of β inside the chain are exactly R and the right bounces of depth in
  [1/2, 1−β); there are n_w of them. A deep left bounce has depth ≥ 1/2 > β, so it visits β.
- Tail and head are each ≥ β.

Hence

  μ ≥ 2β + (2m−s) + 2sβ + 2h + (n_w − 1) = 2m + 1 + n_w − s(1−2β) − 2ε. ✔

- If n_w ≥ s+1: μ ≥ 2m + 2 − 2ε + 2sβ ≥ 2m + 2 − 2ε. ✔
- Otherwise s ≥ 1 and n_w ≤ s.
  - The deep excursions strictly inside the chain are exactly the 2m−s deep middle visitors
    plus the n_w deep non-visitors. So r' = 2m − s + n_w ≤ 2m. I checked this bookkeeping,
    which was the delicate point flagged in the report.
  - They are consecutive in the deep sequence, D_{a+1} … D_{a+r'}, where D_a is V0 if V0 is
    deep and otherwise the last deep excursion before V0.
  - R = D_{a+j} with j ≤ 2m, so R is a middle visitor of the chain at c from D_a to D_{a+K}.
  - A shallow left bounce L, visiting β, lies strictly between V0 and VK. So it lies strictly
    between D_a and D_{a+r'+1}, and r'+1 ≤ K. It is a non-visitor of c inside that chain,
    with duration ≥ 2β.
  - The span gives μ ≥ 1/2 + 2h + (2m−1) + 2β + 1/2 = 2m + 2 − 2ε. ✔

The bookkeeping of Case 2 is complete and correct. No other deep excursion can be missing from
the count r', because every deep excursion either visits β or does not.

**Case 3** (all late bounces shallow). Only crossings visit c, and they alternate. The left
bounces of depth > δ in a bounded stretch are finitely many, since each lasts at least 2δ. So
the maximum depth H between X_j and Y_{j+m} is attained, and H < 1/2.

For b ∈ (H, 1/2], no bounce in the stretch visits b:
- left bounces have depth ≤ H < b;
- right bounces visit only [1−h, 1], and 1 − h > 1/2 ≥ b.

So the visitors of b after X_j are Y_j, X_{j+1}, …, Y_{j+m}, and the K-th of them is Y_{j+m},
which enters from the right. Hence μ ≥ 2(1−b) + 2m + 2H, which tends to 2m+2 as b ↓ H. ✔

G5: the report says "largest depth" without justification. The finiteness remark above
supplies it.

**Exhaustiveness.** The three cases cover every possibility: some late bounce of depth 1, of
depth in [1/2, 1), or none of depth ≥ 1/2. The upper bound at k = 2f+3 is Theorem 1, with
value (f+2)/(f+3). The restriction f ≥ 2 (m ≥ 1) is used only in Case 1 (2m−1 ≥ 0), and is
correctly noted.

**Conclusion.** Theorem B is proved: for even f ≥ 2 and k = 2f+3, Λ^f_k(I) = (f+2)/(f+3). For
example, 4/5 at (k, f) = (7, 2) and 6/7 at (11, 4).

## 6. My computations (about 9.5 CPU-minutes, one core)

**`review/middle_exact.py`** — an independent evaluator of the excursion relaxation of the
r = 1 middle lemma (scale D = 1).
- Excursions are arbitrary unit-speed polygonal paths between boundary points. Crossings
  alternate, may be wiggly, and may turn inside M; bounces have any depth and 1 or 3 interior
  turns. Patterns are periodic.
- The chain condition is evaluated exactly at all breakpoints, plus a grid.
- The search uses random patterns and local search on the turning points.

| run | patterns searched | minimum found |
|---|---|---|
| K = 3 (f = 2), 90 s | 1,365 | 4.000 (bound 4) |
| K = 5 (f = 4), 60 s | 718 | 6.000 (bound 6) |
| control K = 4 (even K, odd f), 30 s | 482 | 4.000 = K, below 2m+2 = 5 |

The control shows that the evaluator is not biased upward, and that parity is exactly what
Theorem B uses.

**`review/full_search.py`** — the full model with k = 7 and f = 2.
- Each robot walks its own closed polygonal cycle (2–4 waypoints) at its own speed ≤ 1 and
  phase. Hand-offs, intermediate-depth turns in the middle and unequal periods are all
  allowed.
- The exact idle time at grid points over late times is the time from a visit to the 3rd
  distinct robot strictly after it.
- Theorem 1's strategy evaluates to 0.8000 (coarse and fine).
- A 240 s local search seeded with Theorem 1 never went below 0.8000.

**`review/full_search_rand.py`** — random starts with a smoothed objective, 150 s. The best
value was 1.35; random starts are not competitive in this time.

The full-model search is weak evidence only. The proof is what carries Theorem B.

No counterexample was found, in particular no schedule with one robot in the middle and
bounces of intermediate depth.

## 7. Literature

I listed the forward citations with Semantic Scholar (33 citing items) and ran a web search.
The citing items are:
- faulty or Byzantine search;
- evacuation and rendezvous;
- bamboo trimming;
- fence patrolling with unequal speeds (Kawamura–Soejima; Haeupler et al.);
- high-priority segments;
- continuous patrolling games;
- dynamic rings;
- an IROS 2020 robotics paper;
- the 2019 survey chapters ("Patrolling"; "Moving and Computing Models: Agents", in LNCS 11340).

None of these treats faulty patrolling of a segment for even f, or improves either bound. I
could not read the 2019 chapters either; they are surveys, so they are unlikely to contain new
bounds. I agree with the report's verdict.

## 8. Requested corrections (the report itself was not edited)

1. **E1:** in §0 and §4, "if and only if" / "⇔" should become "follows from" / "⇐". State the
   middle lemma's side-count hypothesis precisely.
2. **§0, formatting:** the bold markup in the status paragraph is broken
   ("**Not closed; … one case is **solved: …**.**").
3. **§6 caveat** "Theorem B has not been refereed independently": now refereed (this report).
   The confidence can be raised.
4. **G1–G3** (Theorem A steps 4–6): add one sentence each, as described in §3 above.
5. **G4** (span lemma): read the "sum of durations" as the measure of the union of
   excursions, which allows accumulating zero-depth touches.
6. **G5** (Case 3): add that the maximum depth is attained, because each bounce of depth
   > δ lasts ≥ 2δ.
7. **§4, "Refereeing points":** the remark "In Case 2, n_w ≤ s implies r' ≤ 2m" is correct.
   The identity behind it is r' = 2m − s + n_w; state it.

Sources: [Semantic Scholar citations API](https://api.semanticscholar.org); [Kranakis's copy of the paper](http://people.scs.carleton.ca/~kranakis/Papers/fp-appendix.pdf); [Springer, ISAAC 2015 version](https://link.springer.com/chapter/10.1007/978-3-662-48971-0_30).
