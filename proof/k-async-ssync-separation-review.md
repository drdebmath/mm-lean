# Referee report: `proof/k-async-ssync-separation.md`

Referee scripts: `search/k-async/review/` (`ec_threshold_algorithm.py`, `ec_tf_replay.py`,
`mlcv_adversary.py`, with outputs `out_*.txt`). Total run time about 20 s on one core.

## Summary of verdicts

| Claim | Verdict |
|---|---|
| Scheduler definitions and the chain SSYNC ⊆ 1-NestA ⊆ k-NestA ⊆ k-ASYNC ⊆ ASYNC | **Correct.** |
| Theorem 1 (EC ∈ SSYNC, rigid / δ / ξ moves) | **Correct**, but see the next row: under rigid and δ moves it is not a separation. |
| Theorem 2 (EC ∉ 1-NestA "even with rigid moves") | **False as stated.** EC is solvable under full ASYNC with rigid moves and with δ-non-rigid moves (Algorithm B below). Lemma 3 fails at ρ = 1/2. **Repairable for ξ-rigid moves with ξ < 1**, which is the motion model of Kirkpatrick et al. |
| Proposition 1′ (EC ∈ A_M) | Correct. |
| Theorem 4 (step d/(2(k+2)) solves MLCv under k-ASYNC) | **Correct.** The proof checks out, and an exhaustive adversary search finds nothing. |
| Corollary 5 | Items 1 and 3 need the motion model to be changed (ξ-rigid with ξ < 1 for EC, or rigid moves with TF instead of EC). Item 2 is correct. |
| Remark 6 (the geometry of Lemma 6 / Lemma 16 of Flocchini et al. is reversed; the corrected argument puts TF ∉ 1-NestA under rigid moves) | **Correct.** One gap for FSTA (Lemma 16): see E4. The comparison "EC is preferable to TF" is wrong: the two need opposite motion models. |
| Literature verdict | Mostly fine. It misses that Kitamura–Sudo–Wada's DMSD impossibility (arXiv 2512.22770) is also a one-look adversary (see L1). |

## 1. Definitions (task 1)

I checked against the journal version (Distrib. Comput. 37:279–308, §3.3.1).
- **k-ASYNC:** "at most k activations (i.e., the starts of the activation intervals) of one robot
  can occur within a single activity interval of another". So k counts **starts**, which are the
  Looks, since the Look opens the interval. It does not count full cycles. The arXiv v1 wording
  lacks the parenthesis, but the meaning is the same.
- **k-NestA:** intervals are pairwise disjoint or nested, and at most k **whole intervals** of one
  robot are nested in one interval of another.
- The report quotes both definitions correctly.

The inclusions hold:
- **SSYNC into 1-NestA.** Rounds embed as equal intervals `[i, i+1/2]`.
- **k-NestA ⊆ k-ASYNC.** A start of y inside an interval I of x means that y's interval is nested
  in I, or else it starts at I's left endpoint and contains I. In the second case it is the only
  interval of y meeting I.
- `ec_tf_replay.py` checks both classes mechanically on the schedules used.

Minor points:
- The report cites "§2.4" of [Kirkpatrick2024Separating] for tasks. That is the arXiv numbering;
  the journal has §3.4.
- Kirkpatrick et al. define a task as a predicate that the configurations must satisfy "from some
  point in time onward". Their own Cohesive Convergence, however, has a ∀t ≥ 0 clause, so safety
  clauses such as (P1), (P2) and (P4) are admissible.

## 2. Theorem 2: a counterexample, and the repair

### E1 (major): EC is solvable under ASYNC with rigid or δ-non-rigid moves

**Algorithm B ("stop on the threshold").** It uses only ratios.
- If ρ < 1/2: m moves to the point X at which ρ = 1/2, towards the far end. The others stay.
- If 1/2 ≤ ρ < 1: the far end moves towards m by L − s. The others stay.
- If ρ = 1: stay.

**Why it satisfies EC under unrestricted ASYNC.**
- m's whole path lies in {ρ < 1/2}, except its endpoint X.
- The ends do not move while ρ < 1/2. So X is fixed during phase 1, and every stale move of m
  targets the same X. When ρ = 1/2 holds, m has no remaining motion.
- The far end's path lies in {ρ > 1/2} after its first instant.
- Hence at most one robot ever holds a pending non-nil move, and (P2) holds.
- **(P4) also holds.** At ρ = 1/2 we have D(C) = m, yet the far end moves. This is allowed,
  because τ = inf{t : D(t) ≠ D(0)} is exactly the instant at which the far end starts. By
  continuity the far end is still at its initial position at τ. This holds equally from an
  initial configuration with ρ = 1/2, where τ = 0.
- **(P3).** With rigid moves, m reaches X in one move. With δ-moves, it reaches X after finitely
  many moves. Then the far end centres.

**Check.** `ec_threshold_algorithm.py` runs 400 + 400 random event-level ASYNC executions, in
exact arithmetic, with Looks during moves and unbounded interleavings, under rigid and under
δ-moves. It checks (P1)–(P4) literally, and (P2) through the stronger invariant "at most one robot
with remaining motion". All executions pass, including starts at ρ = 1/2.

**Where the proof breaks.**
- Lemma 3(a) and (b) are false at ρ = 1/2. With Algorithm B, at ρ = 1/2 the non-designated far end
  moves and D(C) = m computes nil.
- Step 1 of Theorem 2 then fails. In the FSYNC run of Algorithm B, the round j in which ρ crosses
  1/2 starts at ρ(C_j) = 1/2, and its mover is the far end, not m. No interior point of a move of m
  has ρ > 1/2, so the 1-NestA adversary has nothing to exploit.

**Consequences.**
- The statement "EC ∉ OBLOT^{1-N} even with rigid moves" is false.
- Under rigid or δ-moves, EC ∈ OBLOT^A, so EC separates nothing.
- Corollary 5(1), "EC is solvable under SSYNC even with non-rigid moves", is moot: with δ-moves EC
  is in ASYNC.
- Corollary 5(3), as witnessed by EC, fails for rigid and δ-moves. For rigid moves it survives
  with TF as the witness, since TF ∈ A_M (Lemma 5 of Flocchini et al.) and TF ∉ 1-NestA
  (Remark 6).

### Repair (checked by hand; I believe it is correct)

Theorem 2 holds for **ξ-rigid motion with ξ < 1**, which is the motion model of Kirkpatrick et al.
- **Lemma 3′.** Restate Lemma 3 for configurations with ρ ∉ {1/2, 1}. There a small move of any
  robot does not change D, so (a) and (b) go through.
- **Step 1′.** In the FSYNC run the adversary does two things.
  - Whenever m's move segment stays inside {ρ ≤ 1/2}, it stops m at a fraction in [ξ, 1) at
    which ρ ≠ 1/2. At most two points of the segment have ρ = 1/2.
  - Then every C_i has ρ < 1/2, and Lemma 3′ applies.
  - If this went on forever, ρ ≤ 1/2 forever, which violates (P3). So some move of m has a point
    with ρ > 1/2 on its segment. It must be an interior point, because the start has ρ < 1/2 and
    ρ is continuous.
  - The adversary lets that move complete.
- **Steps 2–3 then go through unchanged.**
  - g computes a non-nil move by Lemma 3′(b), since 1/2 < ρ(C_p) < 1.
  - g covers a positive distance, at least a fraction ξ of its move.
  - Algorithm B fails here, as it must: under ξ < 1 it never reaches the threshold. See the third
    line of `out_threshold.txt`: ρ → 1/2.
- Theorem 1 already covers ξ-rigid moves, and Proposition 1′ holds for any motion.

So **EC ∈ OBLOT^S \ OBLOT^{1-N} in the model with exact sensing and ξ-rigid moves with ξ < 1.** This is
exactly the setting of the open question, so the main claim survives in the right model. The
report must state this model.

**What to fix.**
- In Section 0 and in Theorem 2, replace "even with rigid moves" by "with ξ-rigid moves, ξ < 1
  (the scheduler may stop a move after a fraction ξ)".
- Add the counterexample (Algorithm B) to explain why rigid and δ-moves are excluded.
- Fix Lemma 3 (exclude ρ = 1/2) and Step 1 (the adversary avoids landing on the threshold).
- Caveat 4 currently says the opposite ("1-NestA even with rigid moves, which is the strongest
  form") and must be reversed.

### E2 (major, follows from E1): EC against TF, and the δ-model

The report says EC is "preferable to TF" because EC tolerates non-rigid SSYNC. That is backwards.
- **TF** separates SSYNC from 1-NestA only with **rigid** moves. Under δ-moves or ξ-moves, TF is
  not even in OBLOT^S: the scheduler stops b at a height in (2, 4).
- **EC** separates only with **ξ-rigid moves, ξ < 1.** Under rigid or δ-moves it lies in
  OBLOT^A.

The two are therefore complementary: TF covers rigid moves, and EC (repaired) covers ξ-rigid
moves.
- **For δ-non-rigid moves, neither is known to separate.** This should be listed as open.
- There is an underlying reason. Under δ-moves every point of a path becomes a possible SSYNC rest
  point, while the algorithm can also make moves end exactly on role thresholds.

### Smaller points on Theorem 2

- **Step 3.2.** The other end is given the interval `[j, j+1/2]`, but the text says "its interval
  ends at once". Pick one; both are 1-NestA. My replay uses `[j, j]`.
- **Step 2.** If ρ(m_{j+1}) = 1, "points close to it have ρ slightly below 1" is right. A cleaner
  route is the intermediate value theorem: some interior point has ρ = 3/4.
- **The replay.** `ec_tf_replay.py` replays the recipe for the report's algorithm and two variants
  with different step lengths, each checked to solve EC under random SSYNC. For each it builds the
  timed schedule, verifies membership in 1-NestA and 1-ASYNC with an interval checker, and finds an
  open interval of simultaneous motion. So the construction is right *whenever the crossing move of
  m has its threshold in its interior*. E1 shows that this is not forced under rigid moves.
- **`sim.py`.** Its EC 1-NestA check uses only the report's own algorithm. It could not have
  detected E1.

### Is EC well-posed? (task 2)

Yes, under the standard definition. (P1)–(P4) are temporal geometric predicates on the
trajectories, of the same kind as TF and SM in Flocchini et al. and DMSD in Kitamura et al.
(whose predicate is about "joint stops").
- **(P2) under SSYNC is fine.** The scheduler may activate several robots in a round, but they all
  see the same configuration, and only D(C) has a non-nil move.
- **(P2) is load-bearing.** In the 1-NestA run, (P4) is *not* violated, because τ ≤ t_p.
- Caveat 1 of the report is fair: "no simultaneous motion" is very close to a property of the
  schedule. Since the repair also needs the adversary to control move lengths, a reader may
  consider the separation weaker still. The report should say so.

## 3. Theorem 4 (task 3): correct

I re-derived the proof.
- **P is a state function.** P = d − R_r − R_q, so the bound P ≥ d(λ)(1 − 3/c) just after a Look
  needs only R_y(λ) ≤ 2d(λ)/c. Motion leaves P unchanged, and early stops increase it.
- **The Claim is correct.** It counts at most k − 1 earlier cycles of x started inside y's
  interval, one cycle of x in progress at λ_y (bounded by induction at the earlier Look λ_y), and
  y's own move. That gives (k + 2)/c ≤ 1/2.
- **Non-crossing.** It follows from d ≥ P > 0, and monotonicity of the coordinates follows as
  well.
- **Convergence** is correct for ξ- and δ-moves.
- **The MLCv definition** matches Flocchini et al., Definition 1, including the CLC predicate.
- **The adversary of Flocchini et al., Lemma 4,** does need unboundedly many cycles of r inside
  q's cycle: m(f(d)) depends on the algorithm. So it is not a k-ASYNC adversary. Correct.

**Independent test.** `mlcv_adversary.py` runs an exhaustive scale-free search over all k-ASYNC
event sequences of up to 18 events, with Looks during moves (half moves) and the k-bound per pair.
- For c = 2(k + 2), k = 1, 2, 3: the minimum of P/d is 0.62, 0.70 and 0.76, above the proof's
  bound 1 − 3/c.
- The largest ratio d(λ_y)/d(λ) seen is 1.66, below the proof's 2.
- Smaller c fails: P ≤ 0 is reachable for c = 3 when k ≤ 2, and for c = 4 when k = 3. So c must
  grow with k, as the report says. 2(k + 2) is not tight, but it does not need to be.

**Caveat 6 (discreteness)** is correctly flagged. In Kirkpatrick et al.'s model, nothing excludes
accumulation points of activations. A first-violation argument over the infimum of bad Look times
should close it, but it is not written. This is minor.

## 4. Remark 6, TF (task 4): correct

I recomputed from Definition 2 and Lemma 6 of the arXiv version (`Flocchini2023Asynchrony.pdf`).
The LIPIcs text is the same.
- **The formula for α.** With CD horizontal and A above B, ∠BAA′ = arctan(|x_B − x_A| /
  (y_A − y_B)) and ∠ABB′ = π − ∠BAA′. So α = arctan(|Δx|/Δy).
- **The printed proof is wrong.** Lowering a, as TF 2.1 prescribes, makes Δy smaller and
  **increases** α. `ec_tf_replay.py` starts from a valid convex quadrilateral with α = 45°; as a
  descends, α goes 46°, 51°, 59°, 68°, 88°, never below 45°. So the printed Lemma 6 (and Lemma 16)
  is wrong as written.
- **The corrected instance.** For D = (0,0), C = (10,0), A = (9,4), B = (11,h): for every
  h ∈ [1,4) the quadrilateral is convex, CD is the unique longest side (10 against 9.85), it is
  not a trapezoid (BC ∥ AD only at h = 4/9), and α > 45° exactly when h > 2.
- **The corrected argument is sound.** TF 2.2 forbids a from moving *forever*, unlike (P4) of EC,
  so the threshold trick of E1 does not apply. Indeed b cannot stop at h = 2 either.

### E4 (minor gap): the FSTA version, Lemma 16

The report says the error "is in Lemma 16 as well" (true) and that the statement survives (true).
But the swapped argument for FSTA is not written, and it is not a copy of the OBLOT one:
- a must be kept in its initial state, so it is not activated before b's crossing move;
- a may need N activations before it moves, so the adversary pauses b at h* and activates a N
  times.

This is fine under A_LC, but it is not a 1-NestA adversary. So "TF ∉ 1-NestA" is established only
for OBLOT. The report should say so.

## 5. Literature (task 5)

- **Forward citations.** I re-ran Semantic Scholar forward citations of the journal version, the
  PODC version and Flocchini et al. 2023. I also ran two extended web searches and grepped the
  full texts of 2404.02771, 2407.05678, 2409.19277, 2501.18309, 2512.22770, 2508.19805 (Naito et
  al.), 2610.09713 and the TCS 2026 paper. None states a separation of SSYNC from k-ASYNC or
  k-NestA. Cignarale et al. list k-ASYNC only in a diagram. I agree with the verdict, with about
  80% confidence.
- **L1 (should be added).** Kitamura, Sudo and Wada (arXiv 2512.22770, 2025), Lemma 6 and
  Appendix E, prove DMSD ∉ OBLOT^A.
  - Their adversary activates b **once** while a is moving, and the two arrive together, so it is
    a 1-NestA schedule.
  - DMSD ∈ OBLOT^{A_CM} ⊆ OBLOT^S, so it is solvable under SSYNC.
  - So DMSD would be a further published, implicit SSYNC vs 1-NestA separator. However, DMSD as
    defined is solved by the algorithm that never moves, and the authors exclude it only
    informally ("nontrivial"). So it is not a valid separator without an added progress clause.
  - The report's row for this paper says only "k-ASYNC is not considered". It should mention
    this.
- **Not accessed:** the Springer HTML of the journal version (it redirects to a login page; the
  journal text in the scratchpad was used); Katreniak 2011.

## 6. Required changes, in order of importance

1. **E1.** Restrict Theorem 2 and Corollary 5(1),(3) via EC to ξ-rigid motion with ξ < 1. Give
   Algorithm B as the reason. Fix Lemma 3 (exclude ρ = 1/2) and Step 1 (the adversary avoids the
   threshold). Reverse Caveat 4. For rigid moves, cite TF (Remark 6) as the separator instead.
2. **E2.** Replace "EC is preferable to TF" by the complementary picture. Add to Section 7: "for
   δ-non-rigid moves no separator of SSYNC from k-ASYNC is known".
3. **Smaller points.** The inconsistency in Step 3.2; the §2.4/§3.4 numbering; the FSTA gap (E4);
   the literature row for Kitamura et al. (L1).
4. **Confidence.** Lower the stated confidence for Theorem 2, given that the published form was
   false for two of the three motion models it claimed.

Theorem 4, Corollary 5(2) and Remark 6 (OBLOT) stand as written.

## Second round (22 October 2026)

This round reviews the revision committed as 9050dde, the author's reply on the two readings of
(P4), and `search/k-async/p4_reading.py`. New referee script:
`search/k-async/review/p4_readings_review.py`, with output `out_p4_readings.txt`; it runs in about
1 s.

### R1. Was reading R the original wording?

**No.** In b27175d the formula was "$D = D(C_0)$ and $\tau = \inf\{t : D(t) \ne D(0)\}$".
- $D(\cdot)$ is defined on configurations, so $D(t)$ means $D(C(t))$, the designation of the
  current configuration.
- Read literally, the formula is therefore the reading the author now calls R′, and my first-round
  verdict was correct for the text as written.
- The proof prose did point to R. Lemma 3(a) said "makes $r$ move before $D(C)$ has moved", and the
  proof of Theorem 1 says "until the first move". So R was plausibly the intended meaning, but the
  formula did not say it.

The revision is best described as an **amendment of the task**, not a disambiguation. That is
legitimate: the theorem only claims that *some* task separates the schedulers, and the history is
recorded in the report. The text should say "amended" rather than "ambiguous".

### R2. Theorem 2 under R: correct

1. **Lemma 3 holds under R for every non-centred $C$, including $\rho = 1/2$.**
   - (a) Activating only $r \ne D(C)$ makes $r$ move while the robot $D(C)$ has not moved, which
     violates R.
   - (b) Then follows as before.
2. **The threshold trick cannot be adapted to R.** By obliviousness, Lemma 3 applies at every time
   of every run.
   - Every configuration with $\rho \le 1/2$, which is a *closed* set, is "owned" by $m$: only $m$
     may move there. Every configuration with $1/2 < \rho < 1$ is owned by the far end.
   - So $\rho$ can leave $\{\rho \le 1/2\}$ only through a move of $m$ ending in $\{\rho > 1/2\}$,
     and such a move has interior points with $1/2 < \rho < 1$. Stopping $m$ at $\rho = 1/2$ does
     not help, because there $m$ must move again.
   - `p4_readings_review.py` sweeps 1800 oblivious policies for $m$ in which the target $\rho$
     depends on the bin of $\rho$, with $\rho = 1/2$ as its own bin, including policies that stop
     exactly on the threshold. For every policy that leaves $\{\rho \le 1/2\}$, every crossing move
     has such an interior point, as the 1-NestA adversary of Theorem 2 needs (1800/1800).
3. **R is checkable from positions only.** $\delta_0$ is computed from $C_0$, and $\tau$ from
   $\delta_0$'s trajectory. So (P4) under R is a temporal geometric predicate.
4. **EC under R is not trivial.** (P3) forces progress. Theorem 1's algorithm satisfies R under
   SSYNC with rigid, $\delta$- and $\xi$-moves, and under $A_M$ (Proposition 1′).
5. **The motion models.** The impossibility for $\delta$- and $\xi$-moves follows because the
   adversary uses only full moves, which every motion model admits.
6. **The revised Step 3.2,** with the interval $[j, j+1/16]$, is fine.

So **Theorem 2 under R is correct for rigid, $\delta$- and $\xi$-moves**, and E1 is resolved by
the amendment.

### R3. One new error: R and R′ are incomparable

The revision calls R′ "the weaker reading" and says the two "differ only from initial
configurations exactly on the threshold $\rho = 1/2$" (§4.1 after (P4), §4.3 Remarks, Caveat 1).
**This is false.** Under R the ends are released as soon as $m$ has moved at all, while under R′
they are held until $\rho$ passes 1/2.

`p4_readings_review.py` gives a trajectory for each direction:
- **T1** satisfies R′ but violates R: from $(0,1,3)$ the far end moves first.
- **T2** satisfies R but violates R′: from $(0,1,4)$, $m$ moves to 1.1, and then the far end moves
  while $\rho < 1/2$.

This does not affect any theorem. Lemma 3 and Lemma 3′ use only activations at an initial
configuration, and Theorem 1's algorithm satisfies both readings. But the sentences must be
corrected. Suggested text: "R and R′ are incomparable. R′ fails when the designation changes
before $\delta_0$ moves (only from $\rho = 1/2$). R fails when another robot moves after
$\delta_0$ has moved but before the designation changes. Both readings have the same consequences
for the theorems here."

### R4. Section 4.3′, Corollary 5 and the caveats

- **Section 4.3′ is correct.** It covers Algorithm B, Lemma 3′ for $\rho \notin \{1/2, 1\}$ and
  Theorem 2′ (ξ-rigid moves, ξ < 1, with Step 1′).
  - One sentence needs reordering. "Under R, B fails … Hence, under R′, Theorem 2 is false for
    rigid and δ-moves" draws the second fact from the first, but it follows from B satisfying R′.
  - Add one line saying that Theorem 1's algorithm satisfies R′. This is true, and Theorem 2′
    needs it.
- **Corollary 5 is correct** in every item as now stated.
  - Item 1: EC under R for all three motion models, EC under R′ for ξ < 1, and TF for rigid moves.
  - Item 3: under $A_M$, EC satisfies both readings (Proposition 1′).
  - Item 2 is unchanged.
- **Caveats.** Caveat 4 and open problem 2′ are correct. Caveat 1 repeats the "differ only on the
  threshold" claim; fix it as in R3. The fragility remark in Caveat 1 is fair and should stay.

### Ruling

1. **Wording.** R′ is the literal original wording. R is an amendment that matches the original
   proof prose. Accept it, labelled as an amendment.
2. **Theorem 2 under R is correct** for rigid, δ- and ξ-moves. I found no way to adapt the
   threshold trick, and no other degeneracy.
3. **Theorem 2′, Corollary 5 and the TF picture are correct.**
4. **One error remains.** R and R′ are incomparable, not "weaker" and "stronger", and they do not
   "differ only at ρ = 1/2". Fix the wording in §4.1, the §4.3 Remarks, the 4.3′ ordering and
   Caveat 1. No theorem changes.
