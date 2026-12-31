# The sender's speed in the sender/receiver disk evacuation (Georgiou, Giachoudis, Kranakis 2022, Lemma 11)

## 0. Status

* **The speed bound is proved**, in mathematics (Section 4) and in Lean (Section 5):
  `speedSq u ≤ 1` for every $u \in [0, \pi/2]$, with equality at both ends. No numerical
  evaluation of the speed is used, the interval is not restricted, and the bound $\pi + 2$
  of the row is untouched. The sender's S4 phase is speed compliant
  (`SenderPhaseSpeedValid`), and its curve stays in the unit disk.
* **The row `obligation_Georgiou2022Asymmetric_disk_two_sr_0` is not proved.** The speed
  bound was the missing analytic fact. Two things remain (Section 7):
  1. the full strategy (phases S1–S3 and R1–R3, the runs for each exit) has not been written
     as a `SearchStrategy`; no conditional bridge to the row exists in the library;
  2. **a blocker in the generated model**: the communication condition `CommOk` of
     `Assemble/Search.lean` asks for the meeting in the *other* run, and Algorithm 1 of the
     paper cannot meet it. This is a defect of the assembler's condition, not of the
     mathematics. Until it is decided, item 1 cannot end in a row term.

## 1. The model

Two robots of unit speed start at the centre of the unit disk; an exit is somewhere on the
boundary. One robot is a *sender* (its discovery reaches the other robot at once, at any
distance), the other a *receiver* (its discovery reaches the sender only when they meet).
The evacuation time is the time at which the last robot reaches the exit.

Algorithm 1 of [Georgiou2022Asymmetric] has a phase S4 of the sender, defined by the meeting
points. With $\alpha(t) = 1 - \pi/2 + (-2 + \pi/2)\sin(t/2)$ and $w_t = (\pi - t)/2$, the
point $M_t$ is at distance $w_t$ from the boundary point $(\cos t, -\sin t)$, in the direction
of $(\alpha(t), 0)$; the sender is at $M_t$ at the time $t/2$ after the start of the phase.
The row needs: the sender moves with speed at most 1 in this phase (*speed compliant*).

In the physical time $u = t/2 \in [0, \pi/2]$ (the notation of
`MobilityMatters/Survey/EvacuationRows/DiskSenderReceiver.lean`), with $s = \sin u$,
$c = \cos u$, $p = \pi/2$ and $w = \pi/2 - u$:

* $k = (2s + p)/(1 + s)$, $x = -ck$, $y = 2s$, $q = x^2 + y^2$, $d = \sqrt q$;
* the unit vector $n = (x, y)/d$ points from the boundary point $E(u) = (\cos 2u, -\sin 2u)$
  towards $(\alpha(2u), 0)$ (the common factor $\cos u$ is cancelled, which removes the $0/0$
  at $u = \pi/2$);
* the sender's curve is $P(u) = E(u) + w\,n(u)$;
* `turn` $= (x y' - y x')/q$ is the angular velocity of $n$;
* `speedSq` $= |P'(u)|^2$, where $P' = E' - n + w \cdot \mathrm{turn} \cdot n^\perp$,
  $n^\perp = (-y, x)/d$.

## 2. The literature

| paper | model | result | answers the question? |
|---|---|---|---|
| Georgiou, Giachoudis, Kranakis, *Evacuation from a Disk for Robots with Asymmetric Communication*, ISAAC 2022, Lemma 11 | as above | "The $\alpha$-induced pair $(S, \tau)$ is speed compliant", by a **computer-assisted** argument: $f_0 = \mathrm{speed}^2 \le 0.97$ on $[0.1, 1]$ read from a discretisation and a plot (Figure 2b); near $0$ the derivative $f_1 = f_0'$ is read as negative ($< -1$ for $t \le 0.1$) from Figure 2c; near $\pi/2$ the second derivative is used (Figure 2d). | Claims it, without a proof that can be transcribed: the estimates are numerical evaluations on a grid together with the remark that "the derivative is bounded". |

Verdict: the statement is the paper's Lemma 11; this report is a port, not a new result. What
is new is the proof: it is exact (three polynomial inequalities with explicit non-negative
certificates and three elementary bounds on $\pi/2 - u$), so it can be formalised. Confidence
that the paper's proof is only numerical: high (read in the local copy
`papers/Georgiou2022Asymmetric.pdf`, Section 2.4). Not accessed: a journal version, if one
exists; no search of the later literature was made (the task is a port of one lemma).

## 3. The method

1. *Check.* On a grid of $2 \cdot 10^6$ points of $[0, \pi/2]$ the largest value of `speedSq`
   is $1$, attained at the two ends only; the least value is $0.5231$ at $u \approx 0.4211$.
   Near $0$: $1 - \texttt{speedSq} \approx 2.9\,u$. Near $\pi/2$: $1 - \texttt{speedSq} \approx
   0.70\,(\pi/2 - u)^2$. So the paper's strategy and its transcription are sound.
2. *Remove the square root and the transcendental term.* `speedSq` contains $d = \sqrt q$ and
   $w = \pi/2 - u$, which is not algebraic in $(s, c)$. The inequality is a **convex
   quadratic in $w$**, so it is enough to check it at a lower and at an upper bound of $w$
   that are algebraic in $(s, c)$. After that, one squaring removes $d$.
3. *Certificates.* What remains is three polynomial inequalities in $s \in [0, 1]$ and
   $p = \pi/2$. Each polynomial has only positive coefficients in the Bernstein basis (in $s$
   on its interval, and in $p$ on $[3/2, 8/5]$), which is checked by one polynomial
   identity.

## 4. The result

**Theorem.** For every $u \in [0, \pi/2]$, `speedSq u ≤ 1`, with equality at $u = 0$ and
$u = \pi/2$.

### 4.1 The identity

Put $\sigma = 1 + s$ and

* $\tau_0 = p + ps + (2 - p)s^2$,
* $b = p + 2s + (4 - 2p)s^2$,
* $Q = p^2 + (4p - p^2)s + (8 - 4p)s^2$,
* $a_0 = 2s\,(p - 1 + (2 - p)s)$.

All four are positive (non-negative for $a_0$) for $s \ge 0$, because $1 < p < 2$. Direct
computation with $c^2 = (1 - s)\sigma$ gives

* $q\,\sigma = Q$;
* $(x y' - y x')\,\sigma = -2\tau_0$ (so `turn` $= -2\tau_0/(\sigma q) < 0$);
* $\sin 2u \cdot x + \cos 2u \cdot y = -a_0$ and $(\sin 2u \cdot y - \cos 2u \cdot x)\,\sigma = c\,b$;
* $a_0^2 \sigma + (1 - s) b^2 = Q$ (this is $|n|^2 = 1$).

With `numeratorX`, `numeratorY` of the Lean file (`speedSq u ≤ 1` is equivalent to
`numeratorX² + numeratorY² ≤ (d q)²`, lemma `speedSq_iff_numerator`), expanding the squares
(the cross term cancels) gives

$$\texttt{numeratorX}^2 + \texttt{numeratorY}^2 - (dq)^2 \;=\; \frac{4q}{\sigma^2}\; G(w),
\qquad G(w) = \tau_0^2\, w^2 - 2\,d\,c\,\tau_0\, b\, w + Q^2 - d\,\sigma\, Q\, a_0 .$$

So **`speedSq u ≤ 1` is equivalent to $G(\pi/2 - u) \le 0$**. In the geometric form: with
$A = E'\!\cdot n / 2 = a_0/d$ and $B = E'\!\cdot n^\perp/2 = c\,b/(\sigma d)$ (so $A^2 + B^2 = 1$),

$$1 - \texttt{speedSq} = 4A(1 - A) - (w\,\mathrm{turn} + 2B)^2 .$$

### 4.2 Convexity in $w$

$G$ is a quadratic polynomial in $w$ with leading coefficient $\tau_0^2 \ge 0$. Hence, if
$w_1 \le w \le w_2$, $G(w_1) \le 0$ and $G(w_2) \le 0$, then $G(w) \le 0$: indeed
$(w_2 - w_1)\,G(w) = (w_2 - w)\,G(w_1) + (w - w_1)\,G(w_2) - \tau_0^2 (w_2 - w_1)(w - w_1)(w_2 - w)$.

### 4.3 Three bounds on $w = \pi/2 - u$

For $u \in [0, \pi/2]$, with $c = \cos u = \sin w \ge 0$:

* **(U)** $w \le p\,c$. This is Jordan's inequality $\sin w \ge (2/\pi)\,w$ on $[0, \pi/2]$.
* **(L1)** $w \ge c$. This is $\sin w \le w$.
* **(L2)** if $s \le 1/2$ then $w \ge (p - s)\,c$. Proof: $u \le \tan u = s/c$, so
  $u c \le s$. And $(p - s)c^2 \le pc - s$ is $(1 - c)\,(pc - s(1 + c)) \ge 0$, which holds
  because $c \ge 4/5$ (from $s \le 1/2$), so $pc \ge \tfrac32 \cdot \tfrac45 = \tfrac65 \ge 1
  \ge s(1 + c)$. Hence $(p - s)c^2 \le pc - uc$; divide by $c > 0$.

(U) and (L2) are exact at $u = 0$; this is what the tight end $u = 0$ needs. At the other
end no exactness is needed, see 4.4.

### 4.4 The value of $G$ at $w = r c$

For a real $r \ge 0$, using $c^2 = (1 - s)\sigma$ and $D = d\sigma$ (so $D^2 = Q\sigma$):

$$G(rc) = L_r - D\,R_r,\qquad L_r = Q^2 + r^2 (1 - s)\sigma\,\tau_0^2,\qquad
R_r = Q a_0 + 2 r (1 - s)\tau_0\, b .$$

Both $L_r$ and $D R_r$ are non-negative, so $G(rc) \le 0$ follows from
$L_r^2 \le Q\sigma R_r^2$. The difference factors (sympy, exact):

| case | $r$ | $Q\sigma R_r^2 - L_r^2$ | degree of the cofactor in $(s, p)$ | used for $s \in$ |
|---|---|---|---|---|
| I | $p$ | $s\,(1 - s)\,\Pi_{\mathrm I}(s, p)$ | $(11, 8)$ | $[0, 1]$ |
| II | $p - s$ | $s\,(1 - s)\,\Pi_{\mathrm{II}}(s, p)$ | $(14, 8)$ | $[0, 1/2]$ |
| III | $1$ | $(1 - s)\,\Pi_{\mathrm{III}}(s, p)$ | $(12, 8)$ | $[1/2, 1]$ |

The factor $s$ is the tightness at $u = 0$ (it is there for every $p$, an identity). The
factor $1 - s$ is the tightness at $u = \pi/2$: there $c = 0$ and $w = 0$, and
$G(0) = Q^2 - D Q a_0 = 0$ at $s = 1$. After these factors are removed, nothing is tight.

### 4.5 The positivity certificates

Write $s = \ell + (h - \ell)\,X$ with $X \in [0, 1]$ on the interval $[\ell, h]$ of the table,
and $p = 3/2 + Y/10$ with $Y \in [0, 1]$ (this is $3 \le \pi \le 3.2$). Then each cofactor is

$$\Pi(s, p) = \sum_{i=0}^{n}\sum_{j=0}^{8} \gamma_{ij}\, X^i (1 - X)^{n - i}\, Y^j (1 - Y)^{8 - j}$$

with $n = 11, 14, 12$ and **all $\gamma_{ij} > 0$** (exact rationals; the least is about
$68.3$, $68.3$ and $74.6$ respectively; no degree elevation and no subdivision is needed).
So $\Pi_{\mathrm I} > 0$ on $[0,1]$, $\Pi_{\mathrm{II}} > 0$ on $[0, 1/2]$ and
$\Pi_{\mathrm{III}} > 0$ on $[1/2, 1]$, for every $p \in [3/2, 8/5]$. (Values at $p = \pi/2$:
$\Pi_{\mathrm I}$ grows from $107.7$ to $7341$; $\Pi_{\mathrm{II}}$ is between $107.7$ and
$361$ on $[0, 1/2]$ and turns negative near $s = 0.77$; $\Pi_{\mathrm{III}}$ is negative for
$s \le 0.3$ and at least $102.9$ on $[1/2, 1]$. So a split is needed, and any point between
about $0.35$ and $0.75$ would do.)

### 4.6 The proof

Let $u \in [0, \pi/2]$, so $0 \le s \le 1$ and $c \ge 0$.

* Upper end: $w_2 = pc$, and $G(pc) \le 0$ by 4.4 with $r = p$ and $\Pi_{\mathrm I} \ge 0$.
* Lower end, $s \le 1/2$: $w_1 = (p - s)c$, and $G(w_1) \le 0$ by 4.4 with $r = p - s$ and
  $\Pi_{\mathrm{II}} \ge 0$.
* Lower end, $s \ge 1/2$: $w_1 = c$, and $G(c) \le 0$ by 4.4 with $r = 1$ and
  $\Pi_{\mathrm{III}} \ge 0$.

By 4.3, $w_1 \le w \le w_2$; by 4.2, $G(w) \le 0$; by 4.1, `speedSq u ≤ 1`. ∎

At the ends: for $u = 0$, $s = 0$ and $w_1 = w_2 = w = p$; for $u = \pi/2$, $c = 0$ and
$w_1 = w_2 = w = 0$. In both cases all the inequalities are equalities.

### 4.7 The curve stays in the disk

$M_t = (1 - \lambda)\,(\cos t, -\sin t) + \lambda\,(\alpha(t), 0)$ with
$\lambda = w_t / \mathrm{dist}$. Here $|\alpha(t)| \le 1$, and $\lambda \le 1$ because the
distance is $c\,d$ and $w \le p\,c \le d\,c$: indeed $d \ge p$, since
$Q - p^2\sigma = 2p(2 - p)s + 4(2 - p)s^2 \ge 0$. So $\|M_t\| \le 1$ for $t \in [0, \pi]$.

## 5. Computer checks and the Lean file

**Lean:** `MobilityMatters/Survey/EvacuationRows/DiskSenderSpeed.lean` (new; imports
`DiskSenderReceiver`, which is unchanged). Targeted build
`LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.EvacuationRows.DiskSenderSpeed`:
succeeds, about 10 s for the file, no warning in the file, no `sorry`, `admit`, `axiom` or
`native_decide`. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for each
of the theorems below. The whole library was not rebuilt.

| Lean | statement |
|---|---|
| `certI_identity`, `certII_identity`, `certIII_identity` | the three identities of 4.4–4.5, by `ring` |
| `bernI_nonneg`, `bernII_nonneg`, `bernIII_nonneg` | the Bernstein forms are non-negative, by `positivity` |
| `GG_at` | 4.4: $G(rc) \le 0$ from the squared inequality |
| `quad_le_of_endpoints` | 4.2 |
| `w_le`, `cos_le_w`, `lower_w` | 4.3: (U), (L1), (L2) |
| `numerator_core`, `numerator_bound` | 4.1 and 4.6, in the form `speedSq_iff_numerator` needs |
| **`speedSq_le_one`** | `0 ≤ u → u ≤ π/2 → speedSq u ≤ 1` |
| **`senderPhaseSpeedValid`** | `DiskSenderReceiver.SenderPhaseSpeedValid` (Lemma 11) |
| `senderCurve_dist_le` | the S4 curve is 1-Lipschitz in physical time |
| `half_pi_le_d`, `meetingPoint_norm_le_one` | 4.7: `‖meetingPoint t‖ ≤ 1` on $[0, \pi]$ |
| `sender_divergence_needs_meeting` | the reading of `CommOk .sr` that blocks the row (Section 7) |

The existing reduction `senderPhase_of_three_bounds` (three intervals $[0, 1/10]$,
$[1/10, 1]$, $[1, \pi/2]$) is not used: `numerator_bound` proves the numerator inequality
on the whole interval at once, and `senderPhase_of_speedSq` gives the phase.

**Scripts** (`search/disk-sender-speed/`, a few seconds in total, one core, the project's
`.venv`, sympy 1.14):

* `speed_grid.py`: the grid check of Section 3;
* `identities_check.py`: the identities of 4.1 at two points;
* `factor_cases.py`: the three factorisations of 4.4;
* `bernstein_ranges.py`: the Bernstein coefficients for several ranges of $s$ and $p$;
* `gen_cert.py`: the integer coefficients written into the Lean file.

The other files of that directory (`poly.py`, `bern.py`, `cert.py`, `emit_lean*.py`, …)
were left by the earlier, interrupted attempt; they were not used and not changed.
The Lean file checks the identities and the certificates again; nothing rests on the
scripts.

## 6. Caveats

* The proof uses $3 < \pi < 3.2$ (Mathlib's `Real.pi_gt_three`, `Real.pi_lt_d2`,
  `Real.pi_le_four`) and nothing finer.
* The certificates were found by computer; they are verified in Lean by polynomial
  identities, so they are not trusted.
* The claim of Section 7 that Algorithm 1 fails the generated `CommOk` is argued on paper
  from the paper's description of the algorithm. Its model side is checked in Lean
  (`sender_divergence_needs_meeting`); the algorithm side is not, because the full strategy
  is not formalised.

## 7. What remains open

### 7.1 The strategy is not assembled

No theorem of the library derives the row from `SenderPhaseSpeedValid`. What exists is the
receiver's phase R4 (`receiverR4`, unit speed, arrival at the exit at $\pi + 2$), the
meeting schedule, and now the sender's phase S4 (speed, endpoints, inside the disk). The
row is `RClaim model_disk_two_sr … (RBound.atMost (π + 2))`: it needs one `SearchStrategy`,
admissible for `axes_disk_two_sr`, that solves every instance. Still to write:

* the sender's phases S1–S3 (centre to `cycle 1`, the arc to `cycle π`, the segment to
  $(1 - \pi/2, 0)$) and the receiver's R1–R3, glued to S4 and R4, with unit speed and
  inside the disk;
* the run for each exit: the exit found by the sender (Claim 7, $1 + x + 2\sin x <
  \pi + 2$), by the receiver on `cycle (1 - t)` (Claim 8, the wait at $(1 - \pi/2, 0)$), by
  the receiver on `cycle (-t)` (Claim 9, done for the receiver);
* the admissibility clauses (start, speed, domain, communication, determinism) and
  `Solves`.

### 7.2 The blocker: `CommOk` asks for the meeting in the other run

The generated condition (`Assemble/Search.lean`, `CommOk`) reads: if robot $i$ is at
different points at time $s$ in two instances $w$, $w'$ of the same shape, then there are a
robot $j$ and a time $u \le s$ with

> `Learns c senders (γ w) j i u s ∧ (Found alg w j u ∨ Found alg w' j u)`.

The channel `Learns` is read in the run of $w$; the discovery may be in $w$ **or** in $w'$.
`Admissible` asks this for every ordered pair, so for $(w, w')$ and for $(w', w)$. For the
wireless channel and for a sender's message the channel does not depend on the run, and
nothing is lost. For a face-to-face meeting it does: when the discovery is in $w'$, the
condition asks that the meeting take place in the run of $w$, where nothing was found.
For a sender $i$ this is the lemma `sender_divergence_needs_meeting`: the sender has found
the exit of $w$ or of $w'$ itself, or it has met in the run of $w$ a robot that found one
of them.

Algorithm 1 does not satisfy this. Let $w'$ have the exit `cycle (-t')` and $w$ the exit
`cycle (-t)`, with $0 < t' < t < \pi$ and $2 + t > 2 + \pi/2 + t'/2$ (for example $t' = 1$,
$t = 2.5$). In $w'$ the receiver finds the exit at $2 + t'$, meets the sender at $M_{t'}$
at $m' = 2 + \pi/2 + t'/2$, and the sender leaves its curve for the exit. In $w$ nobody has
found the exit at a time $s$ just after $m'$: the sender is on its curve, at a different
point. A witness $(j, u)$ for the pair $(w, w')$ would be: the sender itself, having passed
`cycle (-t)` or `cycle (-t')` by $s$ (it never passes the open lower half circle before
$\pi + 2$); or the receiver, having found `cycle (-t')` in $w'$ at $u \ge 2 + t'$ and
meeting the sender in the run of $w$ at a time of $[u, s]$. But in the run of $w$ the
receiver is on the circle during $[2 + t', s]$ and the sender is on the opposite arc
(until $\pi$), then strictly inside the disk. There is no meeting, so
`CommOk .sr alg w w'` fails, and the strategy of the paper is not admissible in the
generated model. (The pair $(w', w)$ is fine: the meeting is in $w'$.)

This is not special to this algorithm: any strategy in which a receiver reports by a
meeting whose time and place depend on the exit fails the same way. The face-to-face
strategy already proved in the library (`Split.faceToFace_admissible`) passes only because
the whole team meets at one point at one time in every run. The hand-written conditions
`FaceToFaceComm` and `SenderReceiverComm` of `Survey/EvacuationDisk.lean` ask for the
discovery and the meeting **in the same run** $w_0 \in \{w, w'\}$; the generated one mixes
the runs.

By the project's rule, this is not a refutation of the survey's claim; the fix is in the
assembler. The natural repair is to read the channel in the run of the discovery:

> `(Learns c senders (γ w) j i u s ∧ Found alg w j u) ∨ (Learns c senders (γ w') j i u s ∧ Found alg w' j u)`.

It is a decision for the coordinator: `CommOk` is used by every family assembled by
`Assemble/Search.lean`, and the lower bounds proved against it would have to be read again
(the condition becomes weaker in one respect, since the mixed witness disappears, and
stronger in none that I can see for wireless and sender channels, where the two forms
agree). I did not edit the assembler.

Whether the bound $\pi + 2$ can be reached in the generated model by some other strategy
is not known; I see no way, since the receiver has no time to spare and the sender's
position is forced on the whole phase S4.

### 7.3 Summary

* `speedSq u ≤ 1` on $[0, \pi/2]$: **proved**, in Lean.
* Lemma 11 (`SenderPhaseSpeedValid`): **proved**, in Lean.
* The row: **not proved**. Missing: the assembled strategy (7.1), which is routine but
  long, and a decision on `CommOk` (7.2), without which the paper's strategy is not
  admissible.

## Addendum (10 November 2026, coordinator)

The obstruction of Section 7 is repaired: `CommOk` now asks for the channel and the discovery
in the same run (`proof/search-commok-repair.md`). `sender_divergence_needs_meeting` states
the new condition and no longer rejects the strategy; the old statement is
`sender_divergence_needs_meeting_crossRun`. What is missing for the row is only the
formalisation of the full strategy (phases S1–S3, R1–R3) as a `SearchStrategy`.
