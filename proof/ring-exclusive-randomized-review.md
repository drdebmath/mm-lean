# Referee report: `proof/ring-exclusive-randomized.md`

Report refereed: *Do coin flips help exclusive perpetual exploration of a ring?* and its code in
`search/ring-coins/`. The referee's scripts are in `search/ring-coins/review/`. They were written
from the papers, not from the report's code, and use about 2 CPU-minutes in total on one core.
The report and its code were not edited.

Sources read:
- Bérard et al., *Formal verification of mobile robot protocols*, Distrib. Comput. 2016 (local
  `Berard2016Formal.pdf` = HAL hal-01344903): Definitions 4, 8 and 9, Proposition 1, Table 7,
  §7.3 (corrected RC5), and §7.4 (Theorems 2 and 3, Lemmas 1–5, Figures 13 and 14), in full.
- Blin, Milani, Potop-Butucaru, Tixeuil, HAL report (`Blin2010Exclusive.report.pdf`): model (§2),
  Appendix B (Lemmas 12–14, Corollary 1, Theorem 1), conclusion.
- Devismes, Petit, Tixeuil, RR-6838 (`Devismes2013Probabilistic.report.pdf`): §2 (model).

## Verdict

| claim | verdict |
|---|---|
| Model: the probabilistic model of Devismes et al., with the scheduler choosing the edge in a symmetric view | **Correct** as a reading of Devismes et al. **Not** the model of Blin et al.'s question, which is ASYNC (CORDA). The headline must say this (E1). |
| Theorem A: 1 or 2 randomized robots never suffice (SEQ, hence SSYNC and ASYNC) | **Correct** for $k = 2$ (M1 and M2) and for $k = 1$ under M2. The statement wrongly includes $k = 1$ under M1 (E2). Independent exhaustive check agrees for $n \le 12$. |
| Theorem B: Coin-Min is correct with probability 1 under SSYNC for every $n = 3m \ge 12$ | **Correct**, with the same dependence on Bérard et al.'s inductive proof that the report states. Independent re-implementation and model check: correct for every $n = 3m$ from 12 to 36. Lemmas B1–B3 checked by machine. The proof of Lemma B1 has a slip (E3). |
| "The system leaves $P$ for good" (Lemma B2) | **Correct.** No SSYNC step of the deterministic rules from a configuration other than $P$ reaches $P$; checked for every $n = 3m \le 30$, and the proof in the report is right. |
| "Bérard et al. use $\gcd(n, 3) = 1$ only to exclude $P$" | **Correct**, as far as a full reading of §7.4 shows (details below). |
| Corollary: with coins under SSYNC, the minimum is exactly 3 for every $n \ge 10$ | **Correct** (Theorem A, Theorem B, and Bérard et al. for $3 \nmid n$). |
| Claimed gap in Bérard et al.'s classification (deadlock at $n = 11, 13$) | **Not a gap in Bérard et al. Withdraw it** (E4). Their $B_n$ literally includes $y = 0$, and their proof treats $B_n(x, 0, x)$ explicitly. The deadlock comes only from encoding RC2 as a run-length pattern in which $F_0$ disappears. |
| Coin-Min collides under ASYNC ($n = 12$, $15$) | **Correct.** Reproduced independently. The collision also occurs when the scheduler fixes the edge at Look time. The narrative of the trace in §5.3 omits one move (E5). |
| Side finding: two robots under FSYNC | **Reproduced**: 3, 20, 11 and 117 correct algorithms for $n = 5, 7, 8, 9$, and none for $n = 3, 4, 6$. |
| Literature verdict (unpublished, about 85%) | **Agreed.** Nothing found to contradict it. |

Overall: **the main result stands under SSYNC.** Two robots never suffice, even with coins, and
three robots with coins suffice for every $n \ge 10$. The report needs five corrections (E1–E5).
None of them affects Theorem A or B. E4 withdraws a claim that the report says should be sent to
Bérard et al.

## 1. The model

- **Devismes et al.** RR-6838 §2 is an atomic model: "every robot that is activated at instant t
  instantaneously executes a full cycle". The scheduler is "distributed fair", so any nonempty
  subset of robots per instant. The TCS 2013 version is titled *by semi-synchronous oblivious
  robots*. So this is SSYNC.
- **The edge in a symmetric view.** In a symmetric view, Devismes et al. say "if the robot
  decides to move, it may traverse any of the two edges. We assume the worst case decision in
  such cases, i.e. that the decision … is taken by an adversary".
  - The text does not say whether the adversary sees the coin.
  - Within an atomic cycle, the decision to move comes before the edge, so "worst case"
    naturally means that the adversary chooses after seeing the coin.
  - The report's M2 is therefore a faithful, and the strongest, reading.
  - Theorem A holds whichever way it is read (C4 of the report, checked below).
  - Theorem B holds against the stronger adversary, hence against the weaker one too.
- **Blin et al.'s question.** It is posed in **CORDA** with instantaneous moves, which is ASYNC
  (HAL report, §2: "The model considered in our case is the CORDA model …"). The question asks
  whether coin tossing would help "in cases where we proved deterministic solutions are
  impossible". Those cases are:
  - $k \le 2$ (Lemma 12 and Corollary 1);
  - three robots with $n < 10$ (Theorem 1);
  - $3 \mid n$, through the symmetric configuration $(x, x, x)$ (Appendix B; they attribute it to
    "Lemma 13", which is really a citation of a positive result of Flocchini et al.);
  - $k \in \{n-2, n-3, n-4\}$ and $(n-k) \mid n$.

  So the report's target, $3 \mid n$ with three robots, is one of Blin et al.'s cases, but the
  report answers it in SSYNC.

**E1 (status and framing; §0 and AGENTS summary line).** "Answered, yes, under SSYNC" is accurate
only for a variant of the question. Blin et al. asked it in ASYNC. In ASYNC:
- the lower bound (Theorem A) transfers;
- the upper bound does not, since Coin-Min collides (§5.3).

*Fix:* write in §0: "Answered in the semi-synchronous model of Devismes et al.; for the ASYNC
(CORDA) model in which Blin et al. posed it, only the lower bound is settled and the 3-robot
question for $3 \mid n$ is open." §7.1 already says this; the headline should too.

## 2. Theorem A (two robots)

The proof (§4.1) was checked line by line.

- **Step 1.** Two robots always have the same view: the reflection through the midpoint of their
  short arc (a node or the midpoint of an edge) swaps them. Views are unordered pairs of
  readings, so the two views are equal. The supports $R(m)$ and the safety exclusion
  $T \notin R(1)$ are right.
- **Step 2 (orientation).** The case analysis is right:
  - $X$ is on $v + 1$ and $d$ is the clockwise distance from $X$ to $Y$;
  - for $d < n/2$ the exit toward $v$ is $W$;
  - for $d > n/2$ it is $T$;
  - for $d = n/2$, $X$ is safe under M2;
  - $d = n - 1$ is safe.
- **Step 3.** $X$ is unsafe exactly when its counter-clockwise exit has positive probability.
  Since $Y$ has the same view, $Y$'s clockwise move then has positive probability ($W$ for
  $d < n/2$, $T$ for $d > n/2$). $X$ is frozen, so the "$X$ on $v + 1$" case persists. Hence:
  - from any unsafe state, a fixed sequence of at most $n$ clockwise moves of $Y$, each of
    probability at least $\pi$, reaches a safe state;
  - this lower bound is renewed after every outcome;
  - so the loop terminates almost surely, against any adaptive scheduler (this scheduler only
    uses the current state).
- **Step 4.** $X$ moves only from safe states, so it never enters $v$, on every execution.
  Fairness:
  - each iteration activates both robots;
  - the iterations terminate almost surely;
  - the executions in which the inner loop never ends have probability 0, so the unfair
    executions are a null set.
- The schedule is sequential, so it is a valid SSYNC execution and a valid ASYNC execution.
- **Edge before or after the coin (C4).** At $d = n/2$ the scheduler sends $X$ away from $v$
  either way.

**E2 (statement of Theorem A, §4.1).** "take any randomized algorithm for $k \le 2$ robots, in
model M2 or M1" includes $k = 1$ under M1. The remark in the same section shows that case is
false: a random walk explores. *Fix:* "for $k = 2$ in model M1 or M2, and for $k = 1$ in M2".

**Independent check** (`review/k2_indep.py`). This is a separate encoding: the view is the short
distance $m$, with actions S, T, W or S, M. The search ran under SEQ with model M2. It found 7,
21, 49, 147, 343, 1029, 2401, 7203, 16807 and 50421 algorithms for $n = 3, \dots, 12$, and
**none is correct**. These numbers agree with the report's table.

## 3. Theorem B (Coin-Min)

### 3.1 Rules

Bérard et al. Table 7 plus §7.3 give:
- RL1 $(R_2, F_2, R_1, F_{n-5}) \to$ Back;
- RL2 $(R_1, F_1, R_1, F_{n-6}, R_1, F_2) \to$ Front;
- RL3 $(R_1, F_3, R_2, F_{n-6}) \to$ Front;
- RC1 $4 \le x < z$, $(R_1, F_x, R_2, F_z) \to$ Front;
- RC2 $x \ne y$, $x > 0$, $(R_1, F_x, R_1, F_y, R_1, F_x) \to$ Doubt;
- RC3 $0 < x < z < y$, $(x, z) \ne (1, 2)$ $\to$ Front;
- RC4 $(R_3, F_{n-3}) \to$ Back;
- RC5, corrected: $(R_2, F_1, R_1, F_{n-4}) \to$ Back. The report's version is right. Note that
  Table 7 itself still prints the *old* RC5; the correction is in §7.3.

Two points of the definitions also matter here:
- **Front.** Bérard et al. define Front as the direction of $\delta_{\max}$. For every rule, the
  direction in which the pattern is read is the $\delta_{\max}$ direction, so the report's
  convention, "Front = the direction of reading", agrees with the paper.
- **Doubt.** It is a nondeterministic choice of direction, which matches M2.

### 3.2 Independent re-implementation

`review/indep.py` encodes each rule as a triple of gaps $(g_1, g_2, g_3)$ read from the robot,
not as run-length strings. It builds the MDP under SSYNC (all 7 activation sets), with
scheduler-choice nodes for the edge in a symmetric view.
- **Safety.** Every successor is checked for collisions and swaps, from every tower-free start.
- **Liveness.** For each robot $r \in \{0, 1, 2\}$ and node 0, the script computes the maximal
  end components of the sub-MDP that avoids "robot $r$ on node 0". It looks for one whose
  actions activate all three robots. It uses networkx for the strongly connected components, so
  it shares no code with `mdp.py`.

Results:

| run | result |
|---|---|
| SSYNC, Coin-Min, $n = 12, 15, 18, 21, 24, 27, 30, 33, 36$ | correct (safe; no fair end component) |
| SSYNC, $n = 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26$ (Bérard's corrected algorithm; RP never fires) | correct |
| SEQ and FSYNC, $n = 12, 15$ | correct |
| control: no coin (RP replaced by stay), $n = 12, 15, 18$ | fails (deadlock at $P$) |
| control: RP deterministic "move" (support $\{M\}$), $n = 12, 15$ | fails (the scheduler oscillates) |
| control: RL2 removed, $n = 12, 15$ | fails |

So the checker rejects broken variants, and the report's §5.3 results are confirmed and extended
to $n = 33, 36$.

### 3.3 Lemmas B1–B3 (`review/structural.py`)

For every $n = 3m \le 30$, and for $n = 10, 11, 13$:
- **B1.** Every tower-free configuration lies in exactly one of $A, B, C, D, E, L^1, L^2, L^3, P$.
  Here $B$ includes $y = 0$, as in Bérard et al.'s Definition 9.
- **Enabled robots.** Exactly one robot is enabled in every class except $D$ (two robots) and
  $P$ (three robots).
- **B2.** No SSYNC step of the rules, with any activation set and any edge choice, leads from a
  configuration other than $P$ to $P$.
- **B3.** From $P$, a single mover always gives the gaps $\{x - 1, x, x + 1\}$.

The report's proof of B2 is correct. The probability bound in B3, $s 2^{-s} \ge 3/8$, is correct.
The no-collision argument for several movers is correct ($x \ge 3$).

**E3 (proof of Lemma B1, §4.2).** The case split is loose.
- "Exactly two equal: this is $B_n$" is false when the two equal gaps are 0: $(0, 0, n-3)$ is
  $D_n$.
- "A gap of zero: … $A, D, E, L^1, L^3$" omits $B_n(x, 0, x)$.

*Fix:* split by "two equal *positive* gaps → $B_n$ (including the third gap 0)" and "two zero
gaps → $D_n$". The statement itself is true; it is checked by machine above.

### 3.4 Does Bérard et al.'s proof use $\gcd(n, 3) = 1$ elsewhere?

§7.4 was read in full. The hypothesis "co-prime with 3" appears in:
- the statements of Theorems 2 and 3;
- the classification (Definition 9 and Proposition 1);
- the remark that $C_n$ needs $n > 12$.

None of the proof steps uses it:
- **Theorem 2** (the legitimate cycle $L^1 \to L^2 \to L^3$) is valid for every $n \ge 10$.
- **Lemmas 1, 2, 4 and 5** (classes $A$, $C$, $E$, $D$) are parametrised by gaps, with no
  arithmetic on $n$.
- **Lemma 3** (class $B$) has the subcases $y = x \pm 1$. These need $n \equiv 1$ or
  $2 \pmod 3$, so for $3 \mid n$ they are vacuous. No subcase produces $(x, x, x)$; B2 confirms
  this.

So the claim holds. The residual caveat (C3 of the report) stands: Bérard et al.'s inductive
proof is semi-formal (trees drawn by hand). Theorem B for every $n$ is exactly as strong as that
proof. The machine checks now cover $n = 3m \le 36$.

## 4. The claimed gap in Bérard et al.

**E4 (§4.2 "Reading of $B_n$", caveat C2, and the recommendation to inform the authors).** The
claim is that the literal rules deadlock at $n = 11, 13$, in $(R_1, F_x, R_2, F_x)$, and that
including $y = 0$ in $B_n$ is a *reading* that "slightly amends the published classification".
This is not right.
- Definition 9 reads $B_n = \{(R_1, F_x, R_1, F_y, R_1, F_x) \mid x > 0 \wedge x \ne y \wedge
  n = 2x + y + 3\}$. The value $y = 0$ satisfies every condition, so it is **literally** in
  $B_n$.
- The proof uses it explicitly:
  - Lemma 3, case $x > y$, subcase "When $y = 0$": $BB = (\text{Back}, \dots,
    [B_n(x, 0, x)])$, leading to $L^3_n$ if $x = 4$ and to $A_n(x-1, 0, x+1)$ otherwise;
  - Figure 14 has the guards $[y = 0 \wedge x > 4]$ and $[y = 0 \wedge x = 4]$;
  - Lemma 2 uses $B_n(0, y, y)$, the same configuration with the gaps named in a different
    order.
- Bérard et al.'s own model check succeeds for $n = 11, 13$ (Table 9).

The deadlock appears only when RC2's pattern is matched against a run-length encoding in which
$R_1 F_0 R_1$ collapses to $R_2$. That is an artefact of the encoding, not of the paper.
Reproduction (`indep.py` with flag `literal`, which forbids $y = 0$ in RC2): liveness fails at
$n = 11, 13, 15$, stuck at $(1, 0, 6)$, $(1, 0, 7)$, $(1, 0, 8)$, that is $B_n(x, 0, x)$; it is
correct at $n = 12$.

*Fix:*
- replace C2 and the "Reading of $B_n$" paragraph by a remark: "$B_n$ includes $y = 0$, as in
  Definition 9 and Lemma 3 of [BLMPTT16]; an implementation that matches F-R-T sequences with
  zero-length blocks removed must handle this case separately";
- drop "a gap in Bérard et al.'s classification" and "should be pointed out to the authors";
- in Theorem B, step 3, the phrase "except through the classification (Lemma B1)" can stay.

## 5. ASYNC collision

`review/async_indep.py` is a separate BFS over (positions, pending moves). In it, a Look with
outcome "stay" returns the robot to ready.
- With the corrected rules and coins, there is **no collision at $n = 10, 11$**, which agrees with
  Bérard et al.'s Table 9.
- There is a **collision at $n = 12$ and $n = 15$**, under both conventions for the edge in a
  symmetric view:
  - edge chosen at Move time: the same 12-step shortest trace as `async_trace.py`;
  - edge fixed by the scheduler at Look time: a different shortest trace, also starting with two
    coin moves at $P$.
- The collision needs only the two initial coins to come up "move". So it has positive
  probability, and Coin-Min is unsafe in ASYNC under any reading.

**E5 (§5.3, item 5 of the trace).** The narrative says "$r_0$ then follows RC3 and other rules,
twice: $11 \to 10 \to 9$". The program's trace, and the referee's, has an extra step in between:
- $r_1$ looks at $(10, 3, 8)$, which is $B_n$ with gaps $(4, 1, 4)$, decides Doubt, and moves
  $3 \to 2$;
- only then does $r_0$ move $10 \to 9$.

*Fix:* insert that step.

## 6. Literature

- The report's table agrees with what the referee read.
- Extra searches found no randomized result, positive or negative, on exclusive perpetual
  exploration of rings up to 2026: web searches on "randomized / probabilistic exclusive
  perpetual exploration ring", and on 2024–2026 work.
- The TCS 2013 title of Devismes et al. (*… by semi-synchronous oblivious robots*) supports the
  report's identification of the model as SSYNC.
- The referee agrees with the novelty estimate (about 85%).
- **Not accessed by the referee:** the DISC 2010 LNCS text, and Google Scholar forward citations.

## 7. Summary of required changes

| id | where | change |
|---|---|---|
| E1 | §0, title line in AGENTS | state that the answer is for SSYNC (Devismes et al.); the question as posed (ASYNC) remains open except for the lower bound |
| E2 | §4.1, statement of Theorem A | exclude $k = 1$ under M1 |
| E3 | §4.2, proof of Lemma B1 | "two equal positive gaps → $B$ (third gap may be 0)", "two zero gaps → $D$" |
| E4 | §4.2 and C2 | withdraw the "gap in Bérard et al." claim; $y = 0$ is literally in $B_n$ and is handled in their Lemma 3 |
| E5 | §5.3 | add $r_1$'s Doubt move $3 \to 2$ to the narrated trace |

## Referee scripts (`search/ring-coins/review/`)

- `indep.py`: Coin-Min from the paper, in gap form, with an SSYNC/SEQ/FSYNC MDP and a fair
  end-component check. Usage: `python indep.py ssync coin 12 15 18 21` (flags: `coin`, `nocoin`,
  `literal`).
- `mutants.py`: mutation controls.
- `structural.py`: Lemmas B1–B3 and the count of enabled robots.
- `async_indep.py`: ASYNC collision BFS, under both edge conventions.
- `k2_indep.py`: exhaustive check of randomized 2-robot algorithms, under SEQ or FSYNC.
