# Referee report: `proof/ring-deployment-unknown-d.md`

Referee's scripts: `search/ring-deployment-unknown-d/review/` (`med_adversary.py`, `mutants.py`,
`target_occupied.py`, `extremal_check.py`, `extremal_grid.py`). Together they took about 40
CPU-seconds on one core. The author's `median_sim.py` was read and run, but none of its code
was reused.

Sources checked against the report:
- the TCS preprint of Flocchini–Prencipe–Santoro (FPS), downloaded from the author's page;
- Maiti et al., arXiv 2602.11125v1;
- Dieudonné et al. (`papers/Dieudonne2008Circle.pdf`, the arXiv TR);
- `data/problems/ring-deployment.json`.

## 0. Verdict per claim

| Claim | Verdict |
|---|---|
| Prop. 1 (unlimited visibility makes Q1 trivial) and the survey-data discrepancy | **Correct.** The JSON records `"visibility": "unlimited"` for `oriented`, while FPS Theorem 4 has $v > 2d$. |
| **Theorem 5** (MED: odd $n$, unoriented, unlimited visibility, oblivious, ASYNC, non-rigid) | **Correct.** I checked every step by hand. My own adversarial simulation found no violation in 1470 runs, and its checker catches the broken variants. Small presentation fixes are below (§2.4). The result is in fact stronger than stated (§2.5). |
| **Corollary 6** (parity characterisation) | **Correct.** The "only if" (FPS Thm 1) holds for oblivious robots, with SSYNC and instantaneous (rigid) moves, so it covers every scheduler and movement listed. One literature addition is needed (Défago–Konagaya conjecture, §5). |
| Remark 7 / Section 0 / table: "implied by [Maiti2026MinSum]" | **Wording is inconsistent, and the claim is conditional.** Section 0 and the table say "implies". Remark 7 says the definitions were not checked. I checked them (§4): the axis robot is extremal in Maiti's sense. This is proved for the lifted reading of $d_{arc}$ and confirmed numerically for the shortest-arc reading. Recommended status: "implied, if their proofs are correct". |
| Lemma 2, **Prop. 3** | **Correct.** Lemma 2(c) needs one more sentence (§3.1). |
| **Prop. 4** (go-to-half is never exact, $n$ not a power of 2) | **Correct.** |
| **Remark 8** (the memory claim of Theorem 1 is unproven) | **The conclusion is correct**: the proof breaks exactly where the report says. **The counter-rule, as literally written, does not defeat Algorithm 1.** The "follower" status has to be stored persistently (§3.3). |
| **Remark 9** (FSYNC with rigid moves is easy for every $n$) | **Correct** in FPS's synchronous model, where cycles are instantaneous. It needs one sentence about passing in mid-move if moves take time (§3.4). |
| Literature verdicts | **Reasonable.** Add Défago–Konagaya / Dieudonné (§5). My searches found no paper on odd-$n$ exact deployment on the ring without chirality. |

**Overall.** The main result (Theorem 5 and Corollary 6) stands with high confidence. None of
the corrections below changes a theorem statement.

## 1. The model (checked against FPS)

- **Exact deployment.** FPS define it as $d_i(t) = d$ for all $i$, and *solving* as "there
  exists $t'$ such that for all $t \ge t'$ …". So termination is implicit and quiescence is
  forced, as the report says.
- **Unoriented.** Each sensor has its own local coordinate system and they agree only on the
  unit of distance. In Theorem 1 the adversary gives half the sensors one orientation of $C$
  and half the other.
- **ASYNC.** "Sensors can be seen by other sensors while moving, and thus computations can be
  made based on obsolete observations." This matches the report.
- **SSYNC.** FPS define a cycle as an instantaneous event between two clock ticks. So Theorem 1
  uses rigid, instantaneous moves, and its impossibility transfers to non-rigid moves and to
  ASYNC.
- **Cut-short moves.** FPS (A2): a move is "not infinitesimally small (unless it brings the
  sensor to the destination)". This is the $\delta$ assumption, as stated in the report.
- **Minor point 1.** Section 1 says "Robots must not occupy the same point at the same time".
  FPS state this only as a property of *their* algorithms ("all our algorithms will avoid…"),
  not as part of the problem. It does not matter, since MED avoids collisions anyway. Suggest
  rewording.
- **Minor point 2.** FPS themselves are inconsistent between "$v \ge 2d$" (introduction) and
  "$v > 2d$" (Theorem 4). The report uses both: "≥" in Section 0, ">" in Section 1. Say once
  that the paper is inconsistent.

## 2. Theorem 5: independent verification

### 2.1 Frame invariance (checked by hand)

Let $\rho_k = x_k - kd$ with $\rho_{k+n} = \rho_k$.

- **Re-referencing at $r_k$.** $x'_i = x_{i+k}$ (with $+L$ when the index wraps), so
  $\rho'_i = \rho_{i+k} + kd$. The lift constant cancels exactly: for $i + k \ge n$,
  $x_{i+k-n} + L - id = \rho_{i+k-n} + kd$.
- **Reflection.** $x'_i = -x_{-i}$ gives $\rho'_i = -x_{-i} - id = -\rho_{-i}$. Note a sign
  slip in the report: it writes "$\rho'_i = -x_{-i} + id$". The final formula $-\rho_{-i}$ is
  right.
- **Targets.** The median commutes with $\rho \mapsto \rho + c$ and with $\rho \mapsto -\rho$.
  So $m' = m + kd$, resp. $m' = -m$. The physical target $\tau'_i = m' + id$ equals
  $\tau_{i+k}$, resp. $-\tau_{-i}$. The physical target set and each robot's own target are
  therefore frame-free.
- **Scale.** Everything is homogeneous of degree 1, so units need not agree.

### 2.2 Invariants under ASYNC (checked by hand)

- **(I1) and (I2) imply (I3).** Every residue lies between its initial value and $m$, and the
  robots with residue $m$ never move. So at least $(n+1)/2$ residues are $\le m$, at least
  $(n+1)/2$ are $\ge m$, and $m$ is attained. A stale snapshot is still a real configuration
  at its Look time, so it satisfies (I1) and (I2) and gives the same $m$.
- **No crossing.** A forward $r_i$ moving on a stale snapshot taken at time $s$ has
  $x_{i+1}(s) > \tau_i$. Afterwards $r_{i+1}$ either never decreases (forward or placed) or
  stays $\ge \tau_{i+1} > \tau_i$ (backward). Strictness matters here: the arc must *include*
  $\tau_i$. `target_occupied.py` gives an $n = 5$ start in which $r_1$ sits exactly on
  $\tau_0$. MED keeps $r_0$ still, while the variant with "≥" drives $r_0$ onto $r_1$.
- **Progress chain.** A blocked forward robot $r_i$ has $x_{i+1} \le \tau_i$. This excludes
  $r_{i+1}$ being placed (it would be at $\tau_i + d$) or backward (it would be
  $\ge \tau_i + d$). Since a placed robot exists, the chain ends at a robot with a free path.

### 2.3 Simulation (`review/med_adversary.py`; exact `Fraction` arithmetic)

**How it is built.**
- It is written from the report's text alone.
- Every robot computes in its own frame: a random chirality and a random rational unit scale.
  In half of the runs both are **re-drawn at every Look**.
- After every event it checks:
  - the strict lifted order $y_0 < \dots < y_{n-1} < y_0 + L$, which excludes collision,
    passing and wrapping;
  - (I1): each $y_i$ stays between $y_i(0)$ and $\tau_i$;
  - at every Look, both the looking robot's own target and its whole computed target set,
    mapped back to global coordinates, equal $T(C(0))$;
  - at the end: all robots idle, every computed move null, and the configuration equal to
    $T(C(0))$.

**Adversaries.**
- uniformly random interleaving;
- all-look-then-move (every idle robot Looks at one snapshot, then moves execute in small
  pieces, which gives maximal staleness);
- starve-one (one robot holds a stale decision while the others act);
- min-step (moves creep in steps of $\delta/3$ and stop as soon as $\delta$ is covered);
- look-while-moving (Looks are taken preferentially while a neighbour is mid-move).

**Starts.** $n \in \{3, 5, 7, 9, 11\}$:
- random;
- mirror-symmetric through a robot;
- rotational of order 3 ($n = 9$);
- all robots in an arc of length $10^{-4}$, where residues spread to almost $L - d$;
- near-uniform with one robot displaced;
- many tied residues;
- crowded on half the ring.

**Result:** 1470 runs. All reached $T(C(0))$ exactly and quiescently, with no violation of any
check. In total there were more than 250,000 Looks taken while another robot was mid-move,
and decisions up to about 350 events stale. Running time: 32 s.

**Mutation tests (`mutants.py`).** These show that the checker has teeth:

| Variant | Outcome in 60 runs |
|---|---|
| no free-path test | order/collision violations in 38 |
| mean residue instead of median, under ASYNC | "target set changed" in 60 |
| even $n$ with the upper median | "target set changed" in 59 |
| MED itself | 0 |

The "≥ target" variant is not caught by random runs, because the bad event has measure zero.
`target_occupied.py` covers it deterministically.

### 2.4 Presentation fixes for the proof of Theorem 5

1. **Sign slip in the reflection line.** Fix it as in §2.1.
2. **The progress paragraph is correct but loose under ASYNC.** A cleaner closing argument:
   - each robot moves monotonically and in total less than $L - d$;
   - every non-null move covers $\ge \delta$ or ends on the target;
   - so each robot makes finitely many non-null moves, and after some time $T$ every robot is
     static, in a configuration $C^\*$;
   - if $C^\* \ne T(C(0))$, the chain argument gives a robot with a free path in $C^\*$. Its
     next Look (by fairness) yields a non-null move. Contradiction.

   This avoids having to reason about "the number of placed robots increases" while moves are
   pending.
3. **Name the case where a robot's path passes $r_{i+1}$ in the far direction.** $|\delta_i|$
   can be close to $L - d$, so the arc may contain many robots. The rule is only ever decided by
   the *first* robot in the direction of motion. The proof uses this implicitly. One sentence
   would help.

### 2.5 A strengthening the report could state

MED never uses the persistence of a robot's frame:
- every Look computes the same physical targets whatever the frame;
- this includes a chirality and a unit that change from cycle to cycle.

So Theorem 5 holds for **variable (non-persistent) chirality and units**, which is the
weakest standard frame assumption. My runs with frames re-drawn at every Look confirm this.

## 3. The other claims

### 3.1 Lemma 2 and Proposition 3

- **(b)** is correct.
- **(c)** says "the other $n - 1 \ge 2$ robots lie on $U$". This is true: the $n - 2$ robots
  other than $r$ and $s$, plus $r$ after its move. The proof should also say what happens if
  $s$ lands on *another* point of $U$. Every other point of $U$ is occupied, so this is a
  collision, and the result is not uniform. Add this sentence.
- **The adversary of Prop. 3** is fair and correct.
- **The neighbour-only conditions** $\varphi(d, d+y) = 0$, $\varphi(d-y, d) = 0$ and
  $\varphi(d+y, d-y) = -y$ check out, and *Uniform Unknown* meets them with $y < 0$.

### 3.2 Proposition 4

- **The move formula.** FPS's move is $\frac{d_i + d_{i-1}}{2} - d_{i-1} = \frac{d_i - d_{i-1}}{2}$,
  or a term in $v$ when nothing is visible. So every gap stays a
  $\mathbb{Z}[\tfrac12]$-combination of $g_1, \dots, g_n, v$.
- **The update** $g'_i = g_i - x_i + x_{i+1}$ is right.
- **The independence argument** forces the coefficients to be $1/n$. This is valid.
- **Scope.** The statement is about rigid FSYNC and SSYNC executions. Those are admissible
  ASYNC executions, so it also shows that the protocol is not exact under ASYNC. The report
  could say so.

### 3.3 Remark 8: the counter-rule needs a persistent follower flag

The diagnosis is right. FPS Claim 1(1)–(2) use equal views *and equal histories*, and
Algorithm 1's alternation of $S_1$ alone and $S_2$ alone breaks the equal histories.

But apply the rule as written to Algorithm 1:

| Step | What happens |
|---|---|
| (a) | $S_1$ alone: records the configuration, no move |
| (b) | $S_2$ alone: records the configuration, no move |
| (a) | $S_1$ alone: did not move, configuration unchanged, so it moves $\Delta/2$ |
| (b) | $S_2$ alone: the configuration changed and $S_2$ did not move, so it is a follower and stays |
| (a) | $S_1$ alone would finish (it is a leader: $\Delta$), so the adversary activates **both** |

In that last step $S_2$'s Look sees a configuration that has **not** changed since its last
Look. So the literal rule does not classify it as a follower. It falls to "otherwise move
$\Delta/2$". Then $S_1$ moves $\Delta$ and $S_2$ moves $\Delta/2$, and the result is not
uniform.

**Fix.** Make follower status sticky: "once I have found myself a follower, I stay a follower
(store a flag)". With the flag, $S_2$ stays and $S_1$'s $\Delta$ completes the deployment. That
is the narrative the report gives. The conclusion "the memory claim is unproven" is unaffected.

### 3.4 Remark 9

- The mean residue is invariant under translation and reflection, so all robots compute the
  same target set and one rigid FSYNC round finishes. This is correct.
- **The caveat.** If a Move takes time and speeds differ, a forward $r_i$ whose target lies
  beyond $x_{i+1}$ can overtake a slow $r_{i+1}$ in mid-move. State the remark for FPS's
  instantaneous synchronous cycles, or note that collisions are judged only at snapshots.
- The median rule (MED) would also work there, for odd $n$.

## 4. Remark 7 and Maiti et al. (arXiv 2602.11125v1, read in the relevant parts)

**Model.** It matches Theorem 5:
- robots on a given circle, moving only along it;
- ASYNC, non-rigid with $\delta$, oblivious, silent;
- disoriented, with no common chirality and possibly different units;
- global visibility.

**Extremal robot (their Eq. (2)).** Fixing $r_i$ assigns $r_k$ to $x_i + (k - i)d$ (Result 5,
from Bhattacharya et al.). $r_i$ is extremal if the total arc distance $D_i$ is minimal.

**Lifted reading** ($d_{arc} = |\rho_i - \rho_k|$). Then $D_i = \sum_k |\rho_i - \rho_k|$, and
the minimisers are exactly the robots with the median residue. For a mirror-symmetric odd-$n$
start the residues are symmetric about $\rho_0$, so the axis robot is extremal. This is a proof.

**Shortest-arc reading** ($\min(\Delta, L - \Delta)$, the more likely reading). This is not
proved. `extremal_check.py` (20,000 random mirror-symmetric starts, $n = 3$ to $11$) and
`extremal_grid.py` (exhaustive grids: $n = 3$ with 199 starts, $n = 5$ with 1711, $n = 7$ with
1771, $n = 9$ with 715) found **no** start where the axis robot is not extremal, under either
reading.

**Consequences.**
- Every odd-$n$ start lies in their classes I1, I2, I4 or I5, provided that (i) the
  shortest-arc case holds in general and (ii) their long proofs are correct.
- **Fix.** In Section 0 and the table write "implied, conditionally on…" rather than
  "implies". Cite this check for the definitional point. Keep Remark 7's caveat about the
  unchecked proofs.

**Not checked:** their correctness proofs (52 pages).

## 5. Literature

**Searches.** Extended web searches for exact or uniform deployment on a ring or circle by
oblivious, asynchronous, unoriented robots, with odd $n$, and for uniform circle formation on
a given circle. They returned only works the report already lists: FPS, Maiti et al., the
luminous discrete-ring paper, and the planar circle formation of Flocchini et al. 2017.

**Missing item.**
- Dieudonné et al. (the TR read here, line 20 of the abstract) prove the **Défago–Konagaya
  conjecture [DK02]**: "there exists no deterministic oblivious algorithm solving the Uniform
  Transformation Problem". UTP means robots stay on the circle and form a regular $n$-gon;
  oblivious, SSYNC, no common direction.
- Their footnote says FPS proved the same independently.
- Their proof (Lemma 8) uses strict biangular starts, so it needs even $n$. The impossibility
  therefore holds only in the "no algorithm works for every $n$" reading.
- **MED shows that for every odd $n$ UTP *is* solvable**, even under ASYNC with non-rigid
  moves. The report should cite DK02 and state this explicitly. It is the clearest way to put
  the novelty, and it shows that the "for any number of robots" phrasing in the literature
  must not be read per $n$.

**Not accessed (as in the report):**
- the *Encyclopedia* entry, so its "FSYNC open" and "no ASYNC approximate solution" statements
  were not verified by me;
- the Elor–Bruckstein full text;
- the SIROCCO 2026 full text.

**Novelty verdict.** I agree with the report: the parity characterisation as a statement
appears to be new (about 70%). The "if" half is very probably implied by Maiti et al. if their
proofs are correct.

## 6. The author's simulation (`median_sim.py`)

It runs: 40 runs per $n \in \{3, \dots, 11\}$, all uniform, in 0.7 s. Three remarks for
Section 5 of the report:
1. `run_from` and `symmetric_tests` are defined **after** the `if __name__ == '__main__'`
   block and are never called. So the rows "with the target check" and "symmetric" in the
   report's table are not reproduced by running the script. Add a driver.
2. `run_from` checks only for coincident points (`len(set(pos)) < n`), not cyclic order. A
   robot jumping over a neighbour would go unnoticed there. `run` does check order.
3. The target check in `run_from` recomputes targets from a fixed global frame, not from each
   robot's own frame. Frame independence is exercised only indirectly, through `local_move`.

None of these affects the result: my independent simulation covers all three.

## 7. Required and suggested changes (summary)

| # | Location | Change |
|---|---|---|
| 1 | §4.3, residues, reflection line | Fix the sign: $\rho'_i = -x_{-i} - id = -\rho_{-i}$. |
| 2 | Section 0, §2 table, Remark 7 | Make "implied by Maiti" conditional. Add the extremal-robot check (§4 here). |
| 3 | Remark 8 | The follower status must be persistent. As written, the rule does not defeat Algorithm 1 (trace in §3.3). |
| 4 | Lemma 2(c) | Add the case where $s$ lands on another point of $U$ (a collision). |
| 5 | Theorem 5 progress | Optional: the cleaner "finitely many non-null moves, then static" argument. |
| 6 | Theorem 5 | Optional strengthening: holds with variable chirality and units. |
| 7 | Remark 9 | State it for instantaneous synchronous cycles, or address passing in mid-move. |
| 8 | §2 literature | Add Défago–Konagaya [DK02] and Dieudonné's UTP result. MED refutes the per-$n$ reading for odd $n$. |
| 9 | §1 | "Must not occupy the same point" is a property of FPS's algorithms, not part of the problem. Note the paper's $v \ge 2d$ / $v > 2d$ inconsistency. |
| 10 | §5 and `median_sim.py` | Add a driver for `symmetric_tests` and `run_from`, and an order check in `run_from`. |
