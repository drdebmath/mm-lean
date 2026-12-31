# Referee report: `proof/dispersion-rectangular-grid.md`

Report under review: *Dispersion on rectangular oriented grids: rooted dispersion in
$O(\sqrt k + k/W)$ rounds*, with code `search/grid-dispersion/rooted_sim.py`.
Referee scripts: `search/grid-dispersion/review/ma_ccm.py` (independent, agent-level CCM
simulation of MA), `search/grid-dispersion/review/lemma2_check.py` (Lemma 2 and the
ball-count formula), log `search/grid-dispersion/review/sample.log`.

## Overall verdict

**Accept, with minor corrections.** Theorem 3 (rooted dispersion in at most $9r^*(v,k)$ rounds,
with explicit termination and $O(\log k)$ bits), Lemma 1, Lemma 2 (including the corner
bound) and Proposition 4 are correct. The report scopes the result correctly: it settles the
**rooted** special case only, and the open question of Kumar et al. (from *any* initial
configuration, their §2.3 and §6) stays open. I found no mathematical error. The corrections
below are about wording, one bookkeeping point that the timing bound needs, and how far the
author's code can be reproduced.

| claim | verdict |
|---|---|
| §1 model vs. Kumar et al. §2 | correct (one wording point, M1) |
| Lemma 1 (lower bound $r^*$ on every instance) | correct |
| Lemma 2 ($r^*=\Theta(\sqrt k+k/W)$, corner bound) | correct; checked exhaustively up to $12\times40$ |
| Theorem 3: correctness | correct |
| Theorem 3: time $\le 9r^*$ | correct and tight (equality at $k=2$); needs the bookkeeping in T1 |
| Theorem 3: termination, memory | correct |
| Corollary | correct, but its last sentence overstates (C1) |
| Proposition 4 (Hall) | correct |
| SRC conditional remark | plausible and correctly labelled as conditional |
| §5 computer checks | reproduced for squares; the thin-grid run is not in the script (S1) |
| Literature verdict | agree (moderate–high confidence) |

## 1. The model

I checked the model against arXiv 2610.16935v1, §2 (local PDF `Kumar2026Grid.pdf`):
- an oriented square grid with ports 1–4 = N/E/S/W, labelled consistently;
- $k\le n$ agents with unique identifiers of $O(\log k)$ bits and $O(\log k)$ bits of persistent
  memory;
- synchronous CCM rounds, and in Communicate an agent reads the states of all agents on its node;
- any number of agents may share a node or an edge, and there is no edge-crossing detection;
- the task (§2.3): from any $C_0$, reach a configuration with at most one agent per node, and
  every agent stops.

The report transposes this model to a $W\times H$ rectangle faithfully. The paper itself gives
the boundary as a missing port (§3.2, §5), which is what the report uses.

- **M1 (wording).** The report says agents "know neither … $k$". That is true of the paper's
  model. MA, however, assumes that the start is rooted, and its agents learn $k$ at round 0. The
  report says so in §0 and §6. It would help to state in §1 that MA is an algorithm for the
  class of rooted starts only. Run from a non-rooted start, it is not correct: separate groups
  would each compute their own "$k$" and could choose the same targets.

## 2. Lemma 1

The proof is correct. An agent moves at most one edge per round, so after $t$ rounds every
agent lies in $B(v,t)\cap G$. A dispersed configuration needs $k$ distinct nodes, hence
$t\ge r^*(v,k)$. The bound counts rounds until the agents are dispersed, so it also bounds the
rounds until they terminate.

## 3. Lemma 2

**Lower bound.**
- $|B(v,t)\cap G|\le 2t^2+2t+1$ gives $t\ge\sqrt{(k-\frac12)/2}-\frac12\ge\sqrt{k/2}-1$.
- Each of the $W$ lines along the long axis meets the ball in at most $2t+1$ nodes, which gives
  $t\ge(k/W-1)/2$.

**Corner.**
- $(t+1)(t+2)/2\ge k$ gives $t\ge\sqrt{2k+\frac14}-\frac32>\sqrt{2k}-2$.
- $W(t+1)\ge k$, with $t$ an integer, gives $t\ge\lceil k/W\rceil-1$.

Both agree with the paper's §6.

**Upper bound.** I checked the quadrant argument line by line:
- $a\ge(X+1)/2$ and $b\ge(Y+1)/2$, so $A\ge W/2$ and $AB\ge WH/4$;
- $f(t)=A(t+1)-A(A-1)/2$ on $[A-1,B-1]$, and $f(t)\ge A(t+1)/2$ there;
- the three cases for $t_0$ when $k\le WH/8$, and the diameter case when $k>WH/8$ (since
  $X+Y-2<2H<16k/W$).

The stated upper bound $\lceil\sqrt{2k}\rceil+\lceil16k/W\rceil$ is weaker than the $t_0$ in the
proof, which is harmless.

**Computer check** (`lemma2_check.py`, 17 s). It covers every grid with $W\le12$ and $H\le40$, in
both orientations, every root and every $k\le WH$: 28 359 500 triples.
- There are no violations of the lower bound, the upper bound or the corner bound.
- The largest $r^*/\text{upper}$ is 0.222, so the constants are loose.

Minor: at $k=1$, $r^*=0$ while $\sqrt k+k/W\ge1$, so "$\Theta$" should be read for $k\ge2$.

## 4. Theorem 3

**The ball-size formula.** $G$ seen from $v$ is the box $[-d_W,d_E]\times[-d_S,d_N]$. That box
is convex and axis-parallel, so $|B(v,t)\cap G|$ is the number of lattice points of the diamond
inside the box. Nothing "wraps around a corner region": a diamond that pokes past two walls
near a corner is cut by both inequalities independently, and the count is still exact. A team
that walks without hitting the wall records $c_D=r_i$. Every point of $B(v,r_i)$ has
$|a|,|b|\le r_i$, so replacing $d_D$ by $\min(d_D,r_i)$ does not change the count for any
$t\le r_i$. Hence $N_i$ and every $|B(v,t)\cap G|$ with $t\le r_i$ are exact, and so is $t^*$.
`lemma2_check.py` compares this column formula, with power-of-two caps, against brute force on
a fifth of all roots of all grids up to $12\times40$, for every $t$. All counts agree.

**The teams return in time.** In phase $i$ a team walks out $\min(d_D,r_i)$ steps and back, in
at most $2r_i$ rounds. Phase $i$ occupies rounds $P_i..P_i+2r_i-1$ with $P_i=2(2^i-1)$. At round
$P_{i+1}$ every agent is on $v$ and reads the four $c_D$ (each team is nonempty when $k\ge4$,
since teams are the classes of $\rho\bmod4$).

**Distinct targets.**
- The list $B(v,t^*)\cap G$ in the order (distance, $a$, $b$) has at least $k$ entries.
- Every agent computes the same list, from the same $c_D$ and $k$.
- The ranks are distinct, so the targets are distinct nodes of $G$.

**Walks stay in $G$.** An East/West-then-North/South walk from $v$ to a node of a box is
monotone in each coordinate, so it never leaves the box. Agents may share nodes and edges in
transit (§2.2 of the paper).

My agent-level simulation enforces this: every move goes through a port that exists, or the
run aborts.

**Time.** For $k\ge4$, $I$ is the least $i$ with $2^i\ge r^*$, so $2^I<2r^*$. The total is
$2^{I+2}-2+r^*<9r^*-2$.

For $k\le3$:
- $k=2$: $T\le8+1=9=9r^*$, which is attained at every interior root;
- $k=3$ with $r^*=2$: $v$ has degree 1, so the grid is a path and $v$ is one of its ends, and
  $T\le8$.

**T1 (bookkeeping, needed for the factor 9 when $k\le3$).** The bound $8r_i$ for a sequential
phase holds only if the group starts the next direction, or makes the decision, in the very
round after it is back on $v$. My first implementation recorded the return one round late, in
the round after arrival. That cost one idle round, and the $k=2$ instance on $3\times3$ from the
centre then took $T=10>9r^*$. MA as described is fine: the agent knows on its last back-step
that it will be on $v$ after the move. The report should state this ("a direction is closed on
the back-step that reaches $v$") because the bound is tight there. For $k\ge4$ the timing is
fixed by the round counter, and the issue does not arise.

**Termination.** An agent enters its terminal state on the round of its last move, or at once
if its target is $v$, and never moves again. All agents have terminated by round $T$, so
termination is explicit.

**Memory.** Each agent stores:
- its identifier;
- $k$ and its rank $\rho$, both at most $k$;
- the round counter, at most $9r^*\le9(k-1)$;
- $i$ and $r_i<2r^*$;
- the step counter;
- the four $c_D\le r_i$;
- the target offset, at most $t^*$.

All of these are $O(\log k)$ bits. The decision ($N_i$, $t^*$, the $\rho$-th offset) can be
computed by nested loops with counters bounded by $O(k^2)$, so it needs $O(\log k)$ bits of
working space. In my simulation every stored integer is at most $9k+2$ in every instance (this
is asserted).

## 5. Corollary and Proposition 4

**Corollary.** The bound is correct.

- **C1 (overstatement).** The last sentence says "This is the bound 'that depends on $W$ and
  $H$' asked for". The *bound* is the right one. The question in Kumar et al. §6 and in the
  survey is about an algorithm for *any* initial configuration. Suggested wording: "this
  settles the rooted (in particular corner) instance of the question; the general question
  remains open (§7)." §0 already says this correctly.

**Proposition 4.** Correct.
- Hall's condition holds, because any agent's position $p$ has $|B(p,R(k))\cap G|\ge k\ge|S|$.
- Moving the agents simultaneously along shortest paths is allowed in this model.
- The lower bound comes from Lemma 1 at the maximising root.

So the full-information worst case is exactly $R(k)$.

**SRC remark.** I read SRC §3.2 and §3.7. A sweep covers a $\gamma\times\gamma$ square with
$\gamma=2\lceil\sqrt m\rceil\le2\lceil\sqrt k\rceil$. If $W\ge2\lceil\sqrt k\rceil$, then the
square reflected at a hit corner always fits in the rectangle, and the "terminating whole-grid
sweep" case, which needs a clip on both axes from a corner, cannot fire. The remark is
therefore consistent with SRC's text, and it is correctly labelled as conditional on SRC's
unchecked proofs.

## 6. Computer checks

**Author's code.** `rooted_sim.py` reproduces its summary. With MAXS=6 it reports 5 278
instances, max ratio 9.000 overall and 7.889 for $k\ge4$. The claimed count of 86 779
instances for MAXS=10 equals $\sum_{W\le H\le10}(WH)^2$, as it should. Two problems:

- **S1 (reproducibility).** §5 reports a thin-grid run ($W\in\{1,2,3,5\}$, $H=30$, three roots)
  that the script does not contain. The `main` function only loops over $W\le H\le$ MAXS. Add
  that run to the script, or drop the sentence.
- **S2 (coverage).** The script always puts the short axis on the x-axis, which is the axis MA
  walks first. The transposed orientation is never exercised. The docstring also says that each
  agent "sees only the states of agents on its node", but the code simulates per team, as §5
  admits. Both are harmless for correctness, but the docstring should match §5.

**Referee's independent simulation** (`review/ma_ccm.py`). Each agent is its own state machine
`step(state, co-located states, ports)`. The engine applies the moves and rejects any move
through a missing port. Each instance gets random distinct identifiers in $[1,k^2+1]$. $r^*$ is
computed by brute force from the grid, independently of the agents' formula. Every instance is
run in both orientations ($W\times H$ and $H\times W$).

- **Exhaustive:** every $W\le H\le6$, every root, every $k$: 10 556 instances, all dispersed,
  all terminated, no illegal move, $r^*\le T\le9r^*$. The largest ratio is 9.000, at $k=2$ on
  $3\times3$ from the centre. For $k\ge4$ it is 7.889, the same as the author's.
- **Up to $12\times40$:** every $W\le12$, with $H\in\{W,12,25,40\}$ and both orientations.
  - At **every root**: $k\in\{1,\dots,8,\lfloor n/8\rfloor\}$ and every sampled $k\le n/8$.
  - At the four corners, the centre and two edge midpoints: also
    $k\in\{\lfloor n/3\rfloor,\lceil n/2\rceil,n-1,n\}$.
  - Result: 121 082 instances, all correct. The largest ratio for $k\ge4$ is 8.697, on the path
    $1\times40$ from $(0,5)$ with $k=39$.

The budget did not allow all large $k$ at all roots in the agent-level model: a first,
broader run was stopped. Lemma 2's check above does cover all roots and all $k$ for the
arithmetic part.

## 7. Literature

I checked:
- arXiv 2610.16935 §2, §3.2, §3.7, §5 and §6;
- Kshemkalyani–Molla–Sharma (arXiv 1812.05352), §5.4: "Suppose the values of $x$ and $y$ are
  known to robots"; Theorem 5.8 gives $O(\min(k,\max(x,y)))$, which confirms the report's table
  row;
- web searches in extended and standard mode, for rooted, rectangular and grid dispersion with
  local communication, 2025–2026.

I found no paper that states rooted dispersion on rectangles in $O(\sqrt k+k/W)$, and no forward
citation of SRC. Its ingredients are standard: co-located agents count and rank themselves, and
doubling is a standard technique. The $O(\sqrt k)$ global-communication algorithm for square
grids in Kshemkalyani et al. likewise relies on knowledge that a group can gather. The report's
own judgement ("elementary, folklore ingredients; claimed as settling the rooted case, not as a
new technique") is therefore the right framing.

**Verdict:** I agree. Confidence that it is unpublished: moderate–high.

**Not accessed:** Google Scholar, and the full text of arXiv 2503.16216 (not needed: its $O(k)$
bound is implied by the general-graph result, and the report uses it only as context).

## 8. Requested changes (none affects the results)

1. **T1:** state that a sequential direction is closed on the back-step that reaches $v$, so a
   phase for $k\le3$ costs exactly $\sum_D 2\min(d_D,r_i)\le8r_i$ rounds. The bound $9r^*$ is
   tight at $k=2$.
2. **C1:** in the Corollary, replace "This is the bound … asked for" by the rooted-case wording
   suggested in §5 above.
3. **M1:** in §1, say that MA is designed for rooted starts and is not correct from other starts.
4. **S1/S2:** add the thin-grid run to `rooted_sim.py`, or drop it from §5, and fix the
   docstring. Optionally test the transposed orientation too.
5. Lemma 2: note that $\Theta$ is meant for $k\ge2$.

**CPU used by the referee:** about 14 minutes on one core, which is slightly over the
10-minute guideline because of the stopped broad run.
