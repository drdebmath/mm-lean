# Verification of `search/dispersion/`, `search/dispersion2/`, `search/trees/`, `search/terminating/`

Scope: read-only review plus re-runs of the code cited by the reports listed below. No file in
the repository was created, modified, moved or deleted; the only file written is this one.
Temporary scripts and extracts live in
`(temporary folder)`.
Interpreter: `.venv/bin/python` (CPython 3.13.16). Total CPU used
by the runs below: about 5 minutes on one core. Two runs (`unfold.py 40000 2`, `unfold.py 60 6
counter`) needed 66 s and 98 s respectively, i.e. slightly more than the 60 s guide; both
finished and their output is reported.

## Summary table

| file | purpose | report it supports | ran? | verdict |
|---|---|---|---|---|
| `search/dispersion/ring_visible_sim.py` | simulate Straight-Settle in the model where a terminated agent is *detectable*; check dispersion, termination, and the round bound | `proof/dispersion-ring.md` §3 (Theorem 2, "Simulation") | yes (5 seeds + an instrumented copy) | **OK** (2 minor notes) |
| `search/dispersion2/fence_sim.py` | simulate Fenced-Settle under the promise `k = n` with *invisible* terminated agents; check (I1)–(I4), safety, the settling bound, termination, dispersion | `proof/dispersion-promise.md` §5 (Theorem A) | yes (`fence_sim.py 3000 2`) | **OK** (1 minor note) |
| `search/dispersion2/review/modelcheck.py` | exhaustive model check of Fenced-Settle: all reachable states from all initial configurations, all leader and role choices; liveness and mutation tests | `proof/dispersion-promise.md` §5 (referee checks), `proof/dispersion-promise-review.md` §1.5 | yes (`6 0`, `6 1`, `6 2`, 3 mutations) | **OK** |
| `search/dispersion2/review/mc7.py` | the `n = 7` case of the model checker for 8 port labellings | same | yes | **OK** |
| `search/dispersion2/review/randsim.py` | adversarial randomised runs of Fenced-Settle with the algorithm's own probabilities, `n` up to 256 | same | yes (default seed 5) | **OK** |
| `search/trees/unfold.py` | computer check of Lemma 3 (unfolding): long trips, translations `G`, block isometries, consistency (★), the run on `T'`, the visited-set bound | `proof/trees-known-n.md` §5 | yes (3 modes) | **OK** (4 minor notes) |
| `search/trees/review/check_unfold.py` | the referee's *independent* end-to-end check of Lemma 3 (own tree model with degree-2 terminals, `K_eff`, numerical checks of (C1)–(C3), (I1)–(I3), (★), explicit finite `T''` validated and re-simulated) | `proof/trees-known-n-review.md` §2 | yes (3 kinds) | **OK** |
| `search/trees/review/check_star.py` | stress test of the consistency claim (★) on arbitrary sequences of admissible axes | `proof/trees-known-n-review.md` §2 | yes | **OK** |
| `search/trees/review/small_k.py` | exhaustive lazy-backtracking search for `K`-state robots that explore-with-stop every port-labelled tree of max degree 3 with 2..N nodes | `proof/trees-known-n-review.md` §2 | yes (`2,3,4,5 8 10`) | **OK** |
| `search/terminating/depth_sides.py` | two-sided (side, depth) abstraction of Lemma D (depth lemma): deepest reachable depth inside an empty arc, over all 12 decision tables | `proof/crash-terminating.md` §5 (Lemma D, Theorem B) and §7; `proof/crash-terminating-review.md` B-2 | yes | **OK** (1 minor note) |
| (no file) the checks of `proof/trees-known-n-every-n.md` §8 | padding lemma, completeness lemma, corridor trap | `proof/trees-known-n-every-n.md` §8 | **not run — no code in the repository** (only a skeleton in the report's appendix) | see details |

Nothing in scope is a **BUG**. Every number quoted by the reports that I could re-run was
reproduced exactly, and each simulator's model matches the report and the papers. The
minor notes below are documentation imprecisions and latent fragilities, not wrong results.

---

## 1. `search/dispersion/ring_visible_sim.py` — **OK**

**What it checks.** Theorem 2 of `proof/dispersion-ring.md`: *Straight-Settle* on an
anonymous ring, in the model `M_vis` where an active agent can tell whether a terminated
agent sits on its current node. The script runs random instances (random port labels, random
`k ≤ n`, random or clustered starts), asserts that the final configuration is dispersed, and
reports the maximum ratio (last termination round)/`k`.

**Report it supports.** `proof/dispersion-ring.md` §3, last paragraph of Theorem 2:
"runs 7,840 random instances: n ≤ 39 plus n ∈ {100, 257} … All instances dispersed. The last
termination round was always ≤ k−1; the maximum ratio (last round)/k was 0.995. Total CPU time
was under 1 s."

**Re-runs.**

```
$ python ring_visible_sim.py 1
trials 7840 all dispersed; max (last termination round)/k = 0.9946524064171123      (0.19 s)
$ python ring_visible_sim.py 2  -> 0.99609375      $ python ring_visible_sim.py 3 -> 0.9868421052631579
$ python ring_visible_sim.py 7  -> 0.9916666666666667   $ python ring_visible_sim.py 42 -> 0.9947089947089947
```

7,840 instances, all dispersed, maximum ratio 0.9947 ≈ the quoted 0.995, CPU well under 1 s.
The instance count is reproducible from the source: `range(1,40) + [100, 257]` gives 41 sizes
× (200 or 20) trials = 39·200 + 2·20 = 7,840 (`ring_visible_sim.py:55-56`).

**Model vs. the report and the papers.** I checked the three points that matter.

* *Leader election.* `lle` (`ring_visible_sim.py:9-17`) is exactly Molla–Moses's
  Local-Leader-Election as printed in `Molla2019Randomness.pdf` §3.1: "Each robot starts off
  as a candidate … If tails (and at least one other robot broadcasts in that sub-round) it
  stops being a candidate … If tails and no other robot broadcasts in that sub-round, it
  remains a candidate." The code keeps `cand` unchanged when nobody heads, shrinks it to the
  heads when ≥ 2 head, and elects the unique head — the same rule. LLE runs inside one round
  in O(log k) sub-rounds, as the model requires ("bounded, but free").
* *Terminated agents.* They are visible to the active agents (the `occupied` array), never
  move, never communicate, and are excluded from `at`, so they take no part in any LLE —
  exactly `M_vis` of Theorem 2. The only global data consulted by a decision is
  `occupied[v]` for the agent's *own* node `v`, so no global information leaks into the
  algorithm.
* *Port labels and orientation.* `nbr`/`port_to` (`ring_visible_sim.py:21-25`) give each node
  a random port-0 direction, independent per node: no orientation, no chirality, and the
  agent only records the port it entered by (`entry`), as the model demands.

**Issues.**

1. *(minor)* `n = 1` and `n = 2` are outside the model. `proof/dispersion-ring.md` §1 fixes
   "Ring size. n ≥ 3, so that C_n is a simple cycle", but `ring_visible_sim.py:55` iterates
   over `range(1, 40)`, so 400 of the 7,840 instances are on degenerate cycles: for `n = 1`
   both ports lead to the same node, and for `n = 2` the two ports of a node lead to the same
   neighbour, which makes `port_to` and the "keep going straight" rule degenerate. The extra
   instances are trivial and do not affect the conclusion, but the report's phrase "n ≤ 39"
   should read "3 ≤ n ≤ 39".
2. *(minor)* The shipped bound check is one round weaker than the theorem: `assert r <= k`
   (`ring_visible_sim.py:33`) permits the last termination in round `k`, whereas Theorem 2
   claims "by the end of round k−1". I re-checked with an instrumented copy (in the scratch
   directory) that asserts `max(tterm) <= k-1`: it passes for 5 seeds × 7,840 instances
   (39,200 instances), so the report's claim is true, but the shipped script does not test it.
3. *(documentation, in the report, not the code)* `proof/dispersion-ring.md` §3, Algorithm
   step 1, reads "If a terminated agent is present at v, do nothing in this step", which is
   ambiguous. The simulator (and the proof of Theorem 2) lets the agents at `v` still move
   straight; only the LLE/termination is skipped. The wording should be "do not run the LLE
   and do not terminate", otherwise step 3 contradicts it.

---

## 2. `search/dispersion2/fence_sim.py` — **OK**

**What it checks.** Theorem A of `proof/dispersion-promise.md`: *Fenced-Settle* under the
promise `k = n`, in the model `M_inv` (a terminated agent is invisible: Das–Bose–Sau,
`Das2021MemoryOptimal.pdf` §3.2, "a robot cannot distinguish between an empty node and a
node with a terminated robot" — I confirmed this sentence in the local PDF). The simulator
lets agents act only on the *active* agents at their own node and uses the global
"who terminated where" array only inside assertions; it checks (I1)–(I4), that no node ever
gets a second terminator, the settling bound "every extra settles by phase k−1", termination,
and the dispersion of the final configuration.

**Re-run.** `python fence_sim.py 3000 2` (8.95 s):

```
k = n: 3000 instances, all terminated dispersed; max (settle phase+1)/n = 1.000; max rounds/n = 63.00
n=100: random start max rounds 342 (3.42 n); rooted max 369 (3.69 n)
n=400: random start max rounds 1161 (2.90 n); rooted max 1269 (3.17 n)
n=1600: random start max rounds 4710 (2.94 n); rooted max 4848 (3.03 n)
k < n: 1500 instances, safety held, all extras settled by phase k-1, none terminated (as predicted)
```

Every number quoted in `proof/dispersion-promise.md` §5 is reproduced exactly: "3,000
instances … All terminated dispersed; every invariant held; the last extra settled by phase
n − 1 (bound attained); total time ≤ 63n for tiny n … n = 100: ≤ 3.69n rounds; n = 400: ≤
3.17n; n = 1600: ≤ 3.03n", and "k < n: 1,500 instances … safety held, all extras settled by
phase k − 1, and no instance terminated, as predicted by Remark 1". The CPU time is 9 s
against the report's "about 11 s".

**Model vs. the report.** The phase structure of `fence_sim.py:58-152` matches §4.2 of the
report round by round: settling and moving extras in round 3j with the owner's flags
broadcast and `arc := flag[exit port]`; the LLE restricted to the extras with `arc = 0` at an
ownerless node; the role draw "`flag = (1,1)` ⇒ candidate, otherwise 1/2 candidate, 1/2 helper
with `tp` uniform among the free ports" (`fence_sim.py:97-101`); helpers moving out in round
3j+1 and announcing their entry port at the host in 3j+2; the commit test "for both ports,
`flag[p] = 1` or a helper entered through p" (`fence_sim.py:129`); helpers returning and
setting `flag[tp] := 1` only when the host committed (`fence_sim.py:141-146`). The LLE is
abstracted as "a uniform random choice of leader", as the report states.

**Issue.**

1. *(minor, in the report's wording)* `proof/dispersion-promise.md` §5 says the assertions
   "check (I1)–(I4) at every phase start". In `fence_sim.py`, (I1), (I2) and (I3) are
   indeed checked at every phase start (`fence_sim.py:67-92`), but (I4) ("both neighbours of
   every terminated node are terminated or owned") is checked only *indirectly*, at the moment
   a hole acquires an owner (`fence_sim.py:91-92`). The direct check of (I4) does exist, in
   the referee's `modelcheck.py:45-47`, so the property is covered by the corpus; the report
   overstates what `fence_sim.py` alone does.

---

## 3. `search/dispersion2/review/modelcheck.py` and `mc7.py` — **OK**

**What they check.** An independent exhaustive model check of Fenced-Settle: for a fixed ring
and port labelling, all states reachable from all initial configurations with `k` agents,
branching on every leader choice (over the distinct local states of the participants) and
every role choice; then (I1)–(I4) at every phase start, no second termination on a node,
"every extra has settled by phase k−1" (layered BFS), a dispersed final state, and liveness
("from every reachable state the all-terminated state is reachable"), plus mutation tests via
the environment variable `MUT`.

**Re-runs.**

```
$ python modelcheck.py 6 0       (16.2 s)
n=3 k=3: all 8 labellings OK; total reachable states 228
n=4 k=4: all 16 labellings OK; total reachable states 1824
n=5 k=5: all 32 labellings OK; total reachable states 15076; stats arc1_on_term 1264
n=6 k=6: all 64 labellings OK; total reachable states 126472
$ python modelcheck.py 6 1   -> all labellings OK for k = n-1 (96/736/6200/52752 states)
$ python modelcheck.py 6 2   -> all labellings OK for k = n-2 (48/320/2480/20832 states)
$ python mc7.py               (15.3 s)
n=7 lab=0000000: OK, 6429 reachable states ... (8 labellings, all OK)
```

This reproduces the referee's numbers exactly: "126,472 states for n = 6", "for n = 5 there
are 1,264 reachable states in which an extra with arc = 1 stands on a terminated node",
"8 labellings for n = 7 (oriented, alternating, split, 5 random)" — `mc7.py:5` uses exactly
`0`, `0b1010101`, `0b0001111` plus 5 random labellings (seed 3). The `k = n−1, n−2` runs
confirm "safety held and nothing terminated" (`check`, `modelcheck.py:163-165`).

**Mutation tests (the checker has teeth).** Each mutant aborts at once, with exactly the
failure the report names:

```
MUT=ignore_arc      -> AssertionError: settle on terminated node          (modelcheck.py:80)
MUT=one_side        -> AssertionError: ('I2', ...)                        (modelcheck.py:44)
MUT=no_arc_on_commit -> AssertionError: ('I3a', ...)                      (modelcheck.py:54)
```

**Soundness of the liveness step.** The chain is finite and every leader/role choice has
positive probability, so "the all-terminated state is reachable from every reachable state"
(`modelcheck.py:167-181`) is equivalent to termination with probability 1. The settling bound
is tested at BFS depth `k`, i.e. on the states after `k` phases (phases 0 … k−1), which is
exactly "settled by phase k−1" (`modelcheck.py:138-142`). The decisions use only the active
co-located agents (`modelcheck.py:57-124`); the global `term` vector appears only inside
assertions. No issues.

---

## 4. `search/dispersion2/review/randsim.py` — **OK**

**What it checks.** Randomised runs of Fenced-Settle with the algorithm's own probabilities
(LLE = uniform leader among participants, role C w.p. 1/2, helper w.p. 1/2 with a uniform
free target port), on oriented / alternating / split / random labellings for `n` up to 256 and
six adversarial-looking start configurations.

**Re-run** (`python randsim.py`, default seed 5, 3.7 s): every run terminated dispersed, the
invariants held, the settle phase was always ≤ n−1 and attained, and the script's own
assertion `rounds <= 3(n−1)+3+192 ln n` for `n ≥ 8` (`randsim.py:140`) never fired. The
printed maximum number of "arc-crossing extra-phases" is **11,904** for the `group+line`
instance at `n = 256`, matching the referee's "up to 11,904 extra-phases spent on terminated
nodes" exactly.

**One remark, not an error.** The refereer's "the number of phases after settling stayed below
32 ln n for n ≥ 7" is only *printed* by the script, not asserted; the printed values are
consistent with it (`n = 7`: max tail 42 ≤ 32 ln 7 = 62.3; `n = 3, 4` exceed 32 ln n, which
is why the referee restricted the statement to `n ≥ 7`).

---

## 5. `search/trees/unfold.py` — **OK**

**What it checks.** Lemma 3 (unfolding) of `proof/trees-known-n.md`: on an implicit deep
coloured tree in `Γ = Z2*Z2*Z2`, decompose the run of a `K`-state robot into short and long
trips, compute the translation `G` and its length `l` of each long trip, build the block
isometries `γ_{k+1} = γ_k G^{D/l}`, check the consistency claim (★), build `T'` implicitly,
re-simulate the robot on `T'`, and check the halting time, the final state and the visited-set
bound.

**Re-runs.**

```
$ python unfold.py 40000 2      (66 s)
{'ok': 13129, 'long1': 433, 'long2': 102, 'long3': 0, 'maxblocks': 2}
$ python unfold.py 3000 7       (4.3 s)
{'ok': 997, 'long1': 40, 'long2': 13, 'long3': 0, 'maxblocks': 2}
$ python unfold.py 60 6 counter (98 s)
{'ok': 13, 'long1': 13, 'long2': 12, 'long3': 10, 'long5': 6, 'maxlongs': 13, 'maxblocks': 14, 'skip': 1}
```

These reproduce the report's §5 numbers exactly ("13,129 halting instances, all checks
passed; 433 had ≥ 1 long trip and 102 had 2 long trips"; "13 halting instances, all passed,
with up to 13 long trips and 14 distinct blocks … One instance was skipped"), and the
referee's re-run ("997 halting instances, 13 of them with 2 long trips").

**Model vs. the report.** The port model is right: at an internal node the three ports are
the three generator colours (a bijection), the edge `{z, z·c}` carries colour `c` at both
ends, and a leaf has the single port 0 (`unfold.py:80-93`). `autonomous` computes the
preperiod `t` and period `p` of the degree-3 input sequence, `G = y·w·y^{-1}` is the
translation of the periodic part and `l = cyc_len(G)` its translation length; the script
asserts `D % l == 0` and that the trip escapes (`G² ≠ 1`). The block construction follows
§4.3 of the report, and the consistency check covers (★)'s first two bullets ("equal centres
have equal plugs", "no centre lies in another plug branch") — which is exactly what the
report's §5 item 5 claims. The `T'` simulation reproduces the halting time
(`steps + Σ m_k p_k`) and the final state, and asserts `|V'| ≤ K·steps + K²D + 1` (the
referee had already noted that this bound is weaker than the proof's).

**Issues (all minor, none affecting the results).**

1. `DeepTree.internal` (`unfold.py:61-66`) decides the type of a word `z` from `z` alone, so
   for `E > 0` a word can be "internal" while its parent is a "leaf"; the docstring's "z in T
   iff all proper prefixes are internal" is therefore not implemented. Such nodes are
   unreachable by the robot (a leaf has only the edge to its parent, so a child of a leaf can
   never be entered), so the simulated structure is well formed on the visited region, but the
   model is looser than the docstring says.
2. In the `T'` simulation the move out of a leaf uses the **absolute** parent `z[:-1]`
   (`unfold.py:87`) instead of the plug-relative parent `g·rel[:-1]`. These coincide because
   the products `γ_k·x` are reduced (by the (C2) orientation property, `last(γ_k) = j_{k−1} ≠
   j_k`). I verified this empirically: over 140 halting instances with 222 leaves lying inside
   plugs, the plug-relative and the absolute parent agreed in every case, and the traces
   produced with the corrected (plug-relative) rule were identical to the shipped ones. It is
   a latent fragility (the code relies on a property it does not check), not an error in the
   runs performed.
3. `analyse` can return the string `'skip'` only on the `D is None` branch
   (`unfold.py:133-147`); on the branch used by `main` (`D` given) a long trip whose
   autonomous phase contains a final state trips `assert t is not None` (`unfold.py:155`) and
   aborts the whole run instead of being skipped. Not triggered in 43,060 instances.
4. The shipped script does not check (C2) (the orientation of `G`: first letter = direction of
   translation, last letter = source direction). The referee's `check_unfold.py` does
   (`check_unfold.py:194`).

---

## 6. `search/trees/review/check_unfold.py` — **OK**

**What it checks.** The referee's independent end-to-end check of Lemma 3: its own tree model
(with degree-2 terminals), `K_eff` instead of `K`, numerical checks of (C1), (C2), (C3),
(I1), (I2), (I3) and (★), and an *explicit* finite `T''` (visited set plus neighbours) built
as a port-labelled graph, validated (tree, max degree 3, consistent ports) and re-simulated by
a simulator that knows nothing about `Γ`.

**Re-runs.**

```
$ python check_unfold.py 300 1 random
random {'halted': 83, 'inhyp': 79, 'inhyp_long1': 2, 'inhyp_long2': 1, 'out': 4, 'out_fail': {}, ...}
$ python check_unfold.py 300 1 modal
modal  {'halted': 95, 'inhyp': 64, 'inhyp_long1': 16, 'inhyp_long2': 1, 'out': 31, 'out_fail': {}, ...}
$ python check_unfold.py 6 1 counter
counter {'halted': 1, 'inhyp': 0, 'out': 1, 'out_fail': {}, 'maxlongs_any': 25, 'maxfresh_any': 25}
```

No failures in any mode (`out_fail` empty), consistent with the referee's table ("Failures:
0" in all three rows). The code is genuinely independent of `unfold.py` (own `mul`, own
`Tree` class with degree-2 terminals, own simulator), and the in-hypothesis instances produce
fewer long trips than the referee's longer run, as expected from the smaller sample.

---

## 7. `search/trees/review/check_star.py` — **OK**

**What it checks.** (★) on arbitrary sequences of admissible axes (`G` cyclically reduced,
length ≤ K, first letter `j_{k+1}`, last letter `j_k`), with `D` the least multiple of
`lcm(1..K)` that is ≥ `cK`, for `c = 16` (the proof) and smaller.

**Re-run** `python check_star.py 2500 1 16` (16.3 s):

```
c=16 {'ok_blocks>=5': 1043, 'ok_blocks>=0': 959, 'ok_blocks>=10': 432, 'ok_blocks>=15': 66}
```

No violation, and 1,043 of the 2,500 sequences had ≥ 5 distinct blocks, 432 had ≥ 10 and 66
had ≥ 15 — matching the referee's "2,500 sequences had no violation. Many had 5–15+ distinct
blocks."

---

## 8. `search/trees/review/small_k.py` — **OK**

**What it checks.** A lazy-backtracking exhaustive search for `K`-state robots that explore
with stop *every* port-labelled tree of maximum degree 3 with 2..N nodes, from every start
node (Moore robot, exit port `λ(s) mod deg`, input `(entry port, degree)`, one final state).

**Re-run** `python small_k.py 2,3,4,5 8 10` (10.2 s):

```
n=2: 1 … n=8: 4552 start-rooted port-labelled trees
K=2: largest N with a robot exploring all trees of size 2..N: 2 (exhaustive, 0.0s)
K=3: … 3 (exhaustive, 0.0s)
K=4: … 3 (exhaustive, 0.0s)
K=5: … 4 (timeout, 10.0s)      # the referee reached "exhaustive" with a longer limit
```

The test-set sizes (1, 3, 12, 50, 219, 987, 4552 for `n = 2..8`) and the values
`N_max = 2, 3, 3, 4` are exactly the referee's. The search is complete up to renaming of the
non-final states (new states are introduced as `maxused+1`, `small_k.py:111-113`), which is a
legitimate canonical form since only `s0` is distinguished. No issues.

---

## 9. `search/terminating/depth_sides.py` — **OK**

**What it checks.** Lemma D (depth lemma) of `proof/crash-terminating.md` (§5, used in
Theorem B): two correct one-colour robots in an empty arc `I` of ≥ 9 nodes, every other robot
outside `I`; with the rule "a correct robot at depth ≥ 1 in `I` with a symmetric view that
moves goes one step shallower", neither robot ever reaches depth 5 in `I`. The script
abstracts each robot to `(side, depth)` and explores the reachable set for all 12 decision
tables (the three deep views `1·0·0`, `2·0·0`, `1·0·1`, two tie-break bits each and three
options for `1·0·1`).

**Re-run** `python depth_sides.py` (0.026 s):

```
{'100': 'S', '200': 'S', '101': 'S'} deepest: 2
… (12 tables) …
worst over all tables: 4
```

This is exactly the output quoted in `proof/crash-terminating.md` §7 ("runs in under 1
second; output 'worst over all tables: 4'") and in `proof/crash-terminating-review.md` B-2.

**Model vs. the report and the referee's check.** The abstraction is a sound
over-approximation, and I re-derived the matching:

* depth 0 may stay outside or enter at depth 1 at either end (`depth_sides.py:13`);
* depth 1 moves arbitrarily (0, 1 or 2 on the same side) (`depth_sides.py:14`);
* depth ≥ 2: the robot's closed neighbourhood lies in `I` and contains no robot but possibly
  the other correct one, so the view is one of the three; the table decides, with the
  "shallower" tie-break (`depth_sides.py:15-22`);
* visibility is modelled exactly: the other robot is seen iff it is on the same side at
  depth difference ≤ 1 (`same = (s == r and y >= 1)` plus the two cases), which for depths
  ≤ 4 and `|I| ≥ 9` coincides with reality (two robots at depths `x, y ≤ 4` on opposite sides
  are at distance `|I|+1−x−y ≥ 2`);
* the depth cap `K = 12` is never binding and the reported maximum 4 is a true maximum over
  the reachable set (the cap only merges states at depth ≥ 12, far above 4);
* the initial state `((0,0),(0,0))` is "both robots outside `I`", as Lemma D requires.

The referee's independent concrete-position model reproduces "deepest depth 4" on arcs of 9,
10, 11 and 13 nodes, so the abstraction and the claim agree.

**Issue.**

1. *(minor, in the report's wording)* The statement of Lemma D in `proof/crash-terminating.md`
   §5 says the "goes one step shallower" rule applies at "depth ≥ 1 in `I`", while the
   argument given right below it (and the code) only constrains depth ≥ 2 and lets a robot at
   depth 1 move arbitrarily. The code implements the argument, not the literal statement; the
   over-approximation is the safe direction and is what the referee verified, but the lemma
   should say "depth ≥ 2" or the argument should be moved into the statement.

---

## 10. `proof/trees-known-n-every-n.md` §8 — **NOT RUN (no code in the repository)**

The report's own words: "All checks were run in the session scratch directory (nothing was
written into the repository) … The code is reproduced in the appendix." The appendix
(`trees-known-n-every-n.md` lines 520-582) contains only the `Tree`/`Robot` skeleton, the
5-state robot of Theorem 5 and the two-corridor tree; the three checking scripts
(`check.py`, `corridor.py`) are **not** in the repository, so items 2-4 of §8 (the padding
lemma over 20,000 random instances, the completeness lemma over all `K ≤ 3` robots, and the
corridor trap over 300-4000 random robots per `K`) are not reproducible and I did not run
them.

The one claim that *is* reproducible from the appendix I did re-check, with a script of my
own: item 1, the 5-state robot of Theorem 5. With `λ = [0,0,1,0,0]`, the partly specified
`δ` of the appendix and every completion of the unspecified inputs by a non-final value (four
completions tested), the robot

* is *correct at size 3* — it halts having visited all three nodes on **both** port-labelled
  3-node trees, from **all three** start nodes (the report only claims leaf starts), and
* *never halts* on the 2-node tree, from either start node.

Both conclusions of the report are confirmed; the report's claim is even slightly stronger
than it states (it holds from the middle-node start as well).

---

## What I could not check

* I did not re-derive the mathematical claims themselves (Lemma 3, Theorem A, Lemma D);
  this is a review of the code and of its agreement with the reports and the papers.
* `proof/trees-known-n-every-n.md` §8 items 2-4 are not reproducible from the repository (see
  above); the underlying scripts were in a session scratch directory that is not part of the
  project.
* The long runs `unfold.py 40000 2` (66 s) and `unfold.py 60 6 counter` (98 s) exceeded the
  60 s guide by a few seconds; both completed and their output is reported above.
* `search/dispersion2/review/modelcheck.py` was run for `n ≤ 6` (all labellings) and `n = 7`
  (8 labellings), i.e. exactly the range the referee reports; `n ≥ 8` was not attempted.
