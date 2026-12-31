# Verification of `search/` (ring scripts) and `search/c/` — 01

Read-only review plus small runs of the Python files directly in `search/` and the C files in
`search/c/`. **No file in the repository was created, modified, moved or deleted except this
report**; all scratch output went to
`(temporary folder)`
(`emit_lean.py` was run from a copy of the script inside that directory, so its hard-coded
relative output path `../MobilityMatters/...` landed in the scratchpad and not in the repo).
No `git` command other than reads was used; the `http.server` on port 8770 was not touched.

Interpreter: `.venv/bin/python` (the project venv).
Budget: ≈ **4.8 core-minutes** in total, every individual run wrapped in
`perl -e 'alarm 60; exec @ARGV'` and finishing inside the cap.

> Note: an earlier version of this file existed when this run started (written 08:58 by another
> concurrent process). It has been overwritten by the findings below, which are entirely my own.

---

## Summary table

| file | purpose | report it supports | ran? | verdict |
|---|---|---|---|---|
| `search/ring3.py` | exhaustive SSYNC search: 3 oblivious robots, 1 colour, visibility 1, ring of *n* — does the adversary have a **fair** execution in which some node is visited only finitely often? | `proof/human-proof.md` §5 ("n = 5, 6: exhaustive search (`search/ring3.py`) shows that the theorem still holds"; "n = 4: some algorithms do explore perpetually"); `README.md` ("Rings of 5–9 nodes are covered by the exhaustive search `search/ring3.py` only; on 4 nodes some algorithms work") | yes (n = 4, 5, 6) | **OK** |
| `search/human.py` | the adversary of the proof by hand (`proof/human-proof.md`) written as code, checked against all 432 tables and every start | `proof/human-proof.md` (theorem + §2–§5); `Theorems/RingObliviousHand.lean` | yes (n = 7…10) | **OK** (1 minor robustness issue) |
| `search/crash.py` | full FSYNC crash-tolerant game (f = 1, k = 3, one colour): the adversary may crash one robot at any time and picks directions on symmetric views | `proof/crash-colours.md` §"Checks by computer" ("On every (algorithm, start) pair for 6 ≤ n ≤ 20, the adversary wins … On n = 5, 54 algorithms survive") | yes (n = 5…10) | **OK** |
| `search/crash_all.py` | all n ≥ 6: exhaustive for 6 ≤ n ≤ 29 (crash robot 0 at time 0) + a confined adversary at n = 30 | `proof/crash-colours.md` §"Checks by computer" ("Result: `ALL BEATEN`") | partially (its two components, via my own driver) | **OK** (whole script too slow for the budget) |
| `search/certs.py` | first version of the *line* certificate builder (writes `trees.pkl`) | superseded by `certs2.py`; nothing reads `trees.pkl` | no | **BUG** (latent, superseded; no effect on any published claim) |
| `search/certs2.py` | the certificate builder actually used (writes `trees2.pkl`: 95 start patterns → 430 leaves) | `README.md` §`Theorems/RingOblivious.lean`; `RingOblivious/Certs.lean` | yes (in two halves) | **OK** |
| `search/emit_lean.py` | write the certificate data as Lean (`RingOblivious/Certs.lean`) | `README.md` ("The 430 adversary certificates … made by `search/emit_lean.py`"); `RingOblivious/CertsOK.lean` | yes (regenerated + diff) | **OK** |
| `search/lum_sat.py` | SAT with lazy cycle cuts: c colours, f = 1, FSYNC, visibility 1 | the "f = 1 with two colours?" question of `proof/crash-colours.md` §"What is next" | yes (one instance) | **OK** |
| `search/fsync.py` | FSYNC analogue of `ring3.py`: which tables explore perpetually when every robot moves every round | the remark in `proof/human-proof.md` §5 ("Under FSYNC this freedom is lost, and indeed one colour suffices there") | yes (n = 5) | **OK** |
| `search/confine.py` | on the line ℤ: is there a fair (SSYNC) or a *sequential* execution keeping every robot within C of its start? | `proof/human-proof.md` §5 ("the computer search finds 34 (algorithm, start) pairs where the sequential scheduler cannot keep the robots within one step of their starts") | yes (C = 1, seq and ssync) | **OK** |
| `search/depth.py` | runs the depth adversary of the crash proof (crash at time 0, longest empty arc, symmetric view → one step shallower) and reports the deepest penetration | `proof/crash-colours.md` §"Checks by computer" ("The deepest any robot gets into the longest empty arc is 3") | yes (n = 20, 40) | **OK** (2 minor notes) |
| `search/depth_abstract.py` | abstract check of the proof's case analysis over the 12 tables on the three deep views | `proof/crash-colours.md` §"Checks by computer" ("The deepest reachable depth is 4 when p = A and 2 otherwise") | yes | **OK** |
| `search/hard.py` | development script: histogram of "hard" (gap, gap) patterns (no short cycle through the initial configuration) | none (not cited in any report) | yes | **OK** (no claim to check; import side effect) |
| `search/lasso.py` | development script: counts short cycles through the initial configuration | none (not cited in any report) | yes | **OK** (no claim to check; runs at import time) |
| `search/c/crash4.c` | exhaustive C search: FSYNC, visibility 1, one colour, k ≤ 4 robots, at most one crash; computes the states from which the adversary can avoid some node forever | `proof/crash-colours.md` §"Four robots are not enough either" (96 tables at n = 8; 54 at n = 5; 139 968 tables over 13 views; 39 840 explore crash-free; none survives one crash for k = 4 on n = 9, 11, 13) | yes (n = 8 k = 3; n = 5 k = 3; n = 9 k = 4 phase A) | **OK** (the k = 4 phase-B claim not re-run) |
| `search/c/lum3.c` | DFS over luminous tables (c ≤ 3), FSYNC, visibility 1, at most one crash; lazy pruning | `proof/crash-colours.md` §"What is next" ("On n = 8, 114 of the 288 starts are proved impossible; the rest stay open after 400 000 search nodes") | yes (n = 8, C = 2, 50 s) | **OK** statically; the quoted counts **NOT RE-VERIFIED** |

---

## 1. `search/emit_lean.py` → `MobilityMatters/Theorems/RingOblivious/Certs.lean` — **reproduced exactly**

The brief asked for this specifically.

```
$ cd …/tmp-verify/search          # copy of emit_lean.py + certs.py + certs2.py + ring3.py + trees2.pkl
$ .venv/bin/python emit_lean.py
written 39475 chars
$ diff …/tmp-verify/MobilityMatters/Theorems/RingOblivious/Certs.lean \
       MobilityMatters/Theorems/RingOblivious/Certs.lean
   (no output)   →   IDENTICAL   (48237 bytes each)
```

* The 430 leaves and 95 start patterns in the committed file match the README's claim ("The 430
  adversary certificates"): `grep -c '^\s*(⟨' Certs.lean` → 95, `grep -o '\.leaf' | wc -l` → 430.
* `trees2.pkl` is itself reproducible: recomputing all 95 trees with `certs2.build_greedy` gave
  **95/95 identical** trees (63 in 45.1 s, then the remaining 32 in 26.7 s; the whole
  `certs2.py` run needs ~70–90 s, so it was split to respect the 60 s per-run cap).
  So the chain `certs2.py → trees2.pkl → emit_lean.py → Certs.lean` is reproducible.
* The emitted format was checked against `RingOblivious/Check.lean` line by line:
  * `emit_lean.py:5` `DEC = {'S':0,'A':1,'B':2,'M':1}` matches the Lean's convention
    (`Check.lean:64` `PTable := Fin 7 → Option ℕ`, `Check.lean:72-76` `allowed`: `0` = stay,
    `1` = toward the emptier side — and for a symmetric view `1` allows `e = ±1`, which is
    exactly the meaning of 'M').
  * `emit_lean.py:15-20` emits `node2 v (stay) (move)` and `node3 v (stay) (A) (B)`, matching
    `Check.lean:140-145` (`lookup`) and the `VIEWS` order of `certs.py:4`
    `(1,0,0),(1,0,1),(1,0,2),(1,1,1),(2,0,0),(2,0,1),(3,0,0)` = the Lean's `viewOf`
    (`Check.lean:46-54`) — the same index for the same view ✓.
  * `emit_lean.py:9-14` emits `⟨sts, lbl, len(pre)⟩`: `len(sts) == len(lbl)` ✓, `sts.head = (0,0,0)` ✓,
    and `j = len(pre)` is exactly the index at which the loop closes
    (`Check.lean:100` `Cert.next`, `Check.lean:108-113` `certOK`). The Python lasso
    (`certs.py:40-67`) is the transient `pre` plus the cycle `cyc`, and `cyc` returns to its own
    first state, which is the state after `pre` ✓.
  * `certs2.patterns()` (`certs2.py:5-17`) is the same list, in the same order, as the Lean's
    `patterns` (`Check.lean:122-128`): the four families and `far = 100` agree ✓. The kernel-checked
    statement of that equality is `certs_patterns` in `RingOblivious/CertsOK.lean`.
* **Caveat:** I did **not** run `lake build`, so the kernel check of `certs_ok`
  (`decide +kernel`) was not re-executed by me; I only verified that the *data* is reproduced
  byte-for-byte and that it is the data the Lean checker consumes.

**Verdict: OK.**

## 2. `search/human.py` — is it the adversary of `proof/human-proof.md`? — **yes**

* **Run** (n = 7…10, all 432 tables × all n³ starts):
  ```
  n=7: failures 0, most nodes ever occupied 6, longest transient 4
  n=8: failures 0, most nodes ever occupied 6, longest transient 4
  n=9: failures 0, most nodes ever occupied 6, longest transient 4
  n=10: failures 0, most nodes ever occupied 6, longest transient 4
  ```
  This is exactly the theorem of `proof/human-proof.md:28-32` ("the robots occupy at most 6
  distinct nodes in total") and the README's description of `search/human.py`
  ("runs that adversary against every algorithm and start").
* **Model.** `human.py` uses `ring3.moves` (`ring3.py:17-28`): 'S' = stay, 'M' = move (both
  directions legal — the scheduler chooses), 'A' = toward the emptier neighbour, 'B' = toward the
  fuller neighbour. This is the decision table of `proof/human-proof.md` §2 (`s₁,t,d,τ ∈ {S,M}`,
  `p,q,u ∈ {S,A,B}`) ✓. The 7 views and 2⁴·3³ = 432 tables agree with the proof ✓.
* **The adversary itself was compared lemma by lemma with the proof *and* with the Lean
  formalisation** (`Theorems/RingObliviousHand.lean`), which encodes the same proof:
  | proof | `human.py` | Lean |
  |---|---|---|
  | Lemma 1 (I) | `human.py:70-73`: all robots step `e` then back | `trapped_iso` (365) |
  | Lemma 2 (P) | `human.py:74-92`; `p=A`: robot at *x* → *x−1* if *z ≠ x−2*, else robot at *x+1* → *x+2*; direction +1 / −1 chosen accordingly (`strategy.dir`) | `trapped_pair` (400), `Trapped.cons (T := {0}) … ![-1,0,0]` vs `(T := {1}) … ![0,1,0]`, `trapped_iso … 1` / `… (-1)` |
  | Lemma 3 (T2) | `human.py:93-101`: tower robot to *x−1* if *z = x+2*, else to *x+1* | `trapped_tower2` (451), `rnd ![-1,0,0]` / `rnd ![0,1,0]` |
  | Lemma 4 (T21) | `human.py:112-132`: `u=A` both tower robots to *x−e*; `q=A` third robot to *x+2e*; `u=S,q=B` third joins then each robot steps out and back; `u=B,q=S` each tower robot crosses and returns; `u=q=B` everybody every round | `trapped_tower21` (505): `rnd ![-e,-e,0]`, `rnd ![0,0,e]`, the 6-step cycle, `rnd ![e,0,0] … ![-e,0,0]`, `rnd ![e,e,-e]` |
  | Lemma 5 (L) | `human.py:102-108`: `p=A` the end robot away, `p=B` the end robot onto the middle, `p=S,t=M` the middle robot off | `six_line` (612): `rnd ![0,0,1]`, `rnd ![1,0,0]`, `rnd ![0,-1,0]` |
  | Lemma 6 (T3) | `human.py:109-111`: one robot out of the tower | `six_tower3` (642): `rnd ![0,0,1]` |
  The two ends of the "L" shape may be exchanged by `human.py`'s labelling (`shape()` returns
  `o[0], r, o[1]` in *robot-index* order, not ring order); the moves it then makes are the
  mirror-image ones and are still legal 'A'/'B' moves, and the node counts are symmetric, so
  nothing breaks. `human.py:135-149` (`legal`, `check`) re-verifies every round (the destination
  is in `moves(...)`), that the cycle returns to its first configuration, and that the cycle
  activates every robot — i.e. the fairness requirement of the proof ✓.
* **Minor issue (robustness).** The script has no guard for `n < 7`, where the proof does not
  hold. `python human.py 5 10` dies with an unhandled `RecursionError` (the `P` branch at
  `human.py:85` re-enters itself, because on a small ring the "shape I" test and `away()`
  no longer hold):
  ```
  File "search/human.py", line 85, in strategy
      strategy.dir = -1; return then(step(pos, {j}, {j: (y + 1) % n}))
  RecursionError: maximum recursion depth exceeded
  ```
  The main loop catches only `AssertionError, ValueError` (`human.py:159`), so the whole sweep
  aborts instead of reporting "not applicable for n < 7". Out of the proven range, so it does
  not affect any claim — but the script should refuse n < 7 explicitly.
* **Minor issue (fragile idiom).** `strategy.dir` is a function attribute used as a mutable
  global to pass the direction `e` from the P branch to the I branch (`human.py:71, 84-85`).
  It works because the value is consumed immediately by the I branch, but it is invisible to
  the reader and easy to break.

**Verdict: OK** (the adversary is faithful; two minor robustness/idiom notes).

## 3. `search/ring3.py` — exhaustive check — **numbers reproduce**

```
$ python ring3.py 4   →  4 432 surviving (alg,start): 128          (2.5 s)
$ python ring3.py 5   →  5 432 surviving (alg,start): 0            (7.6 s)
$ python ring3.py 6   →  6 432 surviving (alg,start): 0           (20.1 s)
```
* n = 4: 128 surviving pairs → confirms "on 4 nodes some algorithms work" ✓.
* n = 5, 6: 0 → confirms "`n = 5, 6`: exhaustive search shows that the theorem still holds" ✓.
* Model check (`ring3.py:44-70`): the state graph contains *labelled* triples, the starts are
  multisets — legitimate, since with one colour the game is invariant under relabelling ✓.
  The adversary's win condition is "some node is visited only finitely often": the code looks for
  a nontrivial SCC inside the states avoiding `x`; the path from the start into that SCC may pass
  through `x`, which is then visited finitely often ✓ — exactly the right condition.
* **Fairness** (`ring3.py:60-66`): `ok` is the set of robots that are activated on an internal
  edge of the component, together with the robots that are *disabled* (decision 'S') at a state of
  the component. This is sound: in a strongly connected component every internal edge lies on a
  closed walk, so repeating such a walk activates every robot in `ok` infinitely often, and a
  disabled robot can be activated in a no-op round. A single-state component is accepted only
  when all three robots are frozen (`nontrivial`, `ring3.py:64`) ✓.
* Symmetry assumptions: only the rotation symmetry is used (the starts are all multisets, no
  rotation quotienting in `ring3.py`); no chirality is assumed anywhere ✓; the view is the
  canonical `(own, min, max)` triple, so the two sides are indistinguishable and the scheduler
  chooses the direction on a symmetric view ✓ (`ring3.py:25`).

**Verdict: OK.**

## 4. `search/crash.py` and `search/crash_all.py` — **numbers reproduce**

```
$ python crash.py 5 5  →  n=5: (algorithm, start) pairs that survive every adversary: 324
$ python crash.py 6 6  →  n=6: … 0
$ python crash.py 7 10 →  n=7,8,9,10: … 0
$ (my driver, same code paths as crash_all.py)
n=6 … n=12: pairs not beaten by crashing robot 0 at time 0: 0      (8.1 s for the seven sizes)
n=30, confined to distance 3: pairs not beaten: 0 → ALL BEATEN     (10.7 s)
```
* The n = 5 figure decomposes as **324 = 54 algorithms × 6 starts**, i.e. exactly the report's
  "On n = 5, 54 algorithms survive" ✓ (checked with a small driver that counts distinct
  algorithm indices).
* `crash_all.py` as a whole (n = 6…29 exhaustive + the confined check) is far beyond the time
  budget, so I ran its two components separately; both reproduce the report's "Result:
  `ALL BEATEN`" on the sizes I could afford (6–12 and 30).
* Model check (`crash.py:12-19`): FSYNC — every robot moves in every round, so fairness is
  automatic and no activation-set bookkeeping is needed ✓; the crashed robot stays visible and is
  counted in the views (`ring3.moves` counts all three positions) ✓; at most one crash, at any
  round ✓; the adversary picks the direction on a symmetric view ✓. A node occupied by the
  crashed robot counts as visited forever: the code excludes such states from the
  "avoid `x`" subgraph (`crash.py:36` `x not in s[0]`, and `s[0]` contains the crashed robot's
  position) ✓ — exactly as the docstring claims.
* `crash_all.py:12-20` (`confined_win`) does **not** test node avoidance: it only looks for a
  nontrivial SCC inside the confinement region. That is sound *here* because of the argument in
  its own docstring (lines 4-7): with C = 3 the robots stay inside 3·(2C+1) = 21 < 30 nodes, so
  some node of the n = 30 ring is never visited. The check is therefore only valid for
  n > 21; the report says "n ≥ 24", which is conservative ✓. The claim "crashing robot 0 at
  time 0 is always enough" is exactly what `crash_all.py:28` computes ✓.

**Verdict: OK** (the parts I could run reproduce; the exhaustive sweep for 13 ≤ n ≤ 29 was not
re-run).

## 5. `search/depth.py` and `search/depth_abstract.py` — **numbers reproduce**

```
$ python depth.py 20  →  n = 20 : deepest penetration … (arcs of length >= 12): 3
$ python depth.py 40  →  n = 40 : deepest penetration … (arcs of length >= 12): 3
$ python depth_abstract.py
… '101': 'A' → deepest: 4 (four times) ; '101': 'S' or 'B' → deepest: 2 (eight times)
worst over all tables: 4
```
* Matches `proof/crash-colours.md`: "The deepest any robot gets into the longest empty arc is 3"
  ✓ and "The deepest reachable depth is 4 when p = A and 2 otherwise, matching the proof" ✓.
* Model check (`depth.py:8-38`): the crashed robot is one of the three robots and is included in
  the occupied set when the longest empty arc is computed (`occ = sorted(set(start))`) ✓; the
  longest arc is taken between consecutive occupied nodes cyclically ✓; on a symmetric view with
  decision "move" the robot is sent one step *shallower* (`toward_shallow`, `depth.py:19-22`) ✓;
  on an asymmetric view the move is forced by the table ✓ — exactly the rule of
  `proof/crash-colours.md` §"The adversary".
* **Minor note 1.** For a robot *outside* the arc the code uses a fixed rule ("away from I's
  near end", `depth.py:22`) which is not literally "one step shallower": it can move a robot of
  depth 0 into the arc (depth 1). This can only make the measured depth *larger*, so the
  conclusion "deepest = 3 ≤ 4" remains valid; the proof's rule is only needed at depth ≥ 2,
  where the code is exactly "one step shallower" ✓.
* **Minor note 2.** The report says "`depth.py` runs the adversary of the proof (… n = 40)", but
  the script's default is `n = 60` (`depth.py:40`); the number 40 is what the report quotes and
  what I reproduced. Harmless discrepancy between the report and the script default.
* `depth_abstract.py` correctly over-approximates the robots at depth ≤ 1 (any move) and models
  exactly the three views a robot at depth ≥ 2 can have (`1·0·0`, `1·0·1`, `2·0·0`) ✓; the depth
  is capped at K = 12 only to keep the state space finite ✓.

**Verdict: OK.**

## 6. `search/confine.py`, `search/fsync.py` — **numbers reproduce**

```
$ python confine.py 1 seq → C 1 seq algorithms x starts not confined: 34   distinct algs 34
$ python confine.py 1     → C 1 ssync algorithms x starts not confined: 0
$ python fsync.py 5       → 180 lines of (algorithm, surviving starts)
```
* `confine.py 1 seq` gives exactly the **34 (algorithm, start) pairs** quoted in
  `proof/human-proof.md` §5 ✓ ("Activating one robot at a time is not enough: the computer search
  finds 34 (algorithm, start) pairs where the sequential scheduler cannot keep the robots within
  one step of their starts").
* `confine.py 1` (SSYNC) gives 0, i.e. under SSYNC the adversary always keeps every robot within
  one step of its start — consistent with the certificate-based Lean theorem ✓.
* `fsync.py` confirms the remark in `proof/human-proof.md` §5 that **one colour suffices under
  FSYNC** (180 surviving (algorithm, start) lines at n = 5) ✓. Its model is FSYNC (all robots
  move each round, `fsync.py:8`) and the "node visited finitely often" test is the same
  SCC-avoiding-`x` test as in `ring3.py` ✓.

**Verdict: OK.**

## 7. `search/c/crash4.c` — **the quoted numbers reproduce; the C and the Python agree**

Compiled into the scratchpad (`cc -O2`), nothing written into the repo:

```
$ ./crash4 8 3     → n=8 k=3 views=7 tables=432 states=408
                      DONE: tables surviving crash-free 96, surviving one crash 0
$ ./crash4 5 3     → DONE: tables surviving crash-free 180, surviving one crash 54
$ ./crash4 9 4 A   → n=9 k=4 views=13 tables=139968 states=1980
                      DONE: tables surviving crash-free 39840
```
* "the same **96** tables that explore without crashes (n = 8)" ✓ reproduced.
* "the same **54** tables that survive a crash on the degenerate ring n = 5" ✓ reproduced — and
  this is a genuine cross-check with the *independent* Python implementation: `crash.py` finds
  exactly **54** distinct algorithms surviving at n = 5 (324 pairs) ✓.
* "**139 968** decision tables, over **13** views" ✓ reproduced (`views=13 tables=139968`);
  "**39 840** of them explore perpetually when nothing crashes" ✓ reproduced.
* The C view enumeration (`crash4.c:191-192`) gives 6 symmetric and 7 asymmetric views for K = 4
  → 2⁶·3⁷ = 139 968 ✓, and for K = 3 the 7 views and 432 tables agree with `ring3.py` ✓.
* Model check of the C code:
  * the crashed robot is included in the multiplicity counts (`cnt_at`, `crash4.c:75-80`) ✓ and a
    state in which the crashed robot stands on `x` is excluded from the "avoid `x`" set
    (`contains`, `crash4.c:132-136`) ✓, i.e. a crashed robot on `x` visits `x` forever ✓;
  * the crash may happen in any round, at most once (`crash4.c:97`, the `j = -1 … m-1` loop, and
    `hi = … st_c[s] == n` forbids a second crash) ✓;
  * `solve()` computes, for each `x`, the states with an infinite play avoiding `x` by sink
    pruning and then takes the backward closure (`crash4.c:139-185`) — the standard and correct
    computation of "the adversary can avoid some node forever from here" ✓;
  * phase A keeps only the crash-free states (`crash4.c:126`, `crash4.c:154`) ✓.
* **Not re-verified:** the phase-B claim "none of them survives one crash, from any start, on
  rings of n = 9, 11 and 13 nodes" for k = 4. Phase A alone on n = 9, k = 4 takes 9.7 s; phase B
  over 39 840 tables did not fit in the budget. The k = 4 phase-B statement therefore rests on the
  report, not on my run. (The same statement for k = 3 *is* verified: 0 of the 96 tables survive
  a crash at n = 8, matching `crash.py` at n = 8.)

**Verdict: OK** (everything I ran matches; one published claim left un-re-run).

## 8. `search/c/lum3.c` and `search/lum_sat.py` — **run, model checked, quoted counts not re-verified**

```
$ cc -O2 -o lum3 search/c/lum3.c                      (compiles cleanly)
$ ./lum3 8 2 400000        (50 s)  → 1 start "impossible", 3 starts at the 400 001-node limit
$ python lum_sat.py 5 1 start 1 2 0 0 0
    states 500, views 7, transitions 13500, vars 4267
    ((0,1,2),(0,0,0),3) ALGORITHM FOUND iterations 10 0.0s
```
* `lum3.c` behaves as the report describes (a lazy search that leaves most starts open); the
  specific figures "114 of the 288 starts are proved impossible" and "no algorithm has been
  found" would need ~35 min of CPU and were **not** re-verified.
* Model check of `lum3.c`: the view is `(own colour, own-node colour multiset, canonical sides)`,
  the canonical side is the one with the smaller colour multiset, the two sides are
  indistinguishable, and on a symmetric view the adversary picks the direction
  (`lum3.c:48-61`, `lum3.c:73-75`) ✓; a crash may happen before compute (colour kept, no move) or
  after compute (new colour, no move), at most one crash in total, and the crashed robot stays
  visible (`lum3.c:79-89`) ✓; the adversary's win condition is "an infinite play avoiding some
  node", computed by sink pruning over the expanded states (`lum3.c:117-135`) ✓ — the model of
  `proof/crash-colours.md` (OPODIS 2024, FSYNC, φ = 1, lights) ✓.
* `lum_sat.py` encodes the same model (the two files agree: same view, same canonicalisation,
  same crash options, `lum_sat.py:23-47` vs `lum3.c:48-102`) and checks a proposed table
  *exactly* with `find_cycle` on the concrete transition system (`lum_sat.py:129-172`), so
  "ALGORITHM FOUND" is a sound positive and UNSAT is a sound negative ✓. The lazy cut
  (`lum_sat.py:121-126`) blocks the (table, cycle) pair ✓.
* `lum_sat.py`'s over-approximate reachability is only used to *propose* tables; every proposal
  is re-checked exactly ✓.

**Verdict: OK** (statically sound; only a small instance was run).

## 9. `search/certs.py` — **BUG (latent, superseded)**

`certs.py:7-15` and `certs2.py:5-17` are supposed to produce the same set of start patterns
(the Lean's `patterns`, `Check.lean:122-128`), but they do not:

```python
# certs.py:11-12
for k3 in ks:
    if abs(k1+k3)>=4: P.add((0,k1,k1+k3)); P.add((0,k1-k3+0,k1) if False else (0,k1-k3,k1))
# certs2.py:11-14   (the version that is actually used)
for k2 in R:
    for k3 in R:
        if abs(k2-k3)>=4: P.append((0,k2-k3,k2))
```
The third family ("robot 1 far from robot 0, robot 2 near robot 0") is generated by `certs.py`
under the condition `|k1+k3| ≥ 4` instead of `|k2−k3| ≥ 4`. Measured:

```
certs.patterns()  size 83
certs2.patterns() size 95
only in certs2.py (12): (0,-6,-3) (0,-5,-3) (0,-5,-2) (0,-4,-3) (0,-4,-2) (0,-4,-1)
                        (0, 4,1) (0, 4,2) (0, 4,3) (0, 5,2) (0, 5,3) (0, 6,3)
```
Every pattern `certs.py` adds in that family is already covered by its first family (both
coordinates in [−3,3]), so `certs.py` loses 12 start classes and gains none.

* **Impact: none on the published results.** `certs.py:91` writes `search/trees.pkl`, and
  **nothing in the repository reads `trees.pkl`** (a grep for `trees.pkl` over `*.py`, `*.lean`,
  `*.md` returns only `certs.py:91` itself). The Lean certificates come from `trees2.pkl`
  (produced by `certs2.py`), and I verified that `trees2.pkl` is exactly what `certs2.py`
  recomputes and that `emit_lean.py` turns it into `Certs.lean` byte-for-byte.
* The file is nevertheless misleading: its tree would be missing 12 of the 95 start classes, and
  the dead expression `(... if False else ...)` at `certs.py:12` shows the line was patched by
  hand. It should either be fixed or deleted.

**Verdict: BUG (latent; the file is superseded and its output is unused).**

## 10. `search/hard.py`, `search/lasso.py` — **no published claim to check**

* `lasso.py` counts short cycles through the initial configuration on the line; `hard.py`
  histograms the (gap, gap) patterns for which no short cycle exists. Neither file is cited by
  any report; both run to completion (2.5 s and 4.0 s) and print their histograms.
* Note: `lasso.py:26-36` has no `if __name__ == '__main__'` guard, so importing it (as
  `hard.py:3` does) re-runs the whole computation and prints the counter before `hard.py`'s own
  output. Harmless, but it makes the two scripts' outputs confusingly interleaved.

**Verdict: OK.**

---

## Cross-checks that passed (the useful part of this review)

1. `emit_lean.py` output **= `RingOblivious/Certs.lean`**, byte for byte, and `trees2.pkl` **=
   `certs2.py`'s output** for all 95 patterns.
2. The **C** implementation (`crash4.c`) and the **Python** implementation (`crash.py`) agree on
   the only quantity where both can be compared directly: at n = 5 exactly **54** algorithms
   survive one crash.
3. `human.py`'s adversary agrees with `proof/human-proof.md` **and** with the independent Lean
   formalisation `Theorems/RingObliviousHand.lean`, lemma by lemma and move by move.
4. Every number quoted in the two reports that I could afford to recompute reproduced exactly:
   96 / 54 / 180 (crash4), 139 968 / 13 / 39 840 (crash4), 0 survivors at n = 6…10 (crash.py),
   54 algorithms at n = 5 (crash.py), "ALL BEATEN" (crash_all's two components), 3 (depth.py),
   4 and 2 (depth_abstract.py), 34 (confine.py), 128 / 0 / 0 (ring3.py at n = 4/5/6), ≤ 6 nodes
   and 0 failures (human.py at n = 7…10).

## Issues found, ranked

| severity | file:line | issue |
|---|---|---|
| BUG (latent, no impact) | `search/certs.py:12` | the third family of start patterns is generated under the wrong condition (`\|k1+k3\| ≥ 4` instead of `\|k2−k3\| ≥ 4`): 83 patterns instead of 95, 12 classes missing. `trees.pkl` is unused, so nothing published is affected. |
| MINOR | `search/human.py:63-133`, `main` at 151-164 | no guard for n < 7: `human.py 5 10` dies with an unhandled `RecursionError` (the main loop catches only `AssertionError, ValueError`). |
| MINOR | `search/human.py:71, 84-85` | `strategy.dir` is a function attribute used as a mutable global to pass the direction `e` to the I branch; correct but fragile. |
| MINOR | `search/depth.py:22` | for a robot outside the arc the "shallower" rule is a fixed heuristic that can move it to depth 1; this can only increase the measured depth, so the conclusion stands. |
| MINOR | `proof/crash-colours.md` vs `search/depth.py:40` | the report says the depth run used n = 40; the script's default is n = 60. Both give 3. |
| MINOR | `search/lasso.py:26-36` | no `__main__` guard: importing it (from `hard.py`) re-runs the whole computation and prints its output again. |
| NOTE | `search/crash_all.py:12-20` | `confined_win` does not itself test node avoidance; it is valid only because the confinement (≤ 21 nodes < 30) guarantees an unvisited node. The docstring states this; a reader could easily miss it. |
| NOTE | `search/crash_all.py` | the sweep for 13 ≤ n ≤ 29 and the report's "n ≥ 24" bound were not re-run by me (time). |
| NOTE | `search/c/lum3.c` | the quoted "114 of 288 starts impossible" was not re-verified (≈ 35 min of CPU). |
| NOTE | `search/emit_lean.py:32-33` | the output path is relative to the current directory, so the script must be run from `search/`; it writes into the repository without warning. |

## What I did not do

* I did **not** run `lake build` / `lake env lean`: the kernel check of the certificates
  (`certs_ok` and `certs_patterns` in `RingOblivious/CertsOK.lean`) was not re-executed. I
  verified only that the certificate *data* is reproduced exactly and that it is what the Lean
  checker consumes.
* I did **not** run the long exhaustive sweeps: `crash_all.py` for 13 ≤ n ≤ 29, `crash4.c`
  phase B for k = 4 (n = 9, 11, 13), `lum3.c` over all 288 starts of n = 8, `ring3.py` for
  n ≥ 7, and `certs2.py` as a single run (it needs ~70–90 s; I ran it in two halves instead).
* I did not modify, delete or move anything in the repository, and did not run any `git`
  write command.
