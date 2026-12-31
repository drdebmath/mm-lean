# F1 — Fidelity review of `MobilityMatters/Theorems/ExplorationKnownN.lean`

**Reviewer:** verification agent (read-only review + small runs).
**Date:** 21 October 2026.
**Scope:** the Lean file `MobilityMatters/Theorems/ExplorationKnownN.lean`, checked against

* (a) the human proof `proof/exploration-known-n.md` (Section 1 "Precise setting",
  Section 4.1 "Theorem 1" and its "Matching upper bound on cycles", Section 4.3
  "Corollary 3"), and
* (b) the cited originals in `../MobilityMatters/papers`
  (`Fraigniaud2005Automaton.pdf` = FIPPP, TCS 345 (2005); `Fraigniaud2006Reduced.pdf` =
  FIRT, LNCS 3895 (2006)), read with `pdftotext`.

**Bottom line: the Lean file is faithful to the report and to the papers' model. No bug
was found in it.**  Four minor issues are recorded below (three are cosmetic; one is a
documentation gap), plus one scope caveat that a reader of the Lean file alone could
misread.

Nothing was modified except this file. No git command other than `git status`/`git diff`
was run, no process was stopped, and no temporary file was written outside
`…/scratchpad/tmp-verify/`.

---

## 1. Summary table

| file | purpose | report it serves | ran? | verdict |
|---|---|---|---|---|
| `MobilityMatters/Theorems/ExplorationKnownN.lean` | formalises Theorem 1 (≥ n states for exploration with stop of the oriented n-cycle), the bits corollary, and the matching upper bound on cycles | `proof/exploration-known-n.md` §4.1 (Theorem 1, "Matching upper bound on cycles"), §4.3 (Corollary 3, first bullet only) | **yes** — `lake env lean` (exit 0, no output), `lake build` (success), `#eval` script | **OK** (4 minor issues, §4) |
| `proof/exploration-known-n.md` | the human proof that the Lean file mirrors | itself (§1 model, §4.1, §4.3) | **yes** — read in full | **OK** (1 minor issue: no referee report; 1 note: §4.4 script is not in the repo) |
| `papers/Fraigniaud2005Automaton.pdf` (FIPPP, TCS 2005) | the model of the robot (§2) and the trap results (Thm 2, Rem., Cor. 3) | report §2 table row 1, §3 | **yes** — `pdftotext`, §§2, 3 read | **OK** — every claim the report attributes to it was verified verbatim |
| `papers/Fraigniaud2006Reduced.pdf` (FIRT, LNCS 2006) | the model (§2.1), Lemma 1, and the Section 5 remark that the report quotes | report §2 table row 2, §3, §4.1 | **yes** — `pdftotext`, §§2, 5 read | **OK** — the quoted sentence is verbatim |
| `papers/Fraigniaud2006Reduced.sirocco2005.pdf` | the conference version of the same paper | report §3 (cites both) | **no** — not needed, the LNCS version was read | **NOT RUN** |
| `MobilityMatters.lean` | root module; must import the new file | — | **yes** — `git diff` | **OK** — `import MobilityMatters.Theorems.ExplorationKnownN` added (line 16) |
| `README.md` | documents the library and each `Theorems/*.lean` | — | **yes** — `grep` | **MINOR ISSUE** — the new file is not mentioned in the "Theorems" section nor in the Layout table (issue D4) |
| `site/build_examples.py` + regenerated `site/examples/*.html` | resolves project names for the site pages | — | **yes** — read + `grep` of generated pages | **MINOR ISSUE** — `PortGraph.Walk`/`PortGraph.Connected` now shadow Mathlib's `SimpleGraph.Walk`/`SimpleGraph.Connected` in the site (issue D3) |
| `…/scratchpad/tmp-verify/Check.lean` (mine) | `#eval`s the port map, the clockwise agent's run, and `Nat.clog 2 n` | — | **yes** | OK |
| `…/scratchpad/tmp-verify/brute_force_cycle.py` (mine) | independent brute-force check of the *content* of `theorem1` (no Lean involved) | — | **yes** | OK — 0 counterexamples |
| report §4.4 "computational sanity check" (20 000 random trap agents) | the report's own check of the Theorem 2 construction | report §4.4 | **no** — the script is "scratch only, not saved in the repository"; no such file exists in `search/` or `scripts/` | **NOT RUN** |

---

## 2. The model: Lean vs. report vs. papers

### 2.1 The agent

| feature | paper | report | Lean | faithful? |
|---|---|---|---|---|
| automaton | Moore, `R = (X, Y, S, δ, λ, s₀)`, `δ : S × X → S`, `λ : S → Y` (FIPPP §2, `fippp2005.txt:262-271`) | "one deterministic automaton `A = (S, s0, lambda, delta, H)` … Moore model" (report:44-48) | `MooreAgent` with `init`, `lambda : S → ℕ`, `delta : S → ℕ → ℕ → S`, `halt : S → Bool` (lean:146-155) | **yes** |
| input | "(i, d) ∈ X … the port through which it entered v and the degree d of v" (FIPPP §2) | "the agent reads the input (entry port, degree)" (report:46) | `A.delta c.2 q (G.deg w)` — `q` = entry port, `deg w` = degree of the node entered (lean:174) | **yes** |
| output | "s′ determines a local port number p = λ(s′), by which the robot leaves v" (FIPPP §2) | "the output `lambda(s)` is the exit port" (report:46) | `A.lambda c.2` is the port used to leave (lean:169-174) | **yes** |
| first move | "Initially the robot is at some node u in the initial state s₀. s₀ determines a local port number p = λ(s₀), by which the robot leaves u" (FIPPP §2) | (implicit) | `run 0 = (v₀, A.init)`, `step` uses `λ(A.init)` (lean:178-180, 169-174) | **yes** |
| halting | terminating exploration: "enters a stop state" (FIRT §5, `firt2006.txt:1209-1211`) | "It stops when it enters a state in H" (report:47) | `halt : S → Bool`; `IsHalt s := halt s = true`; `step` freezes in a halting state (lean:155, 158, 170) | **yes** |
| determinism, no randomness, no pebbles, no labels | FIPPP §2 | report §1 | `MooreAgent` has no coins, no pebbles, no labels | **yes** |
| memory | "K-state robot" | "Memory is `ceil(log2 K)` bits" (report:48) | `Fintype.card S`; `bits_lower_bound` turns it into `Nat.clog 2 n ≤ b` | **yes** (see §3.3) |

### 2.2 The graph

| feature | report | Lean | faithful? |
|---|---|---|---|
| ports `0..deg-1`, local, no consistency between the two ends of an edge | report:42-43 | `PortGraph.deg`, `PortGraph.port`, `exists_port` (lean:84-88) | **yes** |
| "the involution property": the port `p` at `v` leads to `(w,q)` and the port `q` at `w` leads back to `(v,p)` | report:43 (by implication; stated explicitly in the Lean header) | `PortGraph.inv` (lean:90) | **yes** |
| the oriented n-cycle: port 0 clockwise, port 1 counter-clockwise, "a node is entered by port 1 exactly when the agent left the previous node by port 0" | report:114-116 | `orientedCyclePort` (lean:329-330), `orientedCycle` (lean:375), `orientedCyclePort_inv` (lean:343) | **yes** — `#eval` confirms: on the 5-cycle, `port v 0 = some (v+1, 1)` and `port v 1 = some (v-1, 0)` |

### 2.3 The task

| feature | report | Lean | faithful? |
|---|---|---|---|
| "from any start node, the agent visits every node and then enters a halting state" | report:54-55 | `ExploresWithStop A G := ∀ v, ∃ h, halt (st v h) ∧ ∀ w, ∃ t ≤ h, pos v t = w` (lean:233-235) | **yes** — same quantifier order ("every start node"), same requirement that *all* nodes are visited *by* the halting time |
| "the agent stops when it enters a state in H" | report:47 | `MooreAgent.run_stable` (lean:191-204): once halting, it never moves again | **yes** |

---

## 3. Correspondence table: human proof step → Lean declaration

Report references are to `proof/exploration-known-n.md`; Lean references are line numbers in
`MobilityMatters/Theorems/ExplorationKnownN.lean`.

| # | human step (report) | Lean declaration | faithful? |
|---|---|---|---|
| 1 | §1, l.42-43: connected, undirected, anonymous, port-labelled; ports `1..deg` or `0..deg-1`; no consistency between the ends of an edge | `PortGraph` (82-90) | **yes** (see D1 for the one addition: the Lean allows an exit port that does not exist) |
| 2 | §1, l.44-48: `A = (S, s0, lambda, delta, H)`, Moore, input (entry port, degree), halts in `H` | `MooreAgent` (146-155), `MooreAgent.IsHalt` (158), `MooreAgent.step` (169-174), `MooreAgent.run` (178-180) | **yes** |
| 3 | §4.1, l.114-116: the port labelling of `C_n` (port 0 clockwise, port 1 counter-clockwise, entry port `1 - p`) | `orientedCyclePort` (329), `orientedCycle` (375), `orientedCycle_port_exists` (411-413) | **yes** — `orientedCycle_port_exists` states exactly "the far end is entered by `1 - p`, and has degree 2" |
| 4 | §4.1, l.118-119: `s_{k+1} = delta(s_k, (1 - lambda(s_k), 2))` | `cycleNext` (439), `cycleStates` (443), `cycleStates_zero/succ/add` (447-461) | **yes** |
| 5 | §4.1, l.119-120: "Because the input after a move depends only on the port just used, this state sequence is the same for every start node and every n" | `hstates` inside `theorem1` (520-546), using `orientedCycle_port_exists` | **yes**, with one harmless narrowing: the Lean proves it only for the start node `v₀ = 0` (507), which is all the counting argument needs (the report's claim is stronger but not needed) |
| 6 | §4.1, l.120-121: "Let `h` be the first time with `s_h ∈ H`" | `hexv0` (508), `Nat.find`/`hspec`/`hmin'` (513-517) | **yes** — the Lean takes the *first* halting time, which is what the report's counting needs |
| 7 | (implicit in the report) a non-halting agent keeps moving | `hmove` (481-505), from `MooreAgent.run_stuck` (208) and `MooreAgent.run_stable` (191) | **yes** — see D2: this is where the Lean discharges its extra generality (an agent whose exit port does not exist is stuck) |
| 8 | §4.1, l.123-124: "If `s_i = s_j` for some `i < j ≤ h`, the sequence is periodic from `i` on and reaches no halting state, so `h` is infinite and A never stops" | `hdistinct` (548-564) with `cycleStates_iterate` (464-468) | **yes** — the Lean proves the exact contrapositive: the halting state at time `h` is then also reached at time `h - (j-i) < h`, contradicting the minimality of `h` (556-564) |
| 9 | §4.1, l.125: "Otherwise `s_0, …, s_h` are distinct, so `h ≤ K - 1`" | `hinj` (565-571), `hcard : h + 1 ≤ Fintype.card S` (572-575) | **yes** |
| 10 | §4.1, l.125-126: "the agent has made `h` moves and visited at most `h + 1 ≤ K` distinct nodes" | `P` = image of the positions at times `0..h` (582), `hmem` (583-595), `hcardP : P.card ≤ h + 1` (596-599) | **yes** — and the Lean is slightly more careful than the report: it bounds the number of *distinct positions* (a `Finset` image), not the number of steps |
| 11 | §4.1, l.128: "Since A must visit all n nodes before halting, `n ≤ K`" | the final `omega` (600-603) | **yes** |
| 12 | §4.1, l.112 + §4.3, l.220: "So it needs at least `ceil(log2 n)` bits" | `bits_lower_bound` (609-614) | **yes** — `Nat.clog 2 n` is `ceil(log2 n)`; verified by `#eval`: `clog 2 1 = 0, clog 2 2 = 1, clog 2 3 = 2, clog 2 4 = 2, clog 2 8 = 3, clog 2 9 = 4, clog 2 16 = 4, clog 2 17 = 5` |
| 13 | §4.1, l.139-141 (matching upper bound): "Leave by the port other than the entry port and count to `n - 1`" | `clockwiseAgent` (687-697), `clockwiseAgent_run` (701-738), `orientedCycle_explored` (743-768) | **yes** — see §3.2 |
| 14 | §4.1, l.130-137 ("model variants: Mealy agents, waiting, seeing the degree before the first move") | not formalised | **yes** (declared out of scope; the report itself says "constant factors only") |
| 15 | §4.2 (Theorem 2, traps) and §4.3 bullet 2 (perpetual, known n) | not formalised | **yes** (declared in the file header, lean:51-63) — see D5 |

### 3.1 The statement of Theorem 1

* Report (l.109-112): "Let `n ≥ 3`. Let `A` be a deterministic `K`-state agent (Moore
  model, with halting states) that explores with stop the oriented `n`-cycle `C_n`. Then
  `K ≥ n`."
* Lean (lean:478-479), as printed by `#check`:

  ```
  @theorem1 : ∀ {n : ℕ}, 3 ≤ n → ∀ {S : Type} [inst : Fintype S] (A : MooreAgent S),
    ExploresWithStop A (orientedCycle n) → n ≤ Fintype.card S
  ```

Same hypotheses, same conclusion, no weakening and no vacuity: the hypothesis is
satisfiable, because `orientedCycle_explored` (lean:743) exhibits an agent that does
explore the oriented `n`-cycle with stop. The statement is *exactly* the report's
Theorem 1, including the `n ≥ 3`.

### 3.2 The matching upper bound

The report (l.139-141) says: "Leave by the port other than the entry port and count to
`n - 1`, which takes `ceil(log2 n) + O(1)` bits."

On the report's port labelling, entering by port 1 means you arrived clockwise, and
leaving by the other port (0) means you continue clockwise; symmetrically for port 0.
So the report's algorithm walks the cycle in one direction and needs `n - 1` moves to
visit all `n` nodes. The Lean agent (`clockwiseAgent`, lean:687) realises exactly this:
`lambda ≡ 0` (always leave by port 0, i.e. always clockwise — which is "the port other
than the entry port" whenever the agent moves clockwise), `delta` increments a counter
when the input is `(1, 2)` (entered by port 1 in a degree-2 node), and it halts at state
`n - 1`.

`#eval` of the actual Lean run confirms the report's numbers:

```
run on the oriented 5-cycle from node 0:  [(0,0,0), (1,1,1), (2,2,2), (3,3,3), (4,4,4), (5,4,4)]
run on the oriented 7-cycle from node 3:  [(0,3,0), (1,4,1), (2,5,2), (3,6,3), (4,0,4),
                                          (5,1,5), (6,2,6), (7,2,6)]
```

i.e. the agent is at the `t`-th successor of the start with state `t`, halts at
`t = n - 1` (state `n - 1`) and then stays put (the last entry repeats). It visits all
`n` nodes before halting. The Lean agent has exactly `n` states (`Fin n`), i.e.
`ceil(log2 n)` bits — the report's `+ O(1)` is not needed for cycles; the Lean version is
a hair stronger, not weaker.

### 3.3 The bits corollary

`bits_lower_bound` (lean:609-614): if `Fintype.card S ≤ 2^b` and the agent explores the
oriented `n`-cycle with stop, then `Nat.clog 2 n ≤ b`. This is the report's
"at least `ceil(log2 n)` bits of memory" (report:19-20, 112, 220) with the usual
encoding of "the agent has at most `b` bits of memory" as "the state set has at most
`2^b` elements". `Nat.clog_le_iff_le_pow` is used in the right direction
(`n ≤ 2^b ↔ Nat.clog 2 n ≤ b`), verified by `#eval` on the clog values above.

---

## 4. Issues

### D1 — MINOR ISSUE (model): the Lean agent may choose an exit port that does not exist

* Where: `MobilityMatters/Theorems/ExplorationKnownN.lean:166-174` (`MooreAgent.step`,
  the `| none => c` branch).
* What: in the papers the ports of a node are `1..d` (FIPPP §2, `fippp2005.txt:247-250`;
  FIRT §2.1, `firt2006.txt:258-266`) and the robot leaves by "a local port number
  `p = λ(s)`"; the papers tacitly assume the robot only picks a port that exists. The
  Lean model instead allows `λ(s) ≥ deg v`, in which case the agent is frozen for ever
  (`MooreAgent.run_stuck`, lean:208-223).
* Consequence: **none for the theorem** — the Lean class of agents is *larger*, so
  `theorem1` holds for a superset of the paper's agents and therefore implies the
  report's Theorem 1; the extra generality is discharged inside the proof by `hmove`
  (lean:481-505), which shows that a non-halting agent can never be stuck (a stuck agent
  would never halt, contradicting `ExploresWithStop`). The file says so at lean:166-168.
* Verdict: not a bug; a deliberate totality choice, correctly handled. Recorded because
  it is a difference from the papers' model.

### D2 — MINOR ISSUE (cosmetic): the hypothesis `3 ≤ n` of `theorem1` is never used

* Evidence: `awk 'NR>=478 && NR<=604' … | grep -n "hn"` returns only `hnh` (a different
  identifier, the "not halting" hypothesis) — the hypothesis `hn` does not appear in the
  proof body.
* Meaning: the counting argument needs nothing about `n`; the bound in fact holds for
  every `n` (the statement is restricted to `n ≥ 3` only to match the report's
  Theorem 1 verbatim). No weakening of the statement, but the hypothesis is decorative.

### D3 — MINOR ISSUE (cosmetic, outside the Lean file): `PortGraph.Walk` and `PortGraph.Connected` shadow Mathlib in the generated site

* Where: `MobilityMatters/Theorems/ExplorationKnownN.lean:119` (`PortGraph.Walk`) and
  `:125` (`PortGraph.Connected`); effect in `site/build_examples.py:276-296`
  (`project_refs`, which resolves a name by its last component in a project-wide index).
* Evidence: the regenerated pages now say, e.g. in
  `site/examples/mobile-agents-on-graphs--topology--ring.html`,
  "`G.Connected` is defined in the project (`Theorems.ExplorationKnownN.PortGraph.Connected`,
  `Lean/MobilityMatters/Theorems/ExplorationKnownN.lean`, line 125)", and
  `site/examples/exploration-recolourable--network--cactus.html` likewise for `G.Walk`
  — where the page should be talking about Mathlib's `SimpleGraph.Connected` /
  `SimpleGraph.Walk`. Before this file existed no project file defined a top-level
  `Walk`/`Connected`, so the name index had no hit and the pages used the generic
  gloss.
* Also dead code inside the Lean file: `PortGraph.neighbour` (95), `neighbour_eq` (99),
  `PortGraph.Walk` (119), `PortGraph.Connected` (125), `PortGraph.NoLoop` (128),
  `PortGraph.Simple` (132) and `orientedCycle_noLoop` (388) are each mentioned only at
  their own definition and are used by no theorem.
* Verdict: cosmetic; the site text for Mathlib's `Walk`/`Connected` should be restored
  (e.g. by renaming to `PortWalk`/`PortConnected`, or by teaching the site builder to
  prefer Mathlib).

### D4 — MINOR ISSUE (documentation): the new file is not in `README.md`

* `README.md` lists the five `Theorems/*.lean` files in "## Theorems" (l.61-113) and in
  the Layout table (l.217-221); `MobilityMatters/Theorems/ExplorationKnownN.lean` is in
  neither, although it is imported by `MobilityMatters.lean:16`, it builds, and it has a
  generated page `site/lean-ExplorationKnownN.html` (produced automatically by
  `site/build_lean.py`, which globs `MobilityMatters/Theorems/*.lean`).
* `AGENTS.md:217-220` likewise still says that only two of the results are proved in Lean.

### D5 — MINOR ISSUE (scope caveat, stated in the file): only the "stop" half of the report's answer is formalised

* The report's headline verdict (report:7) is "**Θ(log n) bits, and in fact at least
  n states**", which rests on two facts (report:15-31):
  1. *stopping alone forces the agent to count* (Theorem 1) — **formalised**;
  2. *traps work at every fixed size n*, i.e. even for the weaker task of **perpetual**
     exploration, knowing `n` does not help (Theorem 2 / Corollary 3) — **not
     formalised**.
* The Lean file declares this honestly (lean:51-63: "The report's Theorem 2 (traps
  padded to exactly `n` nodes) is **not** formalised … the formalisation below leaves
  that open").
* Consequence: a reader of the Lean file alone could think the survey question is
  closed; it is not — the perpetual half is untouched. The formalised statement is the
  stronger one *for that particular task* (stop), so nothing is wrong; the caveat is
  only about scope.

### D6 — OBSERVATION (process): the human proof has no referee report

`ls proof/ | grep review` lists 12 referee reports, but there is **no**
`proof/exploration-known-n-review.md`, although `AGENTS.md:202` claims that every problem
has one. The human proof that this Lean file mirrors is the only unreviewed report of
the eight problems, so its statements have had no second pair of eyes.

### D7 — OBSERVATION (report, not the Lean file): the report's §4.4 check is not in the repository

Report:227-240 says "A Python script (scratch only, not saved in the repository) ran
20 000 random agents …". No such file exists under `search/` or `scripts/`, so the
Theorem 2 construction cannot be re-run from the repository. I did not re-run it (out of
scope; the construction is not in the repo). **NOT RUN.**

---

## 5. What I ran, and what it showed

1. **Compilation.**
   `lake env lean MobilityMatters/Theorems/ExplorationKnownN.lean` → exit 0, no output
   (no errors, no warnings). `lake build MobilityMatters.Theorems.ExplorationKnownN` →
   "Build completed successfully". The only messages are five *module-system style
   warnings* (`grep -c "module system"` = 5): the file imports `Mathlib.Data.*` modules directly,
   whereas every other file under `MobilityMatters/Theorems/` imports only project
   modules. Style only; the build succeeds. `grep -n "sorry\|admit\|axiom"` on the file:
   **no hits** — the file has no `sorry`.

2. **`#eval` of the model** (`…/tmp-verify/Check.lean`, run with `lake env lean`):
   * the port map of the oriented 5-cycle:
     `[(0, some (1,1), some (4,0)), (1, some (2,1), some (0,0)), (2, some (3,1), some (1,0)),
     (3, some (4,1), some (2,0)), (4, some (0,1), some (3,0))]`
     — port 0 → successor with entry port 1, port 1 → predecessor with entry port 0, as in
     the report;
   * degrees all 2;
   * the clockwise agent's run on the 5- and 7-cycles (quoted in §3.2);
   * `Nat.clog 2 n` for `n = 1..17` (quoted in step 12 above);
   * `#check @theorem1 / @bits_lower_bound / @orientedCycle_explored / @ExploresWithStop`
     — the printed types are exactly the ones analysed above.

3. **Independent brute-force check of the theorem's content**
   (`…/tmp-verify/brute_force_cycle.py`, plain Python, no Lean): enumerate *all* Moore
   agents with `K ≤ 3` states (λ restricted to `0`, `1`, or "≥ 2" = stuck, exactly the
   Lean semantics) and test, for each `n ∈ {3,…,8}`, whether any of them explores the
   oriented `n`-cycle with stop from every start node.

   ```
   K=1: 6 agents;        #exploring-with-stop by n: {3:0, 4:0, 5:0, 6:0, 7:0, 8:0}
   K=2: 1152 agents;     #exploring-with-stop by n: {3:0, 4:0, 5:0, 6:0, 7:0, 8:0}
   K=3: 472392 agents;   #exploring-with-stop by n: {3:2916, 4:0, 5:0, 6:0, 7:0, 8:0}
   counterexamples with K < n: 0
   ```

   This confirms (i) that the statement of `theorem1` is true and non-vacuous in the
   finite cases checked, (ii) that the bound is tight (2916 three-state agents explore
   the 3-cycle with stop, so `K = n` is achievable), and (iii) that the Lean
   `clockwiseAgent` semantics I re-implemented in Python behave exactly as the Lean
   `#eval` shows (halts at `h = n - 1` after visiting `n` distinct nodes, for
   `n = 3…8`).

4. **Paper reading** (`pdftotext`, `…/tmp-verify/fippp2005.txt`, `…/tmp-verify/firt2006.txt`):
   * FIPPP §2 "Terminology and model" (`fippp2005.txt:245-271`) — the Moore model quoted
     in §2.1 above; ports labelled `1..d`; "the pair (i, d) ∈ X is an input symbol that
     causes the transition from state s to state s′ = δ(s, (i, d))".
   * FIPPP Theorem 2 (`fippp2005.txt:340-342`): "For every K-state robot and every
     d ≥ 3, there exists a planar graph of maximum degree d with at most K + 1 nodes that
     the robot cannot explore." — exactly the report's citation (report:67, 82).
   * FIPPP Remark after Thm 2 (`fippp2005.txt:612-614`): simple graph with at most
     `K + d + 2` nodes — matches report:67.
   * FIPPP Corollary 3 (`fippp2005.txt:618-619`): "A robot that explores all n-node
     planar graphs requires at least ⌈log n⌉ memory bits." — matches report:67, 82.
   * FIRT §2.1 (`firt2006.txt:255-277`) — the port-labelled model: "The labels of the
     edges incident to a node v are arbitrary and pairwise distinct in the set
     {0,…,deg(v)-1} … an edge may have different port numbers in its two endpoints."
   * FIRT Lemma 1 (`firt2006.txt:457-459`): "Consider a robot A with path and cycle words
     W0; W traversing a graph G. Let x be a node reached by A after at least |W0| steps,
     and assume A is in state s when it is in x. Then A will eventually be back in
     (x; s)." — this is the Lemma 1 the report refers to (report:21-23).
   * FIRT §5, opening (`firt2006.txt:1176-1185`): "In this section, we consider the
     terminating exploration problem … A robot cannot solve this task in graphs with more
     nodes than its number of states, by Lemma 1." — the report's quotation (report:21-23)
     is **verbatim and in the right place** (start of Section 5).
   * FIRT Theorem 1 (`firt2006.txt:845-846`): trap of at most `|S| + 2` nodes — matches
     report:68, 83. FIRT Theorem 5 (`firt2006.txt:1213-1215`) and Corollary 5
     (`firt2006.txt:1349-1350`) — matches report:68, 83.
   * Nuance worth recording (not a discrepancy): FIRT's Lemma 1 is stated in the
     *homogeneous* model, in which the robot's transition does not read the input at all
     (`f : S → S × Σ`, `firt2006.txt:329-335`). The counting argument in the *general*
     Moore model needs the extra observation that on the oriented cycle the input after
     a move depends only on the exit port — which is precisely what the report proves in
     §4.1 and what the Lean file formalises as `cycleNext` (lean:439). So the Lean file
     proves the general-model version, which is stronger than the remark in FIRT, and it
     is the right thing to do.

5. **Survey cross-check** (`../MobilityMatters/data/problems/exploration.json`):
   the `known-n` variant's open question is verbatim "Is Ω(log n) bits necessary when n is
   known? The trap arguments [Fraigniaud2005Automaton] are stated for agents that know
   nothing." and the recorded lower bound is `ω((log n)^{1-ε})` (Corollary 25 of
   [Disser2019Pebbles]) — exactly as the report states (report:3-10). The report's
   recommendation (report:265-270) is therefore well founded.

---

## 6. Verdict

* **`MobilityMatters/Theorems/ExplorationKnownN.lean` — OK.** It compiles (`lake env lean`
  exit 0; `lake build` successful; no `sorry`), it is faithful to the report's Section 1
  model and to the papers' model, every Lean lemma corresponds to a step of the human
  proof (table in §3), and the three statements are exactly the report's Theorem 1, the
  bits corollary and the matching upper bound, with no weakened or vacuous hypothesis.
  The theorem's content was independently confirmed by brute force on the finite cases
  `K ≤ 3`, `n ≤ 8` (0 counterexamples) and by `#eval` of the model's concrete values.
* **Minor issues to fix (none affects the mathematics):** D2 (unused hypothesis `3 ≤ n`),
  D3 (site name shadowing by `PortGraph.Walk`/`PortGraph.Connected`, plus dead code in
  the file), D4 (`README.md` does not mention the file), and the module-system import
  warnings.
* **Scope caveat to keep visible (D5):** the Lean file formalises the *stop* half of the
  report's answer only; the *perpetual* half (Theorem 2 / Corollary 3) is not
  formalised, and the file says so.
* **Process note (D6):** `proof/exploration-known-n.md` is the only report of the eight
  problems without a referee report.
* **Confidence:** high for the model and the correspondence (both the report and the
  papers were read in the relevant sections, and the claims of the report that I could
  check against the PDFs were all confirmed verbatim). Lower for the *unformalised* half
  of the report (Theorem 2, its padding lemma and its §4.4 computation), which I could
  only read, not check; no code for it exists in the repository.

**Not accessed:** `Fraigniaud2006Reduced.sirocco2005.pdf` (the conference version of the
journal paper already read), the full proofs of FIRT Theorem 5 (sketched only in the
paper, as the report itself notes at report:101), Rollik 1980, Cook–Rackoff 1980 and the
full text of the Gasieniec–Radzik survey — all of which the report also lists as not
accessed.
