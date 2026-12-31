# Verification of `search/torus/` and `search/torus-two-colours-*/` — 02

Read-only review plus small runs. **No file in the repository was created, modified, moved or
deleted except this report**; every scratch file went to
`(temporary folder)`.
The two C programs were compiled into that directory only
(`cc -O2 -o …/tmp-verify/v02/tsearch tsearch.c`, same for `indep.c`); nothing was compiled into
the repository. No `git` command other than reads was used; the `http.server` on port 8770 was
not touched.

Interpreter: `.venv/bin/python` (the project venv).
Budget used: **≈ 1.5 core-minutes** in total; every individual run was wrapped in
`perl -e 'alarm 60; exec @ARGV'` and finished inside the cap (the two longest runs took 21 s).

Reports in scope: `proof/torus-two-colours.md` (the search and the 3-colour sanity check) and
`proof/torus-two-colours-{cluster,colours,branches,final,samepair,cycle}.md` (each cites its
check script).

---

## Summary table

| file | purpose | report it supports | ran? | verdict |
|---|---|---|---|---|
| `search/torus/search.py` | Python engine: lazy exhaustive synthesis of 3-robot, *c*-colour, φ=1, FSYNC, no-chirality (self-inconsistent) perpetual torus exploration; WLOG D4-equivariant rule tables | `proof/torus-two-colours.md` §3 (method), §6.3–6.5 | yes | **OK** (one completeness caveat, §3.1) |
| `search/torus/tsearch.c` | the C re-implementation of the same engine (the one used for Theorem N) | §6.3, §6.4 (Theorem B, Theorem N), §6.5 | yes (compiled; 6 sweeps, 3 preset verifications) | **OK** |
| `search/torus/indep.c` | an independent second engine (literal frame simulation, different final test) | §6.3 ("Independent re-implementation"), §6.5 (cross-check table) | yes (compiled; four single configurations + the recorded logs) | **OK** |
| `search/torus/gen_pair.py` | lists initial configurations with an adjacent pair (or all) up to the torus symmetries and colour permutations | §6.3, Theorem N (28 306 configurations) | yes (6×6, 9×9) | **OK** |
| `search/torus/gen_box.py` | prints the 3×3-box initial shapes | §3 ("Up to translation, D4 and colour swap there are 33 classes") | yes | **MINOR ISSUE** (docstring) |
| `search/torus/run.py`, `run2.py`, `run3.py`, `run_sanity3.py`, `run_pairs.py` | drivers: per-shape / per-torus searches, cross-checks | §3, §6 | partly (`run_pairs.py` logic re-implemented) | **OK** (one dead line in `run2.py`) |
| `search/torus/verify.py`, `verify2.py` | check a complete rule table on a range of tori (Python engine) | §6.5 (`algB_verify_py_4_16.txt`) | yes (`verify2.py`) | **OK** |
| `search/torus/a2check.py` | Darwich et al.'s A2 (3 colours) encoded in the Python engine, checked on 4 ≤ C,R ≤ 12 | §6.4 ("The Python engine agrees for 4 <= C, R <= 12 (`a2check.py`)") | yes | **OK** (0 failures) |
| `search/torus/table.py`, `trace.py`, `usedrules.py`, `pictures.py`, `xcheck.py`, `rules2preset.py` | utilities: log tables, execution trace, used rules, pictures, C↔Python cross-check, rule-table → preset | §6.4 (the trace of Algorithm B), §6.5 (`xcheck.py`) | yes (all six) | **OK** |
| `search/torus/cverify.sh`, `cverify_any.sh`, `cmp_indep.sh`, `indep_classes.sh`, `run_all.sh`, `runjob.sh`, `chain3.sh`, `sweep.sh` | shell drivers for the sweeps and the two-engine comparison | §6.3–6.5 | `cmp_indep.sh` and the `cverify.sh` logic run (with a copy of the script, to use my own binary) | **OK** |
| `search/torus/a2_cverify_4_40.txt`, `algB_verify_4_40.txt`, `algB_verify_py_4_16.txt`, `sanity3_*.txt/.log`, `chiral_found.log`, `indep_*.log`, `py_pairs_*.log`, `sweep_big/`, `sweep_swap/`, `sweep_all/`, `sweep_chiral/`, `capped/` | the recordings the reports quote | §6.4, §6.5 | re-derived where cheap; the long ones checked statically | **OK** (every number I could re-derive matches) |
| `search/torus-two-colours-cluster/check_tables.py` + `out_6x6.txt`, `out_9x9.txt`, `out_12x12.txt` | recomputes the *type* of every configuration the adversary can produce in the hand tables of the cluster report | `proof/torus-two-colours-cluster.md` §9 | yes | **OK** (byte-identical to the recordings) |
| `search/torus-two-colours-cluster/compare_tables.py` | independent copy of the two hand tables, compared with the checker | cluster §9 ("0 mismatches over the 144 states") | yes | **OK** (144 states, 0 mismatches) |
| `search/torus-two-colours-cluster/check_report_tables.py` | parses the two tables *out of the report's markdown* and compares them with the checker | cluster §9 | yes | **OK** (0 mismatches) but the report says 87 rows, the script parses 88 |
| `search/torus-two-colours-colours/check_geometry.py` | re-does the positions/distances of the standard travelling pattern STP3 | `proof/torus-two-colours-colours.md` (the phase lengths *R*−4 and *C*−2) | yes | **OK** |
| `search/torus-two-colours-branches/check_branches.py` + `out_6x6.txt` | arithmetic checker of the hand traces and case analysis of the branches report | `proof/torus-two-colours-branches.md` §10 | yes | **OK** (byte-identical to the recording) |
| `search/torus-two-colours-final/check_final.py` | arithmetic checker of the two marches and of the eight colour readings | `proof/torus-two-colours-final.md` (its computer-check section) | yes | **OK** ("all checks passed") |
| `search/torus-two-colours-samepair/check_samepair.py` | arithmetic checker of the bad sets, the exceptional positions and the distant-lone-robot table | `proof/torus-two-colours-samepair.md` (its computer-check section, items A–F) | yes | **OK** (84 report lines, all OK, on the seven tori the report lists) |
| `search/torus-two-colours-cycle/check_cycle.py` | arithmetic checker of the skeleton of the same-coloured-pair cycle and of the cluster case analysis | `proof/torus-two-colours-cycle.md` (its computer-check section) | yes | **OK** (0.07 s) |

**Overall.** The two engines and the checkers are faithful to the model the reports state
(FSYNC, φ = 1 view = own node + 4 neighbours, no chirality = an independent D4 frame per robot
per round, exclusivity, 2 or 3 colours, "every node visited infinitely often"). Every recorded
output I could re-derive was reproduced **byte for byte**, including the negative results
(6×6: 42 classes, 0 solutions, 1 600 648 nodes) and the two-engine cross-check (0 disagreements
on 1 509 configurations). I found **no bug** in the code. There is one substantive modelling
caveat (§3.1: the WLOG reduction to equivariant tables covers the *direction* of the rule but
not its *colour* action) and six minor slips (§3.2–§3.7).

---

## 1. The model, checked against the code and against the paper

I read the paper's definitions (`Darwich2023Torus.pdf`, TCS 2023, §3, extracted with
`pdftotext` into the scratchpad) and compared them line by line with `search.py` and
`tsearch.c`:

| paper | code | verdict |
|---|---|---|
| "the local view acquired by a robot *r* in the Look phase is the result of an arbitrary indistinguishable transformation on *G_r*", *IT* = D4 without chirality, C4 with chirality (§3, l. 474–482) | `G = [(k, r) for r in (0,1) for k in range(4)]` (`search.py:23`), the same group in `tsearch.c:76`; the frame is re-drawn for every robot in every round (`options()`/`successors()` recompute the options from the current view at every round) | OK — self-inconsistent frames, independent per robot per round |
| "when a robot *r* computes a destination *d*, it is relative to its local view *f*(*G_r*) … the actual movement of the robot in the globally oriented view is *f*⁻¹(*d*)" (l. 483–486) | `tview(g,v)[x] = v[g⁻¹(x)]` and the executed direction `ginv(g,m)` (`search.py:40–45, 74–80`); the same in `tsearch.c:62–65, 107–119` | OK — I re-derived the algebra: the local direction *x* shows the global direction *g*⁻¹(*x*), so the executed global move is *f*⁻¹(*d*) exactly as the paper says |
| "the snapshot includes the state of the nodes (within distance Φ, including its current node)" (l. 453) | the view is `(own colour, state of E, N, W, S)` (`search.py:89–91`); the neighbours' states come from the *current* configuration, and the round is atomic (all robots move at once, `search.py:93–116`) | OK — FSYNC, φ = 1, own node + 4 neighbours |
| "We forbid any two robots to occupy the same node simultaneously"; "Algorithms verifying this property are said to be exclusive" (l. 447, 456–459) | a collision in *any* adversary choice kills the branch (`search.py:109–110`, `tsearch.c:199`); a swap is fatal unless `-swap`/`SWAP_OK=1` (`search.py:111–114`, `tsearch.c:200–202`) | OK |
| "Init is a mapping from any considered torus to a non-empty set of initial configurations in that torus" (l. 515–516) | `Search(tori, …)` takes one shape per torus and `tsearch -T` takes independent inits per torus; the sweeps use one shape per torus | OK |
| PTE (Def. 1): "in any execution … for any node (i,j) … there exists *t′* > *t* such that (i,j) is occupied in *C*_{t′}" | `check_explore` / `final_ok`: for every node *v*, the reachable state graph restricted to the states *not* occupying *v* must be acyclic | OK — I checked the equivalence: an infinite execution avoiding *v* would be an infinite path in a finite acyclic graph, impossible; and if every execution visits *v* at least once then, by applying the argument to every suffix, *v* is visited infinitely often |
| "T is the transition function Views → {Idle, Up, Left, Down, Right} × Cl" (l. 517) | the engine searches tables on the 18 canonical representatives with one action per representative (`search.py:48–71`, `tsearch.c:74–120`) | OK, see §3.1 for the WLOG |

The report's own model section (`proof/torus-two-colours.md` §1) matches all of this, including
the points I checked most carefully: "the local view is *f*(*G_r*)", "the computed move *d* is
executed as *f*⁻¹(*d*)", "the adversary can choose a different transformation at each round,
independently for each robot", "no two robots may ever share a node", and "Init maps each
torus to a non-empty set of initial configurations". The report's two derived numbers are also
right: **18** D4-orbits of views (`search.py` → `len(REPS) = 18`) and **7.0·10¹⁴** candidate
tables (`prod(len(CH[r])) = 704 482 010 726 400`).

---

## 2. What I ran, and what came out

### 2.1 The recorded outputs were reproduced exactly

| command (from `search/torus/`, using my binary in the scratchpad) | result |
|---|---|
| `cverify2.sh tsearch a2_rules.txt "0 0 1 0 1 1 0 2 2" 4 40 -c 3` (the logic of `cverify.sh`) | 37 rows, every entry `B` → **identical** to the recorded `a2_cverify_4_40.txt` (21 s). This is the report's "A2 passes the C engine … on all 1369 tori with 4 <= C, R <= 40" |
| `cverify2.sh tsearch algB.preset "0 0 1 0 1 2 0 2 2" 4 40` | **identical** to the recorded `algB_verify_4_40.txt` (21 s): the vertical line works exactly when 3 ∤ R and the horizontal one exactly when 3 ∤ C, as the report claims |
| `python3 verify2.py "[(0,0,1),(0,1,2),(0,2,2)]" "$(cat algB.txt)" 4 16` (Python engine) | **identical** to the recorded `algB_verify_py_4_16.txt` (5.2 s) |
| `cverify2.sh tsearch sanity3_partial_sol.preset "0 0 1 0 1 1 0 2 2" 4 24 -c 3` | **identical** to the recorded `sanity3_partial_verify_4_24.txt` (4.5 s): every torus with 4 ≤ C,R ≤ 24 except 4×4 |
| `cverify2.sh tsearch <sanity3_rev_sol.preset> "0 0 1 0 1 1 0 2 2" 4 24 -c 3` | **identical** to the recorded `sanity3_rev_verify_4_24.txt` (2.0 s): the 3-colour solution found by the blind 6×6 search explores 6×6 and the tori with a side of 6 and the other a multiple of 3 |
| `tsearch -cap 100000 -t 6 6 < inits_6x6.txt` (42 classes from `gen_pair.py 6 6`) | `# done inits=42 with_solution=0 total_nodes=1600648` — **identical** to the recorded `sweep_big/pair_6x6.log` (0.5 s) |
| `tsearch -cap 100000 -t 6 7 < inits_6x7.txt` (94 classes) | `inits=94 with_solution=11 total_nodes=1857744` — identical to `sweep_big/pair_6x7.log` except for the timing column (0.6 s) |
| `python3 xcheck.py pair_6x7.log 6,7` | `python check: ok 11 bad 0` — the Python engine accepts all 11 solutions of the C engine (0.1 s) |
| `python3 a2check.py` | 81 tori, `A2 failures: 0` (0.5 s) |
| `python3 pictures.py … 5 7 11` and `python3 trace.py … 5 7` | the pictures reproduce the report's illustrative trace of Algorithm B **exactly** at t = 0,1,2,5,6,7,9,10 (`proof/torus-two-colours.md` l. 226–236); `trace.py` reports `period 10 translation (0,4)`, which matches the hand proof's "the initial line translated by (0,−3)" and "at round C+R−2" with C = 5, R = 7 |
| `python3 usedrules.py … 5 7` | all 9 rules of Algorithm B are used (no `UNUSED`), consistent with the "minimised to 9 rules" claim |
| `gen_pair.py 6 6`, `gen_pair.py 9 9` | `classes 42`, `classes 89` — the report's "6x6 has 42 classes, 9x9 has 89" |

### 2.2 The negative results of Theorem N, re-derived from the recordings

Reading the recorded logs (static check, no re-run of the 45-torus sweep, which needs ≈ 2 CPU-h):

```
45 tori with 3 | C and 3 | R, 6 <= C <= R <= 30:
  sweep_big/pair_CxR.log  : 28 306 initial configurations, 0 with a solution,
                            413 with caphits > 0  (1 on 21x30, 112 on 24x27,
                            59 on 24x30, 241 on 27x30)
  capped/run_*.log        : exactly those 413 configurations, cap = 3 000 000,
                            all with caphits 0 and no solution
  sweep_swap/             : 19 of the 45 tori (5 687 configurations), all with
                            caphits 0 and no solution — exactly the 19 tori the
                            report lists in Theorem N
  sweep_big, the other 39 tori (4 <= C <= R <= 12, 3 ∤ C or 3 ∤ R): every one
                            has at least one solution
  sweep_all/ (every configuration, not only adjacent pairs):
                            6x6 140, 6x9 543, 9x9 592, 6x12 977, 9x12 2028,
                            12x12 1877 — each with and without swaps, all with
                            caphits 0 and no solution
```

Every number in the report's Theorem N and in §6.5 matches the recordings exactly, including
the "28 306 initial configurations" and the "413 re-runs" (1 + 112 + 59 + 121 + 120 = 413 in
`capped/`, the last two being the two halves of the 241 on 27×30).

### 2.3 The two-engine cross-check

`cmp_indep.sh` (run with `TMPDIR` pointing into the scratchpad) on the **recorded** logs
reproduces the report's §6.5 table exactly:

```
indep_6x6_classes.log      vs sweep_all/all_6x6.log      : 140 lines, 140 agree, 0 disagree, 0 SOL
indep_6x6swap_classes.log  vs sweep_all/all_6x6swap.log  : 140 lines, 140 agree, 0 disagree, 0 SOL
indep_6x7_classes.log      vs sweep_big/pair_6x7.log     :  94 lines,  94 agree, 0 disagree, 11 SOL
indep_6x9_classes.log      vs sweep_all/all_6x9.log      : 543 lines, 543 agree, 0 disagree, 0 SOL
indep_9x9_classes.log      vs sweep_all/all_9x9.log      : 592 lines, 592 agree, 0 disagree, 0 SOL
```

(140 + 140 + 94 + 543 + 592 = 1 509 = the report's "1 509 initial configurations".) I also ran
`indep.c` myself on four configurations of my own choice: on 6×6 it reports `none` for the
three I picked (tsearch: `sols 0` for all 42 classes) and on 6×7 it reports `SOL` for
`0 0 1 0 1 1 0 2 1` (tsearch: `sols 1` for that class) — the two engines agree. (The same
configuration with `--chiral` did not finish in 55 s, so the chiral `indep` run was not
reproduced.)

`indep_6x6chiral_classes.log` contains 42 lines of which 24 are `SOL`, which is the report's
"24 of the 42 adjacent-pair classes have a solution, 18 do not: with chirality two colours do
work".

The chiral sanity check of §3 also holds: the first algorithm in `chiral_found.log`, verified
by `tsearch -chiral -fixed` on every torus with 4 ≤ C,R ≤ 10, gives `B` everywhere (all 49
tori), which is the report's "These algorithms pass verification on every C x R torus with
4 <= C, R <= 10". (The later table `alg_line111_verify_4_40.txt` is a *different* chiral
algorithm and does fail on 4×4, 4×6, 6×6, 9×9, … — the report does not claim otherwise.)

### 2.4 The checkers of the six follow-up reports

| script | run | output |
|---|---|---|
| `torus-two-colours-cluster/check_tables.py 6 6 / 9 9 / 12 12` | 3 × 0.1 s | **byte-identical** to `out_6x6.txt`, `out_9x9.txt`, `out_12x12.txt` (`diff` empty) |
| `torus-two-colours-cluster/compare_tables.py` | 0.3 s | `S2: 64 states checked, 0 mismatches` / `B2: 80 states checked, 0 mismatches` / `TOTAL MISMATCHES: 0` — the report's "0 mismatches over the 144 states" |
| `torus-two-colours-cluster/check_report_tables.py` | 0.3 s | `parsed 88 table rows from the report`, `mismatches: 0`, `checker states: 144  report rows: 88` |
| `torus-two-colours-colours/check_geometry.py` | 0.1 s | on 7 tori the transverse length is always R−4 and the sweep length always C−2, the adjacency/lone-isolation statements hold — the numbers the colours report uses |
| `torus-two-colours-branches/check_branches.py` | 0.2 s | **byte-identical** to the recorded `out_6x6.txt` (261 lines) |
| `torus-two-colours-final/check_final.py` | 0.3 s | `all checks passed`; the eight colour readings give exactly the successors the final report tabulates (`canonical`, `arms-same`, `all-same` per (s,t,r)) |
| `torus-two-colours-samepair/check_samepair.py` | 1 s | 84 report lines, all `OK`, on the seven tori the report lists (6×6, 6×9, 9×9, 6×12, 12×12, 8×8, 7×9); the distant-lone-robot table on 6×9 gives 36/36 for exactly the eight readings of `(away\|perp\|Idle, away\|perp\|Idle)` other than `(Idle, Idle)` and 0/36 for the other eight — the split the report states |
| `torus-two-colours-cycle/check_cycle.py` | 0.07 s | the skeleton of the cycle, the six exceptional positions and the case analysis of §4 reproduce; the script's own running time matches the report's "0.05 s of CPU on one core" |

---

## 3. Issues found

### 3.1 MODEL (not a code bug) — the WLOG reduction to equivariant tables covers the direction but not the colour

**Where.** `proof/torus-two-colours.md` l. 29–33 ("**Consequence used below.** WLOG T is
D4-equivariant … So an equivariant T, defined on orbit representatives, gives the adversary the
fewest choices"), realised in `search.py:48–80` and `tsearch.c:74–120`.

**What the code does.** The engine stores one action (direction, colour) per *canonical
representative* of a view and lets the adversary pick the alignment: for a robot with true view
*v*, the possible global moves are

```
O_code(v) = { g⁻¹(m) : g(v) = rep }                                   (search.py:74–80)
```

**What the paper allows.** The paper's `T` is a function on *all* local views (l. 517). A
non-equivariant `T` may resolve the transport ambiguity differently at different views of the
same orbit (the direction is then an image of the canonical one under the stabiliser), and may
also let the **colour action** depend on the observed view. The engine does not search those
tables: it searches only tables whose direction is the canonical one transported and whose
colour action is constant on the orbit.

**What I checked.** I wrote a small script (in the scratchpad) that, for every view of the
model (own colour ∈ {1,2}, ≤ 2 occupied neighbours), every canonical direction *m*, and every
table `T` the paper allows (every choice of a transport for each view of the orbit), computes

* `O_code(v)` — what the engine does,
* `O_eq(v)` — the paper's model with the equivariant table,
* `O_T(v)` — the paper's model with the arbitrary table `T`,

and compares them. Result (3 200 (view, move, table) triples, 0.05 s):

```
CODE != EQ                       : 0
EQ not a subset of T             : 0
some T strictly smaller than EQ  : 0
```

So (i) the engine's semantics **is** the paper's semantics for equivariant tables, and (ii) the
equivariant table gives the adversary the fewest choices — the report's claim is **correct**,
and the terse justification (the closure under `Stab(V)`) is not the best way to put it, but
the conclusion holds. This also explains why `indep.c` (which simulates the frames literally
with the "first group element" convention) and `tsearch.c` agree on all 1 509 configurations:
the "first element" convention is exactly the rotation-only transport, i.e. the equivariant
table.

**The residual gap.** The check above covers the *direction*. It does not cover the **colour**
action: the engine forces the colour action to be constant on the orbit of the view, while the
paper allows it to depend on the observed view (the robot may then behave differently in
different frames). The report's WLOG paragraph argues about "the set of global moves", so it
does not cover the colour part either. I do not have a proof that the colour part can be
WLOG'd, and I did not find a counterexample either.

**Impact.** *Theorem B* (Algorithm B) is unaffected: its table is equivariant, so the engine
checks exactly the paper's semantics for it, and the report's hand proof (§6.4) checks the
adversary's choices directly. *Theorem N* (the computer-assisted impossibility) is the claim
that could in principle be affected, because the search would miss a solution that uses a
non-equivariant colour action; the structural reports that supersede Theorem N
(`proof/torus-two-colours-structural.md` and its successors, which prove Statement S *without*
a search) do not depend on it. **Verdict: MINOR ISSUE (a caveat to be added to
`proof/torus-two-colours.md` §6.6, not a defect of the code).**

### 3.2 `search/torus/gen_box.py:1` — the docstring says 33 classes, the code returns 66

`init_shapes(3)` returns **66** classes (it does *not* quotient by the colour swap — see its own
docstring in `search.py:248–250`), while `gen_box.py` says "the 3x3-box initial shapes (33
classes, as in search.init_shapes)". The report's §3 sentence ("Up to translation, D4 and colour
swap there are 33 classes") is right: 66/2 = 33, because the colour swap acts freely on
3-robot colourings (I verified: the quotient of the 66 classes by the colour swap has 33
elements). The searches therefore covered 66 classes, i.e. a superset of the 33 — harmless.
**Verdict: MINOR ISSUE (docstring only).**

### 3.3 `proof/torus-two-colours-cluster.md` l. 1706 — "87 explicitly listed rows" vs 88

`check_report_tables.py` prints `parsed 88 table rows from the report` (36 in Lemma 5.5 + 52 in
Lemma 5.6), while the report's §9 says "compares the 87 explicitly listed rows with the checker
(0 mismatches)". The mismatch count is 0 either way, so this is a stale count in the prose.
**Verdict: MINOR ISSUE (documentation).**

### 3.4 `search/torus/run2.py:17` — dead code

```python
sw = tuple(map(tuple, init_shapes.__globals__['init_shapes'] and sh))   # unused
```

`sw` is never used; the colour-swap de-duplication is done properly further down by `norm()`.
Harmless, but it is confusing dead code in a file that is part of the record.
**Verdict: MINOR ISSUE (cosmetic).**

### 3.5 `search/torus-two-colours-branches/check_branches.py` — one defined check is never run

`l_shape_rigid_march_north()` (l. 508–553) is the "second recursion" of Lemma 5.2 (the L shape
with `r_A = perp`, `r_B = Idle`, which is supposed to produce a collision). It is defined but
**not called** by `main()` (l. 607–628), so the collision it checks is never verified by the
script. The branches report's §10 list of the checks does not mention it, so no published claim
is false; the function is simply dead code. **Verdict: MINOR ISSUE (dead code; the corresponding
hand lemma is argued in the report, not by the script).**

### 3.6 `search/torus/search.py:119` — the `check_explore` cap can reject a *valid* solution

`check_explore(tor, init, rules, cap=200000)` returns `False, 'cap'` when the reachable state
graph has more than 200 000 states, so a rule table that does explore but whose reachable graph
is larger than that is reported as a failure. This can only *lose* solutions (a completeness
issue in the "found" direction), never create a false impossibility, and the C engine has no
such cap in its final test. The corresponding node caps of the *search* (`Search(cap=…)`,
`tsearch -cap`) are reported (`caphits`) and the recordings show `caphits 0` for every run the
report quotes, so the report's "the cap was never hit, so this pruning is sound in every run
reported below" is correct.
**Verdict: OK (caveat worth a line in §6.6).**

### 3.7 `search/torus/tsearch.c` and `search/torus/indep.c` are committed binaries

The repository contains the compiled `tsearch` (52 kB) and `indep` (51 kB) next to the sources.
They are stale copies of the sources (I recompiled both and used my own copies); a reader who
runs `./tsearch` from the directory gets the committed binary, not a fresh build.
**Verdict: MINOR ISSUE (housekeeping).**

### 3.8 Things I checked and found correct (no action)

* The pruning of both engines is sound: a collision, a swap, or a closed cycle of fully expanded
  states whose robots miss a node kills the branch (`tsearch.c:222–245`, `indep.c:109–124`).
  The cycle argument is right: all the states of the cycle are expanded, so their rules are
  fixed on that branch, and following the cycle forever is a legal execution that never visits
  the missing node.
* `final_ok` (C) and `check_explore` (Python) implement the "for every node *v*, the reachable
  graph minus the states occupying *v* is acyclic" test correctly (Kahn's algorithm on the
  restricted subgraph; the Python version uses the same criterion).
* `gen_pair.py` computes a genuine canonical form (translations × the point symmetries that
  preserve the torus × colour permutations); the point group is computed from the lattice
  condition, so a 6×7 torus gets 4 elements and a 6×6 torus 8, as the recordings show.
* The `tsearch -preset` reader interprets a preset given in the *global* frame (as
  `a2_rules.txt`) and one given in the *canonical* frame (as `algB.preset`) correctly in both
  cases: for a canonical view the first element of its stabiliser is the identity, so the
  conversion is the identity.
* `rules2preset.py` + `tsearch -preset` round-trips: I converted `sanity3_rev_sol.txt` with it
  and re-verified the result (§2.1), and the verification table came out identical to the
  recorded one.
* The `hdel`/`del` hash-table deletions in `tsearch.c:153` and `indep.c:101` are correct
  (LIFO deletion, and `indep.c` re-inserts the rest of the probe cluster).

---

## 4. What I could not check

* The long searches themselves: the 45-torus sweep of Theorem N (≈ 2 CPU-h), the 413 re-runs
  with the 3 000 000-state cap (≈ 2 CPU-h), the blind 3-colour search on 6×6 (161 s), the
  stopped 3-colour joint search (4.7 h) and the Python-engine sweeps (220 s for 6×6 alone). For
  all of these I checked the **recordings** against the report's claims (numbers, class counts,
  `caphits`, solutions) rather than re-running them, and re-derived the cheap ones from scratch.
* `indep.c` on a whole torus: one configuration of 6×6 with chirality did not finish in 55 s,
  so I ran `indep.c` per configuration only (four configurations), not the 140-configuration
  sweep.
* `proof/torus-two-colours-{meetings,structural}.md` and the review reports are outside this
  brief; I only read the parts of the reports that cite the scripts.
* The mathematical content of the six follow-up reports is not verified here — the scripts in
  `search/torus-two-colours-*/` are *arithmetic checkers of hand-written tables*, and every
  script says so itself ("THIS IS NOT A PROOF"). I verified that they reproduce their recorded
  outputs and that the report tables they parse agree with them; I did not re-derive the
  hand arguments.

## 5. Summary

The code is in good shape: the model implemented is the model the reports state, the two engines
agree, and every recorded output I could re-derive was reproduced byte for byte — including the
central negative result (6×6: no 2-colour algorithm from any of the 42 adjacent-pair classes;
9×9, 6×9, 12×12 likewise; 28 306 configurations over the 45 tori with 3 | C and 3 | R) and the
positive one (Algorithm B works exactly when 3 ∤ R, A2 works on all 1369 tori with
4 ≤ C,R ≤ 40). I found no bug. The one substantive point is a modelling caveat (§3.1): the
engine searches only D4-equivariant rule tables, which is exactly the paper's model for the
*direction* of the rule (and I confirmed computationally that this is the choice that gives the
adversary the fewest options), but the paper also lets the *colour* action depend on the
observed view, and the search does not explore that; the report's WLOG paragraph does not
mention it. That caveat touches the computer-assisted Theorem N only; Algorithm B and the
later, search-free proof of Statement S are unaffected.
