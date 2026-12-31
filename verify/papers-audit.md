# Audit of the paper formalisations (`MobilityMatters/Papers/`)

Date: 22 October 2026. Scope: the 21 files of `git ls-files MobilityMatters/Papers` (20 papers
plus the support file `GatheringSupport.lean`). Rules applied: `OPENCODE.md` sections 2 and 3.0.
Method: read every file in full; compared the model sections with the PDFs
(`pdftotext`) in depth for Augustine2018, Aleliunas1979, Albers2000, Dieudonne2016,
Das2021, Diks2004, Dieudonne2014, Ooshita2022 and Kshemkalyani2019Efficient/Fast, and spot-checked
the rest. Two or three `lake env lean` runs were made, on single files; there was no full build.
Nothing was edited.

## Banned constructs

None of the 21 committed files contains `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `unsafe` or `opaque`. `decide` appears only on tiny facts. The one exception is
Augustine L492, which decides a two-node, one-round run; that is fine.

**Working copy:** the uncommitted 2-line edits to `Augustine2018Tradeoffs.lean` and
`Kshemkalyani2019Efficient.lean` put `set_option linter.unusedVariables false` *between two
`import` lines*. The working copy of Augustine therefore does not compile ("invalid 'import'
command"). The committed version does not have this problem. Fix the edits before anyone commits
them.

## Cross-cutting findings

1. **Definitions marked "proved".** Almost every table marks its model rows (`PortGraph`, `Algo`,
   `Dispersed`, ...) as PROVED. They should read DEFINED; a definition is not a proved
   statement.
2. **`True` placeholders labelled STATED ONLY.** These are Dieudonne2014 Thm 4.4/4.5/4.6,
   Bouchard2022 (3 rows), Bouchard2023 (4 rows), Devismes2026 (3 rows plus the *definition*
   `Gatherable := True`), Molla2023 (3 rows) and TaShma2014 (5 rows). A `def ... : Prop := True` is
   not a statement. Relabel these rows NOT STATED (placeholder). If an obligation uses one, it is at
   most DISCHARGED (trivially).
3. **`GatheringSupport.lean` is not a faithful model for most gathering papers:**
   - `Perception.labels : ι → Option ℕ` is indexed by the agents' global identities. Every agent
     can therefore tell the others apart whatever labels they report. This breaks anonymity and
     homonymy (Devismes) and weakens the Byzantine adversary (Bouchard2016, Dieudonne2014).
   - `GoodGathersWithTermination` takes a free `stopped : ι → Bool`, not tied to the run. In
     practice it is always `fun _ => true`, so termination and detection are vacuous.
   - There is no wake-up schedule or dormant agents, no exchange of information between
     co-located agents, and no connectivity of `Net`.
   - `Algo` may return a port that does not exist.
   - There is no bound "at most f Byzantine agents".

   Lemma 3.1 of Dieudonne2016 survives, because an impossibility is not hurt by the adversary
   choosing simultaneous wake-up. Every positive or termination statement built on this model is
   WRONG MODEL until the model is fixed.

## Per file

### Albers2000Exploring — WRONG MODEL (one definition), otherwise honest
- Model row: `Digraph.deficiency := (G.sinks).card` is the number of sinks. The paper (p. 1165)
  defines the deficiency as the minimum number of edges to add to make G Eulerian. The model also
  does not require strong connectivity. → WRONG MODEL for `deficiency`.
- `sum_balance_zero` / `sum_bal_zero` are genuine, and honestly presented as a counting fact
  rather than a theorem of the paper.
- All theorem rows are honestly STATED ONLY. Minor: Theorem 5 is a lower bound for *Balance*,
  not "the analysis is tight".
- Genuine paper statements: 0. There is 1 honest auxiliary fact.

### Aleliunas1979Random — OVERSTATED
- **Lemma 2** (`ExpectedTimes.round`), PROVED (CONDITIONAL) → STATED ONLY, and stated wrongly.
  - It is a structure field, i.e. an assumption.
  - The field says `∀ i j, T i j + T j i ≤ 2 * e` for *all* pairs. The paper says it for edges
    only. For all pairs it is false: on the path a–b–c, T(a,c)+T(c,a) = 8 > 2e = 4.
- **Theorem 4** (`coverTime_le_tour`, `coverTime_bound`), PROVED (CONDITIONAL) → STATED ONLY.
  - The field `markov` bounds `cover v` by the sum of T along *any* list, which is false for
    real hitting times.
  - `ExpectedTimes` is not linked to `Walk.stepProb`, so no random walk satisfies the hypotheses.
  - `coverTime_bound` is one `linarith` over `hround`.
- **`tour_length`**, PROVED → DEFINED. It is `rfl` on `2*(n-1)`, and there is no tree and no tour.
- Model row → overstated, since `ExpectedTimes` is not the walk's expected times.
- Genuine: 0 of 4.

### Augustine2018Tradeoffs — OVERSTATED + WRONG MODEL
- **§2.1 "anonymous nodes"** (`LocalView.nbr : ℕ → Fin n`) → WRONG MODEL. The robot sees the
  global identities of the neighbours.
- **Algorithm 1** (`prtRule`, `prtAlgo`) → WRONG ALGORITHM.
  - `prtMove` uses `(st.portEntered + 1) % v.deg` (L657), but `portEntered` is only ever the
    previous *exit* port, and `v.entry` is never read.
  - The paper's line 3 sets it to the port entered through.
  - The round counter and the stop after 2n rounds are missing.
  - `prt_settles_only_if` and `prt_settled_stays(_run)` are true, but about this rule.
- **Theorem 3** (`prt_disperses`), PROVED (CONDITIONAL) → STATED ONLY. It is a tautology:
  `hsettled` (everyone settled) plus `hexcl` (settled robots are on distinct nodes) give the
  conclusion directly. The docstring's claim that `hsettled` follows "by an induction" is false,
  because it needs the sweep argument. There is no O(n) bound.
- **Theorem 2, counting** (`theorem2_counting`, `theorem2_bits`) → PROVED (CONDITIONAL:
  `LabelInState`). It is a pigeonhole fact (k ≤ |Q|), not Theorem 2: there is no algorithm, and
  the bound is in k rather than n.
- **"Theorem 2 refuted"** (`theorem2_sticky_fails_with_distinct_labels`) → not a result. It is a
  refutation from the shape of the model: labels kept outside `Q = Unit`, while the file's own
  `memBits` counts the label in memory. Remove the "error in the paper" claim.
- **Theorem 1** (`theorem1`): keep it as CONDITIONAL, but name the hypothesis
  `hall : cliqueEdges s ≤ traversalsIn sched T`. That hypothesis is the key step. The theorem
  never uses `dumbbellRel` or an algorithm.
- **False claims in the docstring:**
  - `theorem3_path` and `theorem3_ring` are said to be "proved here", but they do not exist.
  - "Remaining algorithms as state machines" — these are not in the file.
  - "Theorem 3 not proved for trees" is wrong: the rule (entry+1) mod deg makes an Euler tour of
    any tree.
- **Honest rows:**
  - `exists_two_same_state`, `view_eq_of_twins`, `step_eq_of_twins`, `run_twins`;
  - `theorem2_sticky` (the anonymous-model step);
  - `dumbbellRel_sym`/`_irrefl`, `two_mul_cliqueEdges`, `traversals_le`;
  - `Dispersed`, `memBits`.
- Genuine paper theorems: 0 of 3. There are about 12 honest auxiliary lemmas.

### Bouchard2016Byzantine — OVERSTATED + WRONG MODEL
- **§4.3 oriented ring** (`ringPortGraph`) and **its symmetries** (`halfTurn`, `halfTurn_aut`,
  `rotate_aut`), "proved" → NOT PRESENT. These names occur only in the docstring.
- **Model** (`Net`, `AgentState`, `ByzConfig`/`ByzRun`) → WRONG MODEL / partly NOT PRESENT.
  - `ByzConfig` and `ByzRun` do not exist.
  - The model has none of the following: wake-up, distinct starts, the bound ≤ f.
- **`Perception`, `agentStep`** → WRONG MODEL. Labels are indexed by true identity, and agents
  exchange only labels.
- **Task** (`GoodGathersWithTermination`) → WRONG MODEL. `stopped` is free.
- `symmetry_move` is one rewrite with unused hypotheses `he1`, `he2`; it is not a paper result.
- Theorem rows are honestly STATED ONLY.
- Genuine: 0 of 7.

### Bouchard2022Polynomial — honest on results; placeholders; wrong constant
- **`polynomial_statement`** (3 rows) is `True` → NOT STATED (placeholder).
- **Model rows** → "defined (imported)". `StronglyByzantine` lives in Dieudonne2014, which this
  file does not import.
- **`teamSize f := f*f + f + 1`** is wrong: the paper (p. 2) says 5f² + 6f + 2.
  `teamSize_ge : f ≤ teamSize f` does not express "quadratic".
- Genuine: 0, and none claimed.

### Bouchard2023Chatter — OVERSTATED (labels)
- `theorem3_1_statement`, `second_algorithm_statement`, `leaderElection_statement` and
  `gossiping_statement` are all `True` → NOT STATED (placeholder).
- `CountPerception` / `CountAlgo`, "proved" → DEFINED and unused. `agentStep` still uses the
  label-revealing `Perception`, and wake-up is not modelled.
- Genuine: 0 of 2.

### Budach1978Labyrinths — WRONG MODEL (no PDF available locally)
- **Model row**, PROVED → WRONG MODEL:
  - `Maze.symm : dirOf v w = some d → dirOf w v = some d` gives an edge the *same* direction at
    both ends; north should become south.
  - The automaton cannot sense which directions exist at its node, and it freezes forever on a
    missing direction.
  - There is no finiteness or connectivity, and the maze need not be a grid subgraph.
- **Theorem row** has no Lean object → NOT STATED.
- Genuine: 0 of 1.

### Das2021MemoryOptimal — WRONG MODEL + OVERSTATED
- **Model** → WRONG MODEL:
  - `step` copies `coin` unchanged forever, from one common `initCoin`. No coin is ever flipped,
    so the model is deterministic, which defeats the paper's point.
  - There is no entry port and no degree, which Algorithm 1 uses.
  - The view is the full multiset of co-located states, but the paper's robots cannot see each
    other.
  - `Dispersed` omits termination, and the rooted start is not imposed.
  - `run` is unused.
- **`memory_lower_bound`** ("Theorem 6, Ω(log Δ)", CONDITIONAL) → STATED ONLY, or at most
  DISCHARGED trivially.
  - From a surjection `portOf : Q → Fin δ` it derives δ ≤ |Q|. That is plain cardinality, with no
    robots or algorithm.
  - It is also mislabelled: the paper's Theorem 6 is the O(log Δ) *upper* bound.
- `portBits_spec` is true arithmetic but not a statement of the paper.
- Genuine: 0 of 6.

### Devismes2026Homonymous — WRONG MODEL + OVERSTATED
- **`Gatherable`** row, "proved": `def Gatherable (L : Team ι) : Prop := True` → PLACEHOLDER.
- `characterisation_statement`, `algorithm_statement` and `lowerBound_statement` are `True` →
  NOT STATED.
- **Model** → WRONG MODEL for homonyms, through the label leak in `GatheringSupport`.
  `homonyms_same_port` is a one-line re-export. `Team := List ℕ` should be a multiset (minor).
- Genuine: 0 of 4.

### Dieudonne2014Mischief — WRONG MODEL + OVERSTATED
- **§1.2 model** (`Net`, `AgentState`, `Algo`) → WRONG MODEL:
  - no dormant agents or wake-up;
  - no termination action;
  - no information exchange;
  - no bound ≤ f on the Byzantine agents;
  - labels need not be distinct;
  - no connectivity;
  - moves through ports that do not exist.
- **The two levels of Byzantine behaviour** (`WeaklyByzantine`, `StronglyByzantine`) → DEFINED,
  never used. The run is always strongly Byzantine, and the parameters are unused.
- **The task** (`GoodGathers`, `GoodGathersWithTermination`) → WRONG. It always uses
  `stopped := fun _ => true`.
- **"The time of an algorithm"** → NOT FORMALISED. No time is measured.
- **`same_memory_same_port`**: PROVED but trivial; it duplicates the support lemma.
- **Mis-stated STATED ONLY rows:**
  - `theorem4_4/4_5/4_6_statement` are `True` → NOT STATED.
  - `theorem3_6` / `3_10_statement` ignore n, f and k.
  - `theorem3_11_statement` and `theorem4_7_statement` are identical, and would "follow" from a
    disconnected graph or an all-faulty team. Proving them would be a refutation from the shape
    of the model.
- Genuine: 1 of 5, and it is trivial. No theorem of the paper is stated correctly.

### Dieudonne2016Anonymous — OVERSTATED (one row); model acceptable for the impossibility
- **Lemma 3.1, first case** (`same_view_run`, `no_meeting_of_same_view`,
  `not_gatherable_of_same_view`): genuinely PROVED.
- **Lemma 3.1, second case; Lemma 3.1** (`not_gatherable_of_not_G`); **Theorem 3.1 only-if**
  (`theorem3_1_only_if`): honestly CONDITIONAL on `hhom`. Note that `hhom` (memories equal at
  every t) *is* the inductive content of the second case.
- **Theorem 4.1** (`no_universal_detection`), "PROVED (CONDITIONAL: hmem)" → STATED ONLY.
  - The conclusion follows by one rewrite from `hdecl`, `hmem` and `hnotgather`.
  - The statement does not mention universality, C, D₈ₜ or rings.
  - It cannot even be instantiated, because `hmem` forces both configurations to have the same
    agent type.
- **Docstring fixes:**
  - It refers to a `node_respecting` that does not exist.
  - "Gaps and errors" #2 (Theorem 4.1's induction fails) is wrong and should be withdrawn.
    Away from v₀, D₈ₜ covers C. The "wrong meeting" of X′ at v₄ₜ₋₄ is with a lift of Y, so the
    memories still agree.
  - Gap #1 is a remark about rigour, not an error.
- `ViewIso` also constrains junk values at ports that do not exist. That is harmless with the
  canonical encoding, but should be stated.
- Genuine: 1 unconditional and 3 honest conditional, out of 12 claimed (7 of the 12 are
  definitions).

### Diks2004Tree — OVERSTATED (model faithful)
- **Proposition 2.1** (`proposition2_1`, `proposition2_1_bits`), PROVED → PROVED (VACUOUS); rename
  to `_vacuous`.
  - The hypothesis `hex` requires the robot to *explore with stop* every tree of degree ≤ A.
  - By the paper's own Theorem 3.1, no robot does this for A ≥ 3. For A ≤ 2 the conclusion is
    only A ≤ |S|.
  - The paper's Proposition 2.1 is about *perpetual* exploration
    (`lb_Diks2004Tree_trees_perpetual_0`). The fix is to use `TraversesAllEdges`; the proof only
    uses crossings of the centre's ports.
- **Theorem 4.1** (`theorem4_1`, `theorem4_1_bits`): PROVED, and it matches the paper (n ≤ |S| for
  a robot that explores with return).
  - Caveat: non-vacuity is not witnessed in Lean, since STACK-OF-PORTS is not formalised.
  - The docstring wrongly says the theorem holds "for any port-labelled graph"; it is for
    `PortTree`.
- **Prop 2.2, memory** (`chooseNext_card`, `chooseNext_bits`): PROVED as a state count only. The
  coverage row is honestly STATED ONLY.
- **Model rows and CHOOSE-NEXT** → DEFINED. The names `chooseNext_lambda` / `chooseNext_delta` in
  the table should be `chooseNextLambda` / `chooseNextDelta`.
- Genuine: 1 theorem (4.1) and 1 partial (2.2, the state count), out of 5 claimed.

### Disser2020General — OVERSTATED
- **§3 model** (`Visited`, `Explored`) → not the paper's model. There is no tree, no adjacency
  constraint, no common start and no explorer/revealer game.
- **"§1 transfer dispersion → exploration"** (`dispersed_imp_explored`) → PARTIAL: the pigeonhole
  step only. This is the survey's transfer, not the paper's: the paper does not state it, as the
  file's own gaps section says.
- The STATED ONLY rows are honest, though no Lean statements exist for them.
- Genuine: 0 of 2.

### Kshemkalyani2019Efficient — OK (minor)
- `theorem2_1`, `run_speed_one` and `dispersed_card` are faithful: k−1 ≤ T for any legal
  strategy on a path from one node. Checked against p. 5.
- Caveats:
  - Non-vacuity is argued only in prose.
  - "Local communication" is not modelled; this is harmless for a lower bound with a centralised
    strategy.
  - The model rows should read DEFINED.
- Genuine: 1 theorem (Thm 2.1, via 3 rows).

### Kshemkalyani2019Fast — OVERSTATED
- **Ω(log k) memory** (`theorem_memory_lower_bound`) → PROVED (CONDITIONAL: `IdInState`). It is
  pigeonhole: the hypothesis puts k distinct IDs into the state. It is not the paper's bound.
- **Ω(k) time** (`theorem_time_lower_bound`): genuine, with the same caveats as Efficient. It is
  the result of the cited [16], not of this paper.
- **False gap:** "Theorem 1.2 says O(min(k, n))" is a pdftotext artefact. The PDF has
  O(min(k, √n)). Remove it.
- Genuine: 1 (a cited result).

### Kshemkalyani2021NearOptimal — OVERSTATED
- **`theorem_memory_lower_bound`**, "proved (conditional)" → STATED ONLY.
  - It is `Fintype.card_le_of_injective` from an assumed injection `Fin k × Fin δ → Q`, with
    nothing about robots or DFS.
  - The paper's p. 2 remark is not a lower-bound claim.
- Model rows → DEFINED. `Legal` is for paths only.
- Genuine: 0 of 1.

### Molla2023Fast — WRONG MODEL
- **Model rows** (`AgentState`/`Algo`, `GathersWithDetection`), "proved" → DEFINED, NOT FAITHFUL.
  - The model has none of the following: face-to-face messages, knowledge of n, a detect or
    terminate output.
  - `GathersWithDetectionAt` drops detection.
- `tradeoff1/2/3_statement` are `True` → NOT STATED.
- Genuine: 0.

### Ooshita2022Ring — OVERSTATED; the main lemma is vacuous
- The model (§2: φ = 1 view, rules, the §2.4 symmetric-view convention, moves, FSYNC step) is
  faithful. The forward-first tie-break is harmless.
- **Lemma 4** (`confinement_lemma`), "PROVED (CONDITIONAL: RespectsSymmetry)" → PROVED
  (VACUOUS). Its hypotheses are unsatisfiable:
  - `Regions R` requires `mem : ∀ x, x ∈ R x` and `far : ∀ x y, x ≠ y → ∀ u ∈ R x, ∀ v ∈ R y,
    v ≠ u + 1 ∧ …`.
  - Take x=0, y=1, u=0, v=1. Then 1 ≠ 0+1, contradicting `h1 : (1:G) ≠ 0`. (Checked by the
    auditor in a standalone Lean snippet, and by reading.)
  - Also, `RespectsSymmetry` is the paper's own model rule, not an extra condition.
- **Theorem 3** (`algorithm1`) and **Theorem 9** (`algorithm2`), "PROVED (the algorithm)" →
  STATED ONLY. Only the definitions and `*_respectsSymmetry` exist; there is no exploration
  theorem.
- **Definitions 1, 2** → DEFINED (faithful).
- **The header is false:**
  - it says Theorem 8 is formalised "for n ≥ 6", but the table says STATED ONLY;
  - it says the first rounds of Algorithm 2 are formalised, but no execution lemma exists.
- **Withdraw the "paper errors":** "Lemma 4 is false for general algorithms" and "pair
  territories are insufficient". The paper's §2.4 convention applies, and the failure came from
  the file's own region definition.
- Genuine: 0 of 5.

### Shintaku2020Knowledge — OVERSTATED
- **Lemma 1** (`level_bound`, "conditional: halving") → PARTIAL, the arithmetic step only.
  - The statement is `ℓ / 2^(i-1) > 0 → i ≤ log2 ℓ + 1`.
  - The halving claim, which is the whole content of the lemma, is absent.
  - Levels and agents are not modelled.
- **Lemma 2** (`level_bits`) → STATED ONLY. It is an encoding fact about numbers.
- **Model:** `run` never updates `AgentState`, and there is no Asvl algorithm.
- **False gap:** "ℓ used for two quantities" is wrong; the number of occupied nodes equals the
  number of initial leaders.
- Genuine: 0 of 2.

### TaShma2014Deterministic — OVERSTATED / WRONG MODEL
- **`UXS`, `UTS`, `SUXS`**, "proved" → NOT FORMALISED. Each is `Fin d → List ℕ`, with no
  universality property.
- **Theorems 2.2, 2.3, 3.1, 3.2 and Lemma 1.1** are `True` → NOT STATED. Theorem 2.1 is missing
  from the table.
- **Model:** no adversarial wake-up, so time cannot be counted from the later robot.
  `distinct_labels` is trivial. `Rendezvous` is the one faithful definition.
- Genuine: 0.

### GatheringSupport (support file)
- `PortAut`, `Gathers` and `GathersWithDetection` are faithful as definitions.
- It has the defects listed in "Cross-cutting findings", item 3; the label leak is the most
  serious.

## Summary

| file | verdict | genuinely proved paper statements |
|---|---|---|
| Albers2000Exploring | WRONG MODEL (deficiency) | 0 (1 auxiliary counting fact) |
| Aleliunas1979Random | OVERSTATED | 0 |
| Augustine2018Tradeoffs | OVERSTATED + WRONG MODEL | 0 full; Thm 1 CONDITIONAL on its key step |
| Bouchard2016Byzantine | OVERSTATED + WRONG MODEL | 0 |
| Bouchard2022Polynomial | OVERSTATED (placeholders, wrong constant) | 0 |
| Bouchard2023Chatter | OVERSTATED (placeholders) | 0 |
| Budach1978Labyrinths | WRONG MODEL | 0 |
| Das2021MemoryOptimal | WRONG MODEL + OVERSTATED | 0 |
| Devismes2026Homonymous | WRONG MODEL + OVERSTATED | 0 |
| Dieudonne2014Mischief | WRONG MODEL + OVERSTATED | 0 (1 trivial lemma) |
| Dieudonne2016Anonymous | OVERSTATED (Thm 4.1 row) | 1 (Lemma 3.1, case 1); 3 honest CONDITIONAL |
| Diks2004Tree | OVERSTATED (Prop 2.1 vacuous) | 1 (Thm 4.1); Prop 2.2 partial (state count) |
| Disser2020General | OVERSTATED | 0 (pigeonhole step only) |
| Kshemkalyani2019Efficient | OK | 1 (Thm 2.1) |
| Kshemkalyani2019Fast | OVERSTATED | 1 (Ω(k) time, a result cited from [16]) |
| Kshemkalyani2021NearOptimal | OVERSTATED | 0 |
| Molla2023Fast | WRONG MODEL | 0 |
| Ooshita2022Ring | OVERSTATED (Lemma 4 vacuous) | 0 |
| Shintaku2020Knowledge | OVERSTATED | 0 |
| TaShma2014Deterministic | OVERSTATED / WRONG MODEL | 0 |
| GatheringSupport (support) | WRONG MODEL for anonymous, Byzantine and termination uses | — |

**Count.** 4 paper statements are genuinely proved as the papers state them:
- Diks2004 Theorem 4.1;
- Dieudonne2016 Lemma 3.1, first case;
- Kshemkalyani2019Efficient Theorem 2.1;
- Kshemkalyani2019Fast's Ω(k) time bound, which is cited from an earlier paper.

So 3 are results of the formalised papers themselves.

5 more are honestly CONDITIONAL on hypotheses that carry the key step:
- Dieudonne2016 Lemma 3.1, second case;
- Dieudonne2016 Lemma 3.1;
- Dieudonne2016 Theorem 3.1, only-if;
- Augustine Theorem 1;
- Augustine Theorem 2, counting reading.

Every other "proved" row is a definition, a placeholder, a tautology, vacuous, or about an
unfaithful model.

**Priority fixes:**
1. Ooshita `confinement_lemma` is vacuous.
2. Diks `proposition2_1` is vacuous; restate it with `TraversesAllEdges`.
3. Fix the label leak and the free `stopped` in `GatheringSupport`.
4. Relabel every `True` "STATED ONLY" row as NOT STATED.
5. Downgrade the tautological rows: Augustine Theorem 3, Dieudonne2016 Theorem 4.1, Das and
   NearOptimal "lower bounds", Aleliunas Theorem 4.
6. Withdraw the four spurious "paper error" claims: Ooshita Lemma 4, Dieudonne2016 gap #2, the √n
   in Kshemkalyani Fast, and ℓ in Shintaku. Also withdraw Augustine "Theorem 2 refuted" and
   "Theorem 3 not proved for trees".
7. Fix the two uncommitted `set_option`-between-imports edits.
