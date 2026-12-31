# Lower-bound preconditions that the generator kept only as comments — 6 Nov 2026

## 0. Status

* **Audit done**: every lower-bound row of `MobilityMatters/Formalization/Claims.lean` that has a
  `-- The precondition: …` comment was classified. There are 417 such records: 285 have a
  statement and 132 are text only. The text-only records have no proposition, so nothing is
  missing from a statement; they are not classified further.
* **Program classes now in the statement**: 7 lower bounds and the 3 optimality rows built on them
  (10 obligations in all). They are stated over `M.onPrograms C`, the model with only the
  programs of the class `C` (`Formalization/TeamFromInstance.lean`), from the reviewed table
  `PROGRAM_CLASS` of `scripts/formalize.py`.
* **No status changed.** The booked rows keep their status through the lemmas that the
  unrestricted bound implies the restricted one: one PROVED row (gathering row 38), one
  VACUOUS row (scattering row 7), one refutation of the shape (scattering row 9), and the
  unbooked vacuity notes of black-hole search. Row 8 of `collaborative-exploration`, the row
  that prompted this audit, stays STATED ONLY, but its statement is now the source's, and it is
  **non-vacuous** by row 7's solver (`TreeSilentPrecondition.countBlindClass_met`).

## 1. The question

Commit 140eed3 found that row 8 of `collaborative-exploration`
(`obligation_lb_Fraigniaud2006Collective_tree_silent_0`, `CompetitiveLower`) carried the
survey's precondition "each agent knows only what it explored itself" only as a comment. So
the generated lower bound ranged over all admitted programs, including the programs that read
the number of co-located agents, which the source excludes
(`TreeSilentPrecondition.tree_silent_admits_count_readers`). This audit asks which other lower
bounds have the same defect. Each precondition belongs to one of four kinds:

* **(a) a restriction on the instances.** It is stated as an instance predicate
  (`QuestionOn`, `QuestionOnT`, the `P` of `NeedsOmegaT`), the agent slot or a reviewed table.
  The labels are:
  * `a-handled`: the statement carries the restriction (a predicate, a team slot, `∃ d₀`,
    `DivisibilityRingQuestion`, `PeriodicRingQuestion`, a per-instance hypothesis);
  * `a-witness`: the precondition describes the hard instance of a bound whose shape is already
    existential in the instance (`NeedsOmega*`, `Question*`, `RNeeds`, `CompetitiveLower`), so
    there is nothing to carry;
  * `a-check`: the restriction is not carried and may matter. These rows are flagged, not changed.
* **(b) a restriction on the programs**, which the model's axes do not enforce:
  * `b-emitted`: now in the statement;
  * `b-open`: identified but not emitted, with the reason.
* **(c) already enforced, or no restriction at all.** Either the model's axes or another bound slot
  enforce it (deterministic programs, the scheduler, the knowledge axis, one colour for an
  oblivious robot, the memory measure), or it is a strengthening ("holds even with …") or
  provenance ("Theorem 3", "proved under SSYNC").
* **(d) prose that cannot be formalised**: a model assumption that is neither a class of
  programs nor a class of instances.

## 2. Method

1. **Parsing.** `Claims.lean` was parsed as it stood at the start of this lane (HEAD `f15484b`).
   Each block of a `-- The precondition:` comment was split into its statement (or none),
   precondition texts and proposition.
2. **First pass, by keyword.** Each precondition was tagged by a keyword pass: strengthening or
   provenance → (c); a numeric condition on `k`, `n`, … → (a), `handled` if the proposition has
   a carrying form and `witness` otherwise; a model-axis word → (c); a description of a graph or
   start → `a-witness`; anything else → (d). The row's label is the most significant of its tags.
3. **Manual review, against the model and the tracker.** Every precondition with a
   program-like word ("only for", "algorithms", "oblivious", "generic", "strategies", "class",
   "memory", "tokens", "teams of", "wait-free", "stationary", "know", …) was read against the
   model and the tracker. The review set the (b), `a-check` and (d) rows by hand (§4–§6).
4. **Limits.** The `a-handled` / `a-witness` / (c) labels of the remaining rows are those of the
   keyword pass, so they are a triage, not a proof of fidelity. For example, a `c` row may still
   hide an instance restriction that the keyword pass read as a strengthening.

## 3. Counts

The 285 stated rows, by row label (one label per row: the most significant kind among its
preconditions):

| kind | label | rows |
|---|---|---|
| (a) instances | `a-handled` | 50 |
| (a) instances | `a-witness` | 102 |
| (a) instances | `a-check` | 5 |
| (b) programs | `b-emitted` | 7 |
| (b) programs | `b-open` | 3 |
| (c) enforced / no restriction | `c` | 116 |
| (d) not formalisable | `d` | 2 |
| **total** | | **285** |

By precondition (602 texts, keyword pass only, before the manual row overrides): 385 (c), 151
`a-witness`, 57 `a-handled`, 9 (d).

On top of the 7 lower bounds, **3 optimality rows** are restricted, because their lower half is
one of the 7 (or, for scattering, the survey's note restricts the whole Θ). Optimality rows
carry no `-- The precondition:` comment, so they are not in the 285.

## 4. (b) The program classes

### 4.1 Emitted (statement changed)

| family | obligation | the survey's words | class | status (unchanged) |
|---|---|---|---|---|
| collaborative-exploration | `obligation_lb_Fraigniaud2006Collective_tree_silent_0` (row 8) | "each agent knows only what it explored itself" | parameter `programs`, bound to `TreeSilentPrecondition.countBlindClass` (`CountBlind`) | STATED ONLY; **non-vacuous**: `countBlindClass_met` (row 7's CHOOSE-NEXT is in the class) |
| collaborative-exploration | `obligation_optimal_time_tree_silent` (row 9) | "without communication no algorithm is better …" | lower half only, as row 8 | STATED ONLY (upper half = row 7, PROVED) |
| black-hole-search | `obligation_lb_Dobrev2006Searching_async_whiteboards_1` | "size-optimal generic solutions" | generic `TeamAtMostDegreeSucc M` (team ≤ Δ + 1 on every admitted instance) | STATED ONLY; the vacuity note restricts (`GeneratedShape.lb_async_whiteboards_time_vacuous`) |
| black-hole-search | `obligation_optimal_time_async_whiteboards` | "Θ(n²) moves" (tightness of the size-optimal algorithm) | lower half only, `TeamAtMostDegreeSucc M` (the upper half already uses ≤ d + 1 agents) | STATED ONLY; `GeneratedIgnorance.optimal_iff_upper_shape` still holds |
| black-hole-search | `obligation_lb_Balamohan2016Tokens_tokens_1` | "teams of (2−ε)Δ agents" (Theorem 3: `k = (2 − ε)Δ`) | generic `TeamBelowTwiceDegree M` (`q · team ≤ p · Δ`, `p < 2q`) | STATED ONLY; vacuity note restricts (`lb_tokens_time_vacuous`) |
| decontamination | `obligation_lb_Flocchini2008Hypercubes_hypercube_0` | "connected monotone strategies" | parameter `programs` (monotone strategies; "connected" is already in `HypercubeGoal`) | STATED ONLY |
| gathering | `obligation_lb_Okumura2023External_two_fcom_ssync_1` (row 38) | "Theorem 8: for colour-only (class L) algorithms" | parameter `programs` (class `L`, not defined in Lean) | **PROVED**, kept: `TwoRobotNormalised.obligation_lb_Okumura2023External_two_fcom_ssync_1_discharged` now proves it **for every class** (`QuestionOnT.onPrograms`); non-vacuity in `L` by inspection only (§8) |
| online-exploration | `obligation_lb_Baligacs2026Randomization_cycles_randomized_1` (row 20) | "only for forward-greedy algorithms" | parameter `programs` | STATED ONLY (NO MODEL) |
| scattering | `obligation_lb_Bramas2017RandomBit_weak_multiplicity_1` (row 7) | "only for algorithms that use the optimal number of random bits" | parameter `programs` (the model counts no random bits) | **VACUOUS**, kept: `Proofs.obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_vacuous` for every class |
| scattering | `obligation_optimal_time_weak_multiplicity` (row 9) | "Θ(log log n) among bit-optimal algorithms" | the whole Θ (upper and lower half) | STATED ONLY, false by the shape **for every class** (`Proofs.not_obligation_optimal_time_weak_multiplicity_shape`, by `ClaimT.of_onPrograms`) |

### 4.2 Identified, not emitted

| family | obligation | class | why not emitted |
|---|---|---|---|
| exploration | `obligation_lb_Disser2019Pebbles_pebbles_0` | agents with `O((log n)^{1−ε})` bits | the generated measure is `bits`; the survey's bound is on the number of **pebbles** (tracker row 11). Restricting a statement on the wrong measure does not make it faithful; fix the measure first. |
| gathering | `obligation_lb_Pattanayak2019Crash_crash_0` | wait-free deterministic algorithms (and a start with more than one multiplicity) | the tracker already records a STATEMENT MISMATCH (the cited result is about relaxed capabilities); a class does not repair it. |
| exploration-recolourable | `obligation_lb_Menc2017Rotor_rotor_router_1` | an oblivious agent without the entry port | excluded family (AGENTS.md: other people work on it) |

## 5. (a) Rows flagged `a-check` (not changed here)

| family | obligation | the issue |
|---|---|---|
| k-grouping | `obligation_lb_Efrima2009Partition_no_compass_0` | **carried since, §10.** "k > 1" (Proposition 3.3) is not in the statement (`QuestionOn M (fun _ => True)` with the agent slot `finite`); if a one-robot program meets the goal, the statement is false. The fix is the agent slot `Bound.atLeast 2` or a `QUESTION_ON` entry. STATED ONLY, so no booked row is at stake. |
| gathering-oblivious-graphs | `obligation_lb_Klasing2008Ring_ring_async_weak_1` | **carried since, §10.** per-instance over **every** two-robot start, while the source's hard start is at odd distance (Proposition 2.1). STATED ONLY (NO MODEL). |
| exploration-recolourable | `obligation_lb_Bockenhauer2023Inports_once_0`, `…_once_known_n_0`, `obligation_lb_Cohen2008Label_label_guided_oblivious_0` | per-instance (`colours < f(n) → ¬ Solves` on every graph), while the source has one hard graph per `n` or `Δ`. Excluded family: not changed. |

## 6. (d) Not formalisable as a class

| family | obligation | why |
|---|---|---|
| dispersion | `obligation_lb_Molla2019Randomness_more_agents_0`, `obligation_lb_Molla2019Randomness_anonymous_randomized_1` | "an agent with `b` bits sees at most `2^b` ports of its node, and the adversary chooses which" is a **model assumption on the view**, not a class of the model's programs nor of instances; the `Ω(log Δ)` bound is an artefact of that assumption. |

## 7. Framework and generator changes

### Framework (`Formalization/TeamFromInstance.lean`, new last section)

* `Model.onPrograms M P` is the model whose `Algo` is `{alg // P alg}`; every other field is that
  of `M`.
* `Model.ProgramsMet M P` is a solver in the class: the non-vacuity witness of a restricted
  lower bound. `Model.programsMet_iff` says that this is a solver of `M.onPrograms P`.
* The unrestricted bound implies the restricted one: `NeedsOmegaTime.onPrograms`,
  `NeedsOmegaTimeT.onPrograms`, `NeedsOmegaT.onPrograms`, `QuestionOnT.onPrograms`.
  `ClaimT.of_onPrograms` says that a claim in the class is a claim (used for refutations of
  restricted Θ rows).
* The generic classes are `TeamAtMostDegreeSucc` and `TeamBelowTwiceDegree`.

`Formalization/CollaborativeBounds.lean` has `Measures.onPrograms` and
`CompetitiveLower.onPrograms`.

Restricting the model, rather than adding one restricted copy of each shape
(`CompetitiveLowerOn`, `NeedsOmegaTimeOnT`, …), leaves every lower-bound shape usable
unchanged. Only the transfer lemmas are per shape.

### Generator (`scripts/formalize.py`)

`PROGRAM_CLASS` is an explicit table, keyed by obligation. Each entry gives the family, the
survey's words, the class (a Lean predicate on a generic `Model`, or `None` for a parameter
`programs : M.Algo → Prop` that the binding supplies), the binding, and the shape that the
restriction starts at. `program_class`, called in `emit_def`, does four things:

* It checks the family, and checks that the survey's words still occur in the record. If they
  do not, it stops with "re-review the class".
* It rewrites only the fields of the model that read the program (`Algo`, `Solves`, `admits`,
  `time`, `teamAt`, …) from that shape on, and `measures` to `measures.onPrograms`.
* It adds the `programs` parameter.
* It writes the notes.

`main` stops if an entry is unused.

The dry run (`--out` to the scratchpad) changed exactly these 10 obligations and nothing else.
In particular, no statement of `exploration-luminous` changed.

### Lean rebinds

| file | change |
|---|---|
| `Survey/BlackHoleSearch/GeneratedShape.lean` | `lb_async_whiteboards_time_vacuous`, `lb_tokens_time_vacuous`: `… .onPrograms _` |
| `Survey/Scattering/Proofs.lean` | `obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_vacuous_all` (unrestricted) and `…_vacuous (programs)`; `not_obligation_optimal_time_weak_multiplicity_shape (programs)` |
| `Survey/Scattering/TeamShapes.lean` | the alias uses `…_vacuous_all` |
| `Survey/Gathering/TwoRobotNormalised.lean` | `obligation_lb_Okumura2023External_two_fcom_ssync_1_discharged (programs)` via `QuestionOnT.onPrograms` |
| `Survey/CollaborativeExploration/TreeSilentPrecondition.lean` | `countBlindClass`, `countBlindClass_met`, `row8_statement`, `row9_statement`; new import `Assemble.CollaborativeExploration` (the module itself is already in `MobilityMatters.lean`) |

## 8. Caveats

* **Gathering row 38, non-vacuity in class `L`.** The witness is Algorithm 3 of
  [Flocchini2016Constant] (`TwoFcomSolves.algorithm`). Its destination `dest own other c`
  (`TwoFcomNative.fcomRule`) is chosen from the other robot's colour only, so it is an
  L-algorithm **by inspection**. [Okumura2023External] §1 also cites a 3-colour L-algorithm in
  SSYNC. *(Superseded by §10.2: `L` is now defined, `TwoRobotNormalised.ClassL`, and the check is
  formal, `row38_classL_nonvacuous`.)* The class `L` was not defined in Lean, so this was not a Lean check. Defining `L` on the
  plane engine's two-robot programs is the remaining step.
* **The parameter `programs`** makes the generic obligation a statement about any class. It
  counts only bound to the reviewed class, and only with `Model.ProgramsMet` for that class
  (for row 8: `countBlindClass`, `countBlindClass_met`). The booked rows are proved for
  **every** class, which covers the reviewed one.
* **The keyword-pass labels** of §3 for the rows not reviewed by hand are a triage (§2.4).

## 9. What remains open

* Row 8 itself: [Fraigniaud2006Collective] Theorem 5.1 for count-blind programs (an `Ω(k)` lower
  bound on a family of trees), and whether `Ω(k)` holds for count-sensing agents (the informal
  `O(k log k)` signalling argument in the tracker).
* Defining in Lean the classes that are parameters now: class `L` (plane engine), the monotone
  strategies (decontamination), forward-greedy (no model), and bit-optimal (no random-bit measure).
* The `a-check` rows of §5 (Efrima `k > 1`; Klasing per-instance), and the measure of the Disser
  pebbles row (§4.2).

## 10. Follow-up, the same day: two instance preconditions carried, class `L` defined

**Status.** Three generated statements changed; no status changed (counts on
`site/progress.html` identical before and after: 236 PROVED, 122 sub-family, 5 refuted,
133 vacuous, 834 STATED ONLY).

### 10.1 The instance preconditions of §5

| family | obligation | before | after | status |
|---|---|---|---|---|
| k-grouping | `obligation_lb_Efrima2009Partition_no_compass_0`, `obligation_optimal_time_no_compass` | `QuestionOn M (fun _ => True) …` | `QuestionOn M instances …`, a parameter `instances : M.World → Prop` bound to `KGrouping.Instance.ManyGroups` (`1 < k < n`, `k ∣ n`) | STATED ONLY (no model) |
| gathering-oblivious-graphs | `obligation_lb_Klasing2008Ring_ring_async_weak_1` (row 15) | `∀ alg w, M.teamAt alg w = 2 → ¬ M.Solves alg w` | `∀ n ≥ 3, QuestionOnT M (fun w => M.size w = n) (Bound.exact 2) …` | STATED ONLY (NO MODEL) |

* **Efrima.** The survey's `k` is the number of groups, a parameter of the instance that the
  generic `Model` does not have, so the class is a parameter of the obligation, from a new
  reviewed table `INSTANCE_CLASS` of `scripts/formalize.py` (same discipline as
  `PROGRAM_CLASS`: keyed by obligation, the survey's words checked, every entry used, and a
  statement that reads `instances` without an entry is refused). The class excludes `k = n` as
  well as `k = 1`: with groups of one robot the start, at distinct points, is already a
  partition. `Variants/KGrouping/NoCompass.lean` proves Proposition 3.3 for exactly this class
  (`no_compass_unsolvable`: `1 < k`, `k < n`, `k ∣ n`), but in a paper model, not in a
  generated one: the variant has none.
* **Klasing.** Proposition 2.1(1) reads "Gathering any 2 robots is impossible on any ring"; the
  proof places the two robots at distance 1 and schedules them together, so they stay at odd
  distance. The odd-distance start is the adversary's witness, not a class of instances: the
  faithful statement is the team-two impossibility ring by ring (the form of rows 2, 7 and 16
  of the family), and the generic model has `M.size` (the ring's number of nodes in the
  family's engine, `ObliviousGraphGatheringTeam.assembleK`) to say "on any ring". The old
  per-instance form was stronger than the source. It is plausibly true too (the SSYNC adversary
  of row 12 defeats every dispersed start), but it was not the survey's claim. No proof: ASYNC is
  not assembled. The SSYNC adversary `ssync_none_not_gathers` with `k = 2` would give it as soon
  as the ASYNC model has the atomic SSYNC rounds among its executions.

### 10.2 The program classes of §9

| class | where | defined? |
|---|---|---|
| `L` (gathering row 38) | `Survey/Gathering/TwoRobotNormalised.lean`, section `ClassL` | **yes**: `ClassL u` iff some `λ : Fin u.c → ℝ` gives the destination `own + λ(col) • (p − own)` on every view that lists one robot `(p, col)` ([Okumura2023External] §2.2: "`(1 − λ)·me.position + λ·other.position` … a function having only the colors as input"). Row 38 bound to it: `row38_classL`. Non-vacuous in the class: `row38_classL_nonvacuous` (Algorithm 3 is in `L`, `fcomUniform_classL`, and solves every instance with three colours; the one-colour idle program is in `L`, `λ = 0`, and covers a start of two distinct points). This replaces the "by inspection" of §8. |
| monotone strategies (decontamination hypercube) | — | **no**: the engine (`Assemble/GraphAgents.lean`) does not compute the contamination; the goal `decontaminationRead` quantifies it existentially, so "every run of the program is monotone" has no faithful reading on the model's programs. |
| forward-greedy (online-exploration row 20) | — | no: the variant has no model. |
| bit-optimal (scattering rows 7, 9) | — | no: the model counts no random bits. |

**Caveat on `L`.** The class constrains the destination on the views that list exactly one
other robot. With two robots these are all the views the engine produces
(`TwoFcomNative.actual_othersLights`), so the restriction is the source's; on other views the
class says nothing, and nothing in the model reads them. As in the source, the new colour is
not constrained.

## Appendix: the 285 stated rows

The columns are the family, the obligation (`obligation_lb_` dropped), the row label, the
keyword-pass tag of each precondition, and the first precondition. The row label of the
hand-reviewed rows (§4–§6) overrides the tags.

| family | obligation | label | tags | first precondition |
|---|---|---|---|---|
| `black_hole_search` | `Dobrev2006Searching_async_whiteboards_0` | c | c, c | generic algorithms without topological knowledge. |
| `black_hole_search` | `Dobrev2006Searching_async_whiteboards_1` | b-emitted | d | size-optimal generic solutions. |
| `black_hole_search` | `Dobrev2007Ring_async_ring_0` | a-handled | a-handled | at least one agent enters the black hole. |
| `black_hole_search` | `Dobrev2007Ring_async_ring_1` | c | c, c, c | Theorem 1: $(n-1)\log(n-1)+O(n)$ moves, whatever the number of agents. |
| `black_hole_search` | `Dobrev2006Searching_async_sod_0` | a-handled | a-handled | a single agent never suffices. |
| `black_hole_search` | `Dobrev2006Searching_async_map_0` | a-handled | a-handled | a single agent never suffices. |
| `black_hole_search` | `Dobrev2006Searching_tokens_map_0` | a-handled | a-handled | a single agent never suffices. |
| `black_hole_search` | `Balamohan2016Tokens_tokens_0` | c | c, c | $O(1)$ tokens. |
| `black_hole_search` | `Balamohan2016Tokens_tokens_1` | b-emitted | a-witness | teams of $(2-\varepsilon)\Delta$ agents. |
| `black_hole_search` | `DiLuna2025DynamicBHS_dynamic_ring_0` | c | c, c | fewer agents fail even when co-located with whiteboards and identifiers. |
| `black_hole_search` | `DiLuna2025DynamicBHS_dynamic_ring_1` | c | c | co-located agents, whiteboards. |
| `black_hole_search` | `Kaur2026Dynamic_dynamic_whiteboards_0` | a-handled | a-handled, c, c, c | Theorem 4.1 with $\mu = 1$: three agents co-located at a safe node of $K_3$, one node of w… |
| `black_hole_search` | `Bonnet2026Searching_emerging_ring_sync_0` | a-handled | a-handled, a-witness, c | two agents may be together only at the home base, or one appearance destroys both; one age… |
| `black_hole_search` | `Bonnet2026Searching_emerging_ring_async_0` | c | c | synchronous bound (Theorem 1), which holds with implicit termination and therefore for asy… |
| `black_hole_search` | `Bonnet2026Searching_emerging_sync_0` | c | c | ring bound (Theorem 1 of [Bonnet2026Searching]): a ring is a graph, and the bound holds ev… |
| `broadcast_agents` | `Moses2026Broadcasting_static_0` | a-witness | a-witness, a-witness | the adversary places the source agent and an ignorant agent at distance $D$. |
| `broadcast_agents` | `Das2026Broadcast_dynamic_0` | a-handled | a-witness, a-handled | the complete graph $K_n$. |
| `broadcast_agents` | `Das2026Broadcast_dynamic_ring_0` | a-handled | a-witness, a-handled | a ring with $n \ge 5$ nodes. |
| `broadcast_agents` | `Das2026Broadcast_dynamic_complete_0` | a-handled | a-handled, a-witness | with at most $n - 2$ agents two nodes are empty. |
| `broadcast_agents` | `Das2026Broadcast_dynamic_bipartite_0` | a-handled | a-witness, a-handled | the complete bipartite graph with both sides of at least three nodes. |
| `broadcast_agents` | `Das2026Broadcast_dynamic_hypercube_0` | a-witness | a-witness, a-witness | $Q_j$ with $j \ge 3$. |
| `broadcast_agents` | `Das2026Broadcast_dynamic_grid_0` | a-witness | a-witness, a-witness | an $a \times b$ grid with $a, b \ge 2$ needs $(a - 1)(b - 1) + 1$ agents; the square grid … |
| `centralised_transformations` | `Michail2019Transformation_sliding_0` | a-witness | a-witness, c | Theorem 18: transforming a ladder into a line. |
| `centralised_transformations` | `Michail2019Transformation_sliding_1` | c | c, d | Proposition 15 (arXiv version). |
| `coating_amoebots` | `Daymude2018Coating_universal_0` | a-witness | c, a-witness | Lemma 1: deterministic worst case. |
| `coating_amoebots` | `Derakhshandeh2017Coating_universal_1` | c | c | Lemma 15. |
| `coating_amoebots` | `Navarra2023Coating_silbot_0` | c | c | informal argument before Theorem 4, not a theorem. |
| `collaborative_exploration` | `Fraigniaud2006Collective_tree_silent_0` | b-emitted | c, a-witness | each agent knows only what it explored itself. |
| `collaborative_exploration` | `Kshemkalyani2019Efficient_anonymous_n_agents_0` | a-witness | a-witness | a path with all agents on one endpoint. |
| `collaborative_exploration` | `Disser2019Pebbles_anonymous_small_team_0` | c | c, c | each agent has $O((\log n)^{1-\varepsilon})$ bits. |
| `collision_free_exploration` | `Czyzowicz2017Collisionfree_map_trees_0` | a-witness | a-witness, a-witness | $n$ agents, one on every node. |
| `collision_free_exploration` | `Czyzowicz2017Collisionfree_labelled_trees_0` | c | c | a star: even with a map, $n\Delta = n(n-1)$ rounds are needed (Theorem 3.2). |
| `collision_free_exploration` | `Czyzowicz2017Collisionfree_labelled_0` | a-witness | a-witness | a star, as on trees (Theorem 3.2). |
| `collision_free_exploration` | `Bhagat2025Deterministic_anonymous_no_bound_0` | c | c, c | a ring whose ports are numbered $0, 1, 0, 1, \dots$ clockwise, with the agents started tog… |
| `collision_free_exploration` | `Bhagat2025Deterministic_two_radius_1_0` | a-witness | a-witness | any star, with the agents on two leaves: both see the same thing until one moves, and the … |
| `collision_free_exploration` | `Das2025Collisionfree_two_presence_0` | a-witness | a-witness | a path of three nodes with the agents on its ends, started together: they act alike, so th… |
| `collision_free_exploration` | `Das2025Collisionfree_two_presence_pebbles_0` | c | c | three graphs, each a 4-cycle with a chord between the two start nodes and differently numb… |
| `collision_free_exploration` | `Das2025Collisionfree_two_presence_pebbles_bipartite_0` | c | c | without pebbles the path of three nodes, which is bipartite, cannot be explored (Section 1… |
| `deciding_agents` | `Fraigniaud2017Decidability_base_0` | a-witness | c, a-witness | inherited from the single-agent setting: a configuration with one agent is a configuration… |
| `deciding_agents` | `Fraigniaud2017Decidability_single_0` | a-witness | a-witness, a-witness, c | the problem whether $G$ is a path, which a centralised algorithm decides: a lone agent tha… |
| `deciding_agents` | `Fraigniaud2017Decidability_single_size_0` | a-witness | a-witness | the problem whether $G$ is isomorphic to a given graph: two non-isomorphic graphs with the… |
| `deciding_agents` | `Izumi2022Deciding_single_whiteboards_0` | c | c, c | the problem whether $n$ is odd: an agent without memory and with $O(1)$-bit whiteboards ca… |
| `decontamination` | `Flocchini2008Hypercubes_hypercube_0` | b-emitted | d | connected monotone strategies. |
| `decontamination` | `Bar2026Monotone_dynamic_monotone_0` | a-handled | a-handled, c | Theorem 1: $n-2$ co-located agents fail on $K_{n/2,n/2}$, $n > 4$. |
| `decontamination` | `Bar2026Monotone_dynamic_monotone_1` | a-witness | c, a-witness, d | Theorem 2 and Corollary 1: $m-n+1$ co-located agents fail on a wheel with $n-1$ rim nodes,… |
| `dispersion` | `Kshemkalyani2019Efficient_base_0` | a-witness | a-witness, c, c | worst case over inputs: a path with all $k$ agents on one endpoint. |
| `dispersion` | `Augustine2018Tradeoffs_base_1` | c | c, c, c, c | deterministic. |
| `dispersion` | `Kshemkalyani2019Efficient_rooted_0` | a-witness | a-witness, c, c | worst case over inputs: a path with all $k$ agents on one endpoint. |
| `dispersion` | `Augustine2018Tradeoffs_rooted_1` | c | c, c, c, c | deterministic. |
| `dispersion` | `Kshemkalyani2019Efficient_async_0` | a-witness | a-witness, c, c, c | worst case over inputs: a path with all $k$ agents on one endpoint. |
| `dispersion` | `Augustine2018Tradeoffs_async_1` | c | c, c, c, c | deterministic. |
| `dispersion` | `Kshemkalyani2022GlobalJ_global_0` | a-witness | a-witness, c, c | worst case over inputs: a path with all $k$ agents on one endpoint. |
| `dispersion` | `Kshemkalyani2022GlobalJ_global_1` | c | c, c, c, c, c | deterministic. |
| `dispersion` | `Molla2019Randomness_more_agents_0` | d | c, c, c | all agents have the same memory bound. |
| `dispersion` | `Kshemkalyani2019Efficient_ring_0` | a-witness | a-witness, c | all $k$ agents on one node: the farthest target is $k/2$ away. |
| `dispersion` | `Augustine2018Tradeoffs_ring_1` | c | c, c, c, c | deterministic. |
| `dispersion` | `Disser2020General_tree_0` | a-witness | a-witness, c, a-witness, c | $k = n$: every node must be reached. |
| `dispersion` | `Augustine2018Tradeoffs_tree_1` | c | c, c, c, c | deterministic. |
| `dispersion` | `Disser2020General_tree_rooted_0` | a-witness | a-witness, c, a-witness, c | $k = n$: every node must be reached. |
| `dispersion` | `Augustine2018Tradeoffs_tree_rooted_1` | c | c, c, c, c | deterministic. |
| `dispersion` | `Kshemkalyani2020Grids_grid_0` | c | c, c, c | $k$ agents on one node: a grid ball of radius $r$ holds $O(r^2)$ nodes. |
| `dispersion` | `Kshemkalyani2020Grids_grid_1` | c | c, c, c, c | deterministic. |
| `dispersion` | `Kshemkalyani2020Grids_grid_oriented_0` | c | c, c, c | $k$ agents on one node: a grid ball of radius $r$ holds at most $2r^2+2r+1$ nodes. |
| `dispersion` | `Kshemkalyani2020Grids_grid_oriented_1` | c | c, c, c, c | deterministic. |
| `dispersion` | `Italiano2022Directed_directed_0` | a-witness | c, a-witness | Theorem 3: deterministic. |
| `dispersion` | `Italiano2022Directed_directed_4` | a-witness | c, a-witness, c | Theorem 6: deterministic. |
| `dispersion` | `Italiano2022Directed_directed_hop_0` | a-witness | c, a-witness, c | Theorem 3: deterministic. |
| `dispersion` | `Italiano2022Directed_directed_hop_3` | a-witness | c, a-witness, c, c | Theorem 6: deterministic. |
| `dispersion` | `Kshemkalyani2020Dynamic_dynamic_0` | a-witness | a-witness, c, c, c | $k \ge 5$. |
| `dispersion` | `Kshemkalyani2020Dynamic_dynamic_1` | a-witness | a-witness, c, c | $k \ge 5$. |
| `dispersion` | `Kshemkalyani2020Dynamic_dynamic_global_0` | a-witness | a-witness, c, c | a 1-interval connected dynamic tree with dynamic diameter $O(1)$. |
| `dispersion` | `Kshemkalyani2020Dynamic_dynamic_global_1` | c | c, c, c, c | deterministic. |
| `dispersion` | `Mondal2025DkDDynamicRing_dynamic_ring_0` | a-handled | a-witness, a-handled | rooted configuration on an $n$-node ring, static or 1-interval connected. |
| `dispersion` | `Kshemkalyani2019Efficient_anonymous_randomized_0` | a-witness | a-witness, c, c | a path with all $k$ agents on one endpoint. |
| `dispersion` | `Molla2019Randomness_anonymous_randomized_1` | d | c, c, a-witness, c | all agents have the same memory bound. |
| `dispersion` | `Kshemkalyani2019Efficient_crash_0` | a-witness | c, a-witness, c, c | fault-free bound ($f = 0$). |
| `dispersion` | `Augustine2018Tradeoffs_crash_1` | c | c, c, c, c | deterministic. |
| `dispersion` | `Kshemkalyani2020Grids_crash_grid_0` | c | c, c | $k$ agents on one node: a grid ball of radius $r$ holds $O(r^2)$ nodes. |
| `dispersion` | `Kshemkalyani2020Grids_crash_grid_1` | c | c, c, c, c | deterministic. |
| `dispersion` | `Kshemkalyani2020Grids_crash_grid_oriented_0` | c | c, c | $k$ agents on one node: a grid ball of radius $r$ holds $O(r^2)$ nodes. |
| `dispersion` | `Kshemkalyani2020Grids_crash_grid_oriented_1` | c | c, c, c, c | deterministic. |
| `dispersion` | `Kshemkalyani2019Efficient_byzantine_0` | a-witness | c, a-witness | fault-free bound ($f = 0$). |
| `dispersion` | `Augustine2018Tradeoffs_byzantine_2` | c | c, c, c, c | deterministic. |
| `dispersion` | `Molla2020WeakRing_byzantine_ring_0` | a-handled | a-handled, c | $k = n$: the ring has diameter $n/2$. |
| `dispersion` | `Augustine2018Tradeoffs_byzantine_ring_1` | a-handled | c, c, a-handled | deterministic. |
| `dispersion` | `Kshemkalyani2020Grids_byzantine_grid_0` | a-handled | a-handled, c | $k = n$: the grid has diameter $2\sqrt n$. |
| `dispersion` | `Augustine2018Tradeoffs_byzantine_grid_1` | a-handled | c, c, a-handled | deterministic. |
| `dispersion` | `Kshemkalyani2019Efficient_strong_byzantine_0` | c | c | fault-free bound ($f = 0$). |
| `dynamic_exploration` | `DiLuna2020Dynamic_ring_0` | a-handled | a-handled, c | one agent cannot explore. |
| `dynamic_exploration` | `Dobrev2020Exploration_v_1_interval_0` | a-handled | a-witness, a-handled, c | all agents start at one node (Theorem 2). |
| `evacuation` | `Czyzowicz2014Evacuating_disk_two_wireless_0` | c | c, c | deterministic. |
| `evacuation` | `Czyzowicz2020FaceToFace_disk_two_f2f_0` | c | c, c | face-to-face. |
| `evacuation` | `Czyzowicz2014Evacuating_disk_three_wireless_0` | a-witness | a-witness | three robots, wireless. |
| `evacuation` | `Czyzowicz2014Evacuating_disk_three_f2f_0` | a-witness | a-witness | three robots, face-to-face. |
| `evacuation` | `Czyzowicz2017Faulty_disk_three_crash_0` | a-witness | c, a-witness, a-witness | Theorem 3(a). |
| `evacuation` | `Czyzowicz2017Faulty_disk_three_byzantine_0` | a-witness | c, a-witness | Theorem 3(b). |
| `evacuation` | `Georgiou2022Asymmetric_disk_two_sr_0` | c | c | strictly above the wireless optimum; no explicit value. |
| `evacuation` | `Chuangpishit2020Triangles_triangle_two_f2f_0` | a-witness | a-witness | two robots, face-to-face, start at the centroid. |
| `evacuation` | `Chuangpishit2020Triangles_square_two_f2f_0` | a-witness | a-witness | two robots, face-to-face. |
| `evacuation` | `Pattanayak2018TwoExits_two_exits_f2f_0` | a-witness | a-witness, c | two robots start at the centre. |
| `evacuation` | `Pattanayak2018TwoExits_two_exits_wireless_0` | a-witness | a-witness, c | two robots start at the centre. |
| `evacuation` | `Georgiou2025WeightedDisk_disk_priority_one_0` | a-witness | c, a-witness | Theorem 1. |
| `evacuation` | `Czyzowicz2018GodSaveQueen_disk_priority_two_0` | c | c | Theorem 19. |
| `evacuation` | `Bampas2019Speeds_line_f2f_0` | c | c, c | any number of robots of maximum speed at most 1. |
| `evacuation` | `Chrobak2015GroupSearch_line_f2f_1` | c | c, c, c | Theorem 3 and Corollary 1. |
| `evacuation` | `Czyzowicz2021GroupEvacuation_line_wireless_0` | a-witness | c, a-witness, c | Section 4 (a remark). |
| `evacuation` | `Bampas2019Speeds_line_wireless_1` | a-witness | c, a-witness | Theorem 4.8 with equal speeds ($v = 1$). |
| `evacuation` | `Czyzowicz2021GroupEvacuation_line_sr_0` | c | c | Theorem 10. |
| `evacuation` | `Kupavskii2018Lower_line_crash_0` | a-witness | a-witness, c | $(k,f) = (3,1)$. |
| `evacuation` | `Brandt2020Rays_rays_junction_0` | a-witness | c, a-witness | Observation 2. |
| `evacuation` | `Chuangpishit2020Triangles_triangle_many_f2f_0` | c | c, c | Theorem 3.1. |
| `evacuation` | `Czyzowicz2015Wireless_triangle_centroid_two_wireless_0` | c | c | Theorem 2 with the start at the centroid, at distance $\sqrt3/6$ from the midpoints of the… |
| `evacuation` | `Czyzowicz2015Wireless_triangle_many_wireless_0` | c | c, c | Theorem 5. |
| `evacuation` | `Czyzowicz2015Wireless_square_many_wireless_0` | c | c, c | Theorem 9. |
| `evacuation` | `Georgiou2025WeightedDisk_disk_weighted_wireless_0` | a-witness | c, a-witness | Lemma 7 (arXiv numbering). |
| `exploration_luminous` | `Ooshita2022Ring_ring_fsync_perpetual_0` | c | c, c | one robot sees nobody, so its snapshot is symmetric and the adversary chooses its directio… |
| `exploration_luminous` | `Ooshita2022Ring_ring_fsync_perpetual_1` | a-handled | a-handled, a-handled | two robots, $n \ge 6$ (Lemma 6). |
| `exploration_luminous` | `Ooshita2022Ring_ring_fsync_stop_0` | a-handled | c, a-handled | two robots, any number of colours (Theorem 8). |
| `exploration_luminous` | `Datta2013Local_ring_fsync_stop_1` | a-handled | a-handled | three or four oblivious robots on rings with $n > 7$ (Theorem 3.2). |
| `exploration_luminous` | `Ooshita2022Ring_ring_async_perpetual_0` | a-handled | c, a-handled | two robots, any number of colours, $n \ge 6$, proved under SSYNC (Theorem 12). |
| `exploration_luminous` | `Ooshita2022Ring_ring_async_stop_0` | a-witness | c, a-witness | three robots, any number of colours, proved under SSYNC (Theorem 15). |
| `exploration_luminous` | `Nagahama2023Ring_ring_async_perpetual_phi2_0` | c | c, c | one robot: when it sees nobody its snapshot is symmetric and the scheduler chooses the dir… |
| `exploration_luminous` | `Nagahama2023Ring_ring_async_perpetual_phi2_1` | a-handled | c, a-handled | two robots of the same colour on a ring of $n \ge 2\varphi + 4$ nodes, even under FSYNC (L… |
| `exploration_luminous` | `Nagahama2023Ring_ring_async_stop_phi2_0` | a-handled | c, a-handled | two robots, any $\varphi$, even with infinitely many colours, under FSYNC (hence ASYNC) (T… |
| `exploration_luminous` | `Datta2013Local_ring_oblivious_fsync_stop_0` | a-handled | a-handled, a-witness | $n > 7$, $2 \le k < 5$, deterministic (Theorem 3.2). |
| `exploration_luminous` | `Datta2013Local_ring_oblivious_async_stop_0` | c | c | $1 \le k < n$, $n > 1$, deterministic, proved under SSYNC (Theorem 3.1, Corollary 3.2). |
| `exploration_luminous` | `Bramas2023Chirality_grid_fsync_perpetual_chirality_0` | a-handled | a-handled, c | one robot, any finite $\varphi$ and colours (Theorem 1). |
| `exploration_luminous` | `Bramas2023Chirality_grid_fsync_perpetual_chirality_1` | a-handled | a-handled, a-handled | two robots with two colours and $\varphi = 1$ (Theorem 3). |
| `exploration_luminous` | `Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_0` | a-handled | a-handled | one robot, any finite $\varphi$ (Theorem 1). |
| `exploration_luminous` | `Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_1` | a-handled | a-handled | two robots with one colour, any finite $\varphi$ (Theorem 2). |
| `exploration_luminous` | `Rauch2021Chirality_grid_fsync_perpetual_0` | a-handled | a-handled, c, c | two robots with $\varphi = 1$ and any finite number of colours (Theorem 1), on a large eno… |
| `exploration_luminous` | `Bramas2026AsyncGrid_grid_async_perpetual_chirality_0` | c | c, c, c | any number of robots and colours, even with common chirality (Theorem 2). |
| `exploration_luminous` | `Bramas2023Chirality_grid_async_perpetual_chirality_phi2_0` | c | c | one robot, any finite $\varphi$ (Theorem 1); FSYNC bound. |
| `exploration_luminous` | `Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1` | c | c | three oblivious robots, $\varphi = 2$, even with chirality (Theorem 3). |
| `exploration_luminous` | `Rauch2021Chirality_grid_async_perpetual_phi2_0` | c | c, c | two robots without chirality, any finite number of colours, under FSYNC (hence ASYNC). |
| `exploration_luminous` | `Bramas2026AsyncGrid_grid_async_perpetual_phi2_1` | c | c | three oblivious robots, $\varphi = 2$ (Theorem 3). |
| `exploration_luminous` | `Rauch2021Chirality_grid_async_perpetual_phi3_0` | c | c, c | two robots without chirality, any finite number of colours, under FSYNC (hence ASYNC). |
| `exploration_luminous` | `Bramas2023Chirality_grid_fsync_stop_chirality_0` | c | c | one robot (perpetual-exploration bound that also holds for terminating exploration [Nagaha… |
| `exploration_luminous` | `Bramas2023Chirality_grid_fsync_stop_chirality_1` | a-handled | a-handled | two robots with two colours and $\varphi = 1$ cannot explore perpetually; the proof shows … |
| `exploration_luminous` | `Bramas2023Chirality_grid_fsync_stop_0` | c | c | one robot (perpetual-exploration bound that also holds for terminating exploration [Nagaha… |
| `exploration_luminous` | `Bramas2023Chirality_grid_fsync_stop_chirality_phi2_0` | c | c | one robot (perpetual-exploration bound that also holds for terminating exploration [Nagaha… |
| `exploration_luminous` | `Bramas2023Chirality_grid_fsync_stop_chirality_phi2_1` | a-handled | a-handled | two robots with one colour, any finite $\varphi$ (Theorem 2, applied to terminating explor… |
| `exploration_luminous` | `Bramas2023Chirality_grid_fsync_stop_phi2_0` | c | c | one robot (perpetual-exploration bound that also holds for terminating exploration [Nagaha… |
| `exploration_luminous` | `Nagahama2022Grid_grid_async_stop_chirality_0` | a-witness | c, a-witness, c | two robots, $\varphi = 1$, any number of colours, with or without chirality, under SSYNC (… |
| `exploration_luminous` | `Nagahama2022Grid_grid_async_stop_0` | a-witness | c, a-witness, c | two robots, $\varphi = 1$, any number of colours, with or without chirality, under SSYNC (… |
| `exploration_luminous` | `Bramas2023Chirality_grid_async_stop_chirality_phi2_0` | c | c | one robot (perpetual-exploration bound that also holds for terminating exploration [Nagaha… |
| `exploration_luminous` | `Bramas2023Chirality_grid_async_stop_chirality_phi2_1` | a-handled | a-handled | two robots with one colour, any finite $\varphi$ (Theorem 2, applied to terminating explor… |
| `exploration_luminous` | `Bramas2023Chirality_grid_async_stop_phi2_0` | c | c | one robot (perpetual-exploration bound that also holds for terminating exploration [Nagaha… |
| `exploration_luminous` | `Darwich2023Torus_torus_fsync_perpetual_chirality_0` | a-handled | c, a-handled | two robots, any finite colours and $\varphi$, even with chirality (Theorem 1). |
| `exploration_luminous` | `Darwich2023Torus_torus_fsync_perpetual_chirality_1` | c | c | three oblivious robots, any finite $\varphi$ (Theorem 2). |
| `exploration_luminous` | `Darwich2023Torus_torus_fsync_perpetual_0` | c | c | two robots, even with chirality (Theorem 1). |
| `exploration_luminous` | `Darwich2023Torus_torus_fsync_perpetual_1` | c | c | three oblivious robots (Theorem 2). |
| `exploration_luminous` | `Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_0` | a-handled | a-handled | two robots (Theorem 1). |
| `exploration_luminous` | `Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_1` | c | c | three oblivious robots, any finite $\varphi$ (Theorem 2). |
| `exploration_luminous` | `Darwich2023Torus_torus_fsync_perpetual_phi2_0` | a-handled | a-handled | two robots (Theorem 1). |
| `exploration_luminous` | `Das2025Triangular_triangular_fsync_perpetual_0` | a-witness | c, a-witness, c | one robot, any number of colours and any finite $\varphi$ (Theorem 3.1). |
| `exploration_luminous` | `Das2025Triangular_triangular_fsync_perpetual_1` | c | c, c, c | two oblivious robots with $\varphi = 2$, hence also with $\varphi = 1$ (Theorem 3.2). |
| `exploration_luminous` | `Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0` | c | c, c | one robot, any number of colours and any finite $\varphi$ (Theorem 3.1). |
| `exploration_recolourable` | `Hiraoka2026Block_recolourable_0` | a-witness | a-witness, c, c, a-witness | no single rule with at most three colours explores every subcubic pseudotree (graphs with … |
| `exploration_recolourable` | `Bojko2022Dual_recolourable_1` | c | c | trivial: any agent must visit all $n$ nodes (stated for trees in [Bojko2022Dual]). |
| `exploration_recolourable` | `Hiraoka2026Block_recolourable_cactus_0` | a-witness | a-witness, c | subcubic pseudotrees, which are cacti (Theorem 13). |
| `exploration_recolourable` | `Bojko2022Dual_recolourable_cactus_1` | c | c | trivial: any agent must visit all $n$ nodes (stated for trees in [Bojko2022Dual]). |
| `exploration_recolourable` | `Hiraoka2026Block_recolourable_trees_0` | a-witness | a-witness, c | the path $P_3$ on three nodes, every start node (Lemma 4). |
| `exploration_recolourable` | `Bojko2022Dual_recolourable_trees_1` | c | c | trivial: any agent must visit all $n$ nodes (stated for trees in [Bojko2022Dual]). |
| `exploration_recolourable` | `Bockenhauer2023Inports_once_0` | a-check | c, c, c | uniform algorithm: it must explore all graphs, $n$ unknown (Theorem 4; stated as $n-1$ wit… |
| `exploration_recolourable` | `Bockenhauer2023Inports_once_known_n_0` | a-check | c, c | Theorem 6 (stated as $n-3$ without $c_0$). |
| `exploration_recolourable` | `Bockenhauer2023Inports_once_trees_0` | a-witness | a-witness, c | the path on seven nodes started at an end (Theorem 2; stated as 3 without $c_0$). |
| `exploration_recolourable` | `Menc2017Rotor_rotor_router_1` | b-open | c, c, a-witness | any oblivious agent without the entry port, even with unbounded node memory (Theorem 2.3). |
| `exploration_recolourable` | `Cohen2008Label_label_guided_0` | c | c, c | with one colour the labels carry nothing, and no finite automaton explores all graphs [Fra… |
| `exploration_recolourable` | `Bojko2022Dual_label_guided_1` | c | c | trivial: any agent must visit all $n$ nodes (stated for trees in [Bojko2022Dual]). |
| `exploration_recolourable` | `Cohen2008Label_label_guided_oblivious_0` | a-check | a-handled, c, c | for every $\Delta > 4$ and every one-state agent with at most $\lfloor\log\Delta\rfloor - \dots$ |
| `exploration` | `Fraigniaud2005Automaton_perpetual_0` | c | c, d, c | deterministic agent, no knowledge of the graph. |
| `exploration` | `Dieudonne2012Tokens_stop_0` | a-witness | c, c, a-witness | deterministic agent, no upper bound on $n$, no marking of nodes. |
| `exploration` | `Dieudonne2012Tokens_stop_1` | c | c | same conditions as for time. |
| `exploration` | `Fraigniaud2006Reduced_one_pebble_0` | c | c, c, c | deterministic agent with one pebble that starts on the agent's start node. |
| `exploration` | `Disser2019Pebbles_pebbles_0` | b-open | c, c, c | for any agent with $O((\log n)^{1-\varepsilon})$ bits. |
| `exploration` | `Diks2004Tree_trees_perpetual_0` | a-witness | a-witness, c | trees of maximum degree $\Delta$. |
| `exploration` | `Diks2004Tree_trees_stop_0` | a-witness | a-witness, c, c | bounded-degree trees built from paths. |
| `exploration` | `Diks2004Tree_trees_return_0` | a-witness | a-witness, c, c | every $n$-node tree. |
| `exploration` | `Czyzowicz2012Periodic_designer_ports_0` | a-witness | c, c, a-witness | any agent, whatever its memory: on a tree every edge is traversed in both directions. |
| `exploration` | `Erlebach2021Temporal_temporal_offline_0` | a-witness | a-witness, c | an explicit family of always-connected temporal graphs. |
| `exploration` | `Carnevale2026Hiding_temporal_offline_1` | a-witness | a-witness, c, c | underlying graph (the union of all snapshots) of maximum degree at most $\Delta$, for $\De… |
| `exploration` | `Sudo2026Tight_dynamic_labelled_0` | a-witness | c, c, a-witness, a-witness | deterministic agent that sees only its own node (KT$_0$); $n$ large enough and $n \le m \l… |
| `exploration` | `Sudo2026Tight_dynamic_labelled_2` | a-witness | c, c, a-witness | with 1-hop view (KT$_1$); deterministic agent. |
| `gathering_graphs` | `Dieudonne2016Anonymous_anonymous_0` | c | c | gathering with detection by a universal algorithm when no bound on $n$ is known. |
| `gathering_graphs` | `Hirose2025SelfStabilizing_weak_byzantine_1` | c | c, c, c | no global knowledge: none of $n$, $k$, $f$ and the length of the largest label of a good a… |
| `gathering_oblivious_graphs` | `Navarra2025Oblivious_ring_rr_0` | a-witness | a-witness, c, c | $k \ge 3$ robots whose occupied nodes are exactly two adjacent nodes, three consecutive no… |
| `gathering_oblivious_graphs` | `Navarra2025Oblivious_ring_rr_1` | a-witness | a-witness, a-witness, a-witness | a solvable start with $n-1$ occupied nodes, $n \ge 6$: every node is at distance at least … |
| `gathering_oblivious_graphs` | `Navarra2025Oblivious_ring_rr_distinct_0` | a-handled | a-handled, a-witness, a-witness | three robots on three consecutive nodes, for every $n$ (Theorem III.2). |
| `gathering_oblivious_graphs` | `Navarra2025Oblivious_ring_rr_distinct_1` | c | c, d | the fully occupied ring with $n \ge 6$: whatever the gathering node, some robot is at dist… |
| `gathering_oblivious_graphs` | `Navarra2025Oblivious_ring_sequential_0` | a-witness | a-witness, c | $k \ge 3$ (Theorem III.1). |
| `gathering_oblivious_graphs` | `Klasing2008Ring_ring_async_weak_0` | a-witness | a-witness, a-witness, c | periodic starts (Theorem 3.1). |
| `gathering_oblivious_graphs` | `Klasing2008Ring_ring_async_weak_1` | a-check | a-handled | $k = 2$, from a start at odd distance (Proposition 2.1). |
| `gathering_oblivious_graphs` | `Cicerone2025Gathering_hypercube_rr_0` | a-witness | a-witness, a-witness, c | starts whose occupied nodes are two adjacent nodes or all $n$ nodes (Theorem 1, for every … |
| `gathering_oblivious_graphs` | `Cicerone2025Gathering_hypercube_rr_1` | a-witness | a-witness | two robots at distance $D = \log n$ must meet, and each moves at most one edge per epoch (… |
| `gathering_oblivious_graphs` | `Cicerone2025Gathering_infinite_grid_rr_0` | a-witness | a-witness, a-witness | two adjacent occupied nodes (Theorem 1). |
| `gathering_oblivious_graphs` | `DAngelo2016Gathering_tree_async_blind_0` | a-witness | a-witness, a-witness | a tree with two centres such that removing the edge between them leaves two subtrees that … |
| `gathering_oblivious_graphs` | `Cicerone2025Gathering_complete_rr_0` | a-witness | a-witness, c, c | every start with at least two occupied nodes (Theorem 2). |
| `gathering_oblivious_graphs` | `Cicerone2021Gathering_complete_fsync_strong_0` | a-witness | a-witness, a-witness, c | every start with $k = n$, and every start in which the least prime factor $p$ of $k$ is at… |
| `gathering_oblivious_graphs` | `Cicerone2021Gathering_complete_fsync_strong_1` | a-witness | a-witness, c, a-witness | a complete graph with $F_{\ell+1}$ nodes and $k = F_\ell$ robots, $F_\ell$ a Fibonacci num… |
| `gathering` | `Prencipe2007Impossibility_no_multiplicity_0` | a-witness | c, a-witness, c, c | Theorem 2: deterministic oblivious robots, no multiplicity detection. |
| `gathering` | `Flocchini2016Constant_two_ssync_0` | a-handled | a-handled, c, c | $n = 2$, oblivious. |
| `gathering` | `Asahiro2025MAS_homonymous_0` | c | c, c | with one identifier (anonymous robots). |
| `gathering` | `Pattanayak2019Crash_crash_0` | b-open | c, c | from a configuration with more than one multiplicity, no wait-free deterministic algorithm… |
| `gathering` | `Agmon2006Fault_byzantine_ssync_0` | a-handled | a-handled, d, c, c | $n = 3$, $f = 1$ (Theorem 4.4); proved for SSYNC, hence also for ASYNC, which is what the … |
| `gathering` | `Flocchini2005Limited_limited_compass_0` | a-witness | a-witness, a-witness, c | if the initial distance graph is disconnected (Lemma 4.7). |
| `gathering` | `Viglietta2013Rendezvous_two_lights_0` | c | c | Proposition 1.1: one colour is an oblivious robot, which cannot meet in SSYNC already with… |
| `gathering` | `Otaka2026TwoState_two_fcom_ssync_0` | c | c, c | Theorem 1: 2 colours are impossible for external lights, for every $n \ge 2$. |
| `gathering` | `Okumura2023External_two_fcom_ssync_1` | b-emitted | c | Theorem 8: for colour-only (class L) algorithms, rigid SSYNC. |
| `gathering` | `Otaka2026TwoState_two_fcom_0` | c | c | SSYNC bound (Theorem 1), hence also in ASYNC. |
| `gathering` | `Otaka2026TwoState_two_fcom_rigid_0` | c | c | SSYNC bound (Theorem 1), hence also in ASYNC. |
| `gathering` | `Otaka2026TwoState_two_fsta_0` | c | c, c | Theorem 1: 2 colours are impossible, for every $n \ge 2$. |
| `gathering` | `Otaka2026TwoState_two_fsta_rigid_0` | c | c | Theorem 1: 2 colours are impossible. |
| `gathering` | `Otaka2026TwoState_two_fsta_async_0` | c | c | SSYNC bound (Theorem 1), hence also in ASYNC. |
| `gathering` | `Bramas2023Indulgent_two_lights_crash_0` | c | c, c | Theorem 1: SSYNC. |
| `gathering` | `Prencipe2007Impossibility_lights_ssync_0` | c | c | oblivious robots without multiplicity detection cannot gather in SSYNC (one colour). |
| `gathering` | `Prencipe2007Impossibility_lights_async_0` | c | c | inherited: one colour is an oblivious robot. |
| `gathering` | `Suzuki1999Formation_lights_ssync_selfstab_0` | a-witness | a-witness, c | $n = 2$: two oblivious robots at distinct points cannot gather in SSYNC (Theorem 3.1 of [S… |
| `gathering` | `Otaka2026TwoState_fcom_ssync_0` | c | c, c | Theorem 2(1). |
| `gathering` | `Otaka2026TwoState_fsta_ssync_0` | c | c | Theorem 1: 2 colours are impossible without restrictions on the start. |
| `gathering` | `Terai2023Gathering_fcom_sequential_0` | c | c | oblivious robots cannot gather under this scheduler. |
| `hybrid_shape_formation` | `Gmyr2020Tile_planar_0` | a-witness | a-witness, a-witness | line formation from an initial configuration of diameter $O(\sqrt n)$: a constant fraction… |
| `hybrid_shape_formation` | `Gmyr2020Tile_planar_1` | a-witness | a-witness, c, a-witness | the agent must stop on a safely removable tile (one whose removal keeps the structure conn… |
| `k_grouping` | `Efrima2009Partition_no_compass_0` | a-check | a-witness, a-witness, c, a-witness | Proposition 3.3: deterministic, $k > 1$. |
| `leader_election_amoebots` | `Bazzi2019Stationary_stationary_chirality_0` | a-witness | c, a-witness, c, c | Section 5.3: deterministic, stationary algorithms. |
| `leader_election_amoebots` | `Chalopin2026Stationary_stationary_direction_0` | a-witness | c, a-witness, c, c, c | Theorem 1: deterministic algorithms. |
| `leader_election_plane` | `Dieudonne2013Geoleader_disoriented_0` | a-handled | a-handled, a-witness | $n = 2$. |
| `linear_search` | `BaezaYates1993Searching_line_0` | a-witness | c, c, a-witness | deterministic. |
| `linear_search` | `Kao1996Randomized_line_randomized_0` | a-witness | c, c, c, a-witness | expected competitive ratio. |
| `linear_search` | `Kupavskii2018Lower_line_byzantine_0` | a-witness | a-witness, c | $k = 3$, $f = 1$. |
| `moving_target_search` | `Coleman2022Line_line_one_toward_distance_0` | a-witness | a-witness, a-witness | a slow target ($u = \varepsilon/3$) placed on the side opposite to the first of the points… |
| `moving_target_search` | `Jawhar2026Linear_line_two_f2f_toward_distance_0` | a-witness | c, a-witness | Theorem 4.4. |
| `moving_target_search` | `Jawhar2025Linear_line_two_sr_toward_distance_0` | c | c | Theorem 5. |
| `moving_target_search` | `Jawhar2026Capturing_rays_two_sr_away_speed_0` | a-witness | c, c, a-witness | Lemma 4.1. |
| `moving_target_search` | `Jawhar2026Capturing_rays_two_sr_away_distance_0` | c | c, c | Lemma 4.1. |
| `mutual_visibility` | `DiLuna2017Mutual_lights_0` | c | c | Section 7: one colour does not suffice when $n$ is unknown and robots must terminate. |
| `mutual_visibility` | `DiLuna2017Mutual_lights_ssync_nonrigid_0` | c | c | Section 7: one colour does not suffice when $n$ is unknown and robots must terminate. |
| `mutual_visibility` | `DiLuna2017Mutual_fsta_ssync_0` | c | c | inherited: a robot with one state is oblivious, and one colour does not suffice when $n$ i… |
| `mutual_visibility` | `DiLuna2017Mutual_lights_async_time_0` | c | c | Section 7: one colour does not suffice when $n$ is unknown and robots must terminate. |
| `mutual_visibility` | `Sharma2021Constant_lights_async_time_1` | c | c | at least one epoch. |
| `mutual_visibility` | `DiLuna2017Mutual_lights_async_one_axis_0` | c | c | Section 7: one colour does not suffice when $n$ is unknown and robots must terminate. |
| `mutual_visibility` | `Alsaedi2022Fat_fat_fsync_0` | a-witness | c, a-witness | inherited from point robots (a lower bound for point robots holds for fat ones). |
| `mutual_visibility` | `DiLuna2017Mutual_crash_one_axis_0` | c | c | fault-free bound (no robot crashes): one colour does not suffice when $n$ is unknown and r… |
| `mutual_visibility` | `DiLuna2017Mutual_crash_ssync_0` | c | c | fault-free bound (no robot faulty): one colour does not suffice when $n$ is unknown and ro… |
| `mutual_visibility` | `Aljohani2018Faults_byzantine_0` | a-handled | a-handled | $n = 3$ with one Byzantine robot. |
| `oblivious_exploration` | `Devismes2013Probabilistic_ring_0` | a-handled | a-handled, c, c, a-handled | $k \le 3$ and every $n > k$ (Corollary 2 of the 2009 report). |
| `oblivious_exploration` | `Lamani2010Ring_ring_1` | a-handled | a-handled, a-witness, c, a-witness | $k = 4$ and even $n$, deterministic (Lemma 1). |
| `oblivious_exploration` | `Flocchini2013Ring_ring_2` | a-handled | a-handled, a-witness, c, c | $k$ divides $n$, $k < n$ (Lemma 2.1). |
| `oblivious_exploration` | `Flocchini2013Ring_ring_3` | c | c, c | for infinitely many $n$: $n = \mathrm{lcm}(1, \dots, m)$, which every $k \le m$ divides (T… |
| `oblivious_exploration` | `Lamani2010Ring_ring_4` | c | c | each of the $n - k$ initially empty nodes must be entered by some robot; stated as trivial… |
| `oblivious_exploration` | `Devismes2013Probabilistic_ring_ssync_0` | c | c | $k \le 3$, every $n > k$, even for probabilistic algorithms (Corollary 2 of the 2009 repor… |
| `oblivious_exploration` | `Lamani2010Ring_ring_ssync_1` | a-handled | a-handled, a-witness | even $n$, $k = 4$ (Lemma 1). |
| `oblivious_exploration` | `Flocchini2013Ring_ring_ssync_2` | a-handled | a-handled, a-witness, c | $k$ divides $n$, $k < n$ (Lemma 2.1). |
| `oblivious_exploration` | `Flocchini2013Ring_ring_ssync_3` | c | c | for infinitely many $n$ (Theorem 4.1); consequence of the $k \mid n$ impossibility, which … |
| `oblivious_exploration` | `Devismes2013Probabilistic_ring_randomized_ssync_0` | a-handled | a-handled, a-handled | $k \le 3$, every $n > k$ (Corollary 2 of the 2009 report). |
| `oblivious_exploration` | `Blin2010Exclusive_ring_exclusive_perpetual_0` | a-handled | a-handled, a-witness | $k \le 2$, $n \ge 3$: one robot (Lemma 12) and two robots (Corollary 1) in the 2010 report… |
| `oblivious_exploration` | `Blin2010Exclusive_ring_exclusive_perpetual_1` | a-handled | a-handled, a-handled | $k = 3$ and $n < 10$ (Theorem 1); in the 2010 report the proof is given for $n = 4, 5$, th… |
| `oblivious_exploration` | `Ilcinkas2019Exploration_ring_exclusive_perpetual_2` | a-handled | a-handled, a-witness, c | $k$ divides $n$ and $k < n/2$, $n \ge 3$ (Lemma 1 of the survey, inspired by Lemma 2.1 of … |
| `oblivious_exploration` | `Devismes2012Grid_grid_0` | c | c | grids with at least 3 nodes, deterministic or probabilistic. |
| `online_exploration` | `Baligacs2026Lower_general_0` | c | c, c, c | deterministic algorithms; the adversary builds the graph as the agent explores it. |
| `online_exploration` | `Baligacs2026Lower_minor_free_0` | c | c, c | planar bound: holds for every non-planar excluded minor $H$, since planar graphs have only… |
| `online_exploration` | `Baligacs2026Lower_planar_0` | a-witness | c, a-witness | deterministic algorithms. |
| `online_exploration` | `Miyazaki2009Restricted_cycles_0` | a-witness | c, a-witness | deterministic algorithms. |
| `online_exploration` | `Baligacs2026Randomization_cycles_randomized_0` | a-witness | c, a-witness | any randomized algorithm, against an adversary that fixes the cycle in advance (oblivious)… |
| `online_exploration` | `Baligacs2026Randomization_cycles_randomized_1` | b-emitted | a-witness | only for forward-greedy algorithms: those that cross the edge ahead whenever its weight $b… |
| `pattern_formation` | `Bose2021Opaque_opaque_oblivious_compass_0` | c | c, c | Theorem 1: oblivious opaque point robots, ASYNC. |
| `pattern_sequences` | `Das2020Luminous_lights_async_1` | a-witness | a-witness | Theorem 2: sequences that violate the paper's symmetry conditions. |
| `rendezvous` | `Dessmark2006Deterministic_labelled_0` | a-witness | a-witness, c | Theorem 4.4: for all $n$ and all pairs of labels, a regular graph made of two cliques of $… |
| `rendezvous` | `Czyzowicz2012Forget_anonymous_0` | a-witness | a-witness, c | rings. |
| `ring_deployment` | `Flocchini2008Deployment_oriented_0` | a-witness | a-witness | exact deployment without orientation, even semi-synchronous. |
| `scattering_amoebots` | `Navarra2025Scattering_silbot_0` | a-witness | c, d, c, a-witness | Theorem 4: deterministic, 1-hop view, no common direction and no chirality. |
| `scattering` | `Dieudonne2009Scatter_ssync_randomized_0` | c | c, d | deterministic algorithms. |
| `scattering` | `Bramas2017RandomBit_weak_multiplicity_1` | b-emitted | c | Theorem 4.5: only for algorithms that use the optimal number of random bits. |
| `scattering` | `Izumi2018Connectivity_limited_0` | c | c | any algorithm, some configurations. |
| `shape_formation_amoebots` | `DiLuna2020Shape_deterministic_0` | a-witness | a-witness | some initial configurations and shapes. |
| `shape_formation_amoebots` | `Derakhshandeh2016Universal_universal_0` | a-witness | a-witness | when the shape differs from the initial configuration. |
| `shape_formation_amoebots` | `Derakhshandeh2015Leader_silbot_line_0` | a-witness | a-witness, c | Lemma 7: a compact start of diameter at most $2\sqrt n+2$ must become a line. |
| `treasure_hunt` | `Ayoubi2026Online_dynamic_0` | a-witness | a-witness, c, c | Theorem 1: vertex-permuted rings, so it holds in every class of dynamic graphs that contai… |
| `uniform_circle_formation` | `Flocchini2017Uniform_async_0` | a-witness | a-witness | if two robots start at the same point. |
| `uniform_circle_formation` | `Feletti2024Optimal_opaque_lights_0` | c | c | trivial: at least one epoch. |
| `uniform_deployment_graphs` | `Shibata2018Uniform_static_ring_0` | c | c | as reported by [Shibata2022Almost] (Section 2 and Table 1); not read. |
| `uniform_deployment_graphs` | `Shibata2018Uniform_static_ring_1` | c | c | as reported by [Shibata2022Almost]; not read. |
| `uniform_deployment_graphs` | `Shibata2022Almost_dynamic_ring_almost_0` | a-witness | a-witness, a-witness | when $k \le pn$ for a constant $p < 1$ (Theorem 3). |
| `uniform_deployment_graphs` | `Shibata2022Almost_dynamic_ring_almost_1` | a-witness | c, a-witness | Theorem 2. |
| `universal_pattern_formation` | `Flocchini2026Universal_sequential_0` | c | c | under FSYNC, even with strong extra capabilities. |
