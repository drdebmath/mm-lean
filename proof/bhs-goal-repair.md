# The goal repair of black hole search: the covering walk for asynchronous agents without a map (10 November 2026)

Serial fix lane. This carries out recommendation (c1) of `proof/bhs-goal-repair-audit.md` (§3.3,
§4.1, steps 1–9). The goal `Solved` (every survivor reports a port path to the black hole) stays
for every variant except the two in which the agents are asynchronous, know only `n`, and the
graph is arbitrary: `async-whiteboards` and `tokens`. In those two, a survivor must stop with a
**covering walk**. Theorem U (`proof/bhs-ignorance-repair.md` §1.4, §5.1), now proved in Lean, is
the reason.

## 0. Status in one place

| item | status |
|---|---|
| Split of the goal by variant | **done**: `Assemble.BlackHole.coverGoal` (`true` exactly for `async` / `none` / `arbitrary`) |
| Covering-walk definition, uniqueness lemma | **done**: `BlackHoleModel.CoversSafe`, `coversSafe_decodes` |
| Generic `lemma2_1`, `transfer`, `theorem3_4` | **done**: `lemma2_1_by`, `transfer_by`, `Dobrev2006Searching.theorem3_4_by`; the old theorems are one-line instances, with unchanged statements |
| The one proved row that read the changed goal, `lb_Dobrev2006Searching_async_whiteboards_0` | **re-proved over the covering goal**, with a new non-vacuity witness (the covering-walk triangle protocol); still PROVED, not downgraded |
| The other proved rows | statements and proofs unchanged; the full build passes |
| Theorem U (old goal) | **ported**: `Papers/BlackHoleNoLinkCertificate.lean`, `no_protocol_knows_a_link`; not a row |
| Ignorance-R | not ported (a later task); the exact statement it must prove is in §6 |
| Full build `LEAN_NUM_THREADS=3 lake build` | **passes** (9 794 jobs, twice: before and after a final docstring edit) |
| `lake env lean scripts/audit_axioms.lean` | **0** non-standard axioms among 45 309 theorems |
| Tracker row classes (`site/build_progress.py`) | 19 proved, 2 restricted, 5 vacuous, 24 stated: unchanged |

## 1. Old and new definitions

### 1.1 Old (unchanged, still the goal of seven assembled variants)

```lean
def Solved (N : Net V D) (b : V) (c : Config V S W D k) : Prop :=
  (∃ i, Alive c i) ∧
  ∀ i, Alive c i → ∃ out, c.status i = .done out ∧ follow N (c.pos i) out = some b
def Solves (G) (h b) (P) (k) : Prop :=
  0 < k ∧ ∀ σ, Fair σ → ∃ T, Solved (net G) b (run (net G) b h P σ T)
```

### 1.2 New (`Papers/BlackHoleModel.lean`)

```lean
/-- the goal read through an output criterion -/
def SolvedBy (Ok : V → V → List (Fin D) → Prop) (b : V) (c : Config V S W D k) : Prop :=
  (∃ i, Alive c i) ∧ ∀ i, Alive c i → ∃ out, c.status i = .done out ∧ Ok b (c.pos i) out
def Decodes (Ok : V → V → List (Fin D) → Prop) : Prop :=
  ∀ u v x out, Ok u x out → Ok v x out → u = v
def Reaches (N : Net V D) (b x : V) (out : List (Fin D)) : Prop := follow N x out = some b
-- solved_iff_solvedBy : Solved N b c ↔ SolvedBy (Reaches N) b c      (Iff.rfl)
-- reaches_decodes : Decodes (Reaches N)

def trace (N : Net V D) : V → List (Fin D) → Option (List V)
  | x, [] => some [x]
  | x, p :: ps => if p.val < N.degree x then (trace N (N.nbr x p) ps).map (List.cons x) else none
/-- the covering walk -/
def CoversSafe (N : Net V D) (b x : V) (out : List (Fin D)) : Prop :=
  ∃ w, trace N x out = some w ∧ b ∉ w ∧ ∀ y, y ≠ b → y ∈ w
lemma coversSafe_decodes (N : Net V D) : Decodes (CoversSafe N)   -- the uniqueness lemma

def SolvedCover (N : Net V D) (b : V) (c : Config V S W D k) : Prop :=
  (∃ i, Alive c i) ∧
  ∀ i, Alive c i → ∃ out, c.status i = .done out ∧ CoversSafe N b (c.pos i) out
def SolvesCover (G) (h b) (P) (k) : Prop :=
  0 < k ∧ ∀ σ, Fair σ → ∃ T, SolvedCover (net G) b (run (net G) b h P σ T)
def SolvesBy (Ok : Net V D → V → V → List (Fin D) → Prop) (G) (h b) (P) (k) : Prop :=
  0 < k ∧ ∀ σ, Fair σ → ∃ T, SolvedBy (Ok (net G)) b (run (net G) b h P σ T)
-- FailsBy, FailsCover, not_solvesBy_of_failsBy, not_solvesBy_zero, not_solvesCover_of_fails,
-- not_solvesCover_zero; solves_iff_solvesBy, solvesCover_iff_solvesBy, solvedCover_iff_solvedBy (Iff.rfl)
```

The flag in the assembler (`Assemble/BlackHole.lean`):

```lean
def coverGoal (axes : BlackHoleAxes) : Bool :=
  match axes.timing, axes.knowledge, axes.topology with
  | .async, .none, .arbitrary => true
  | _, _, _ => false
def SolvesWith : (tm : Timing) → Bool → … → Prop
  | .async, false, … => Solves G h b P k
  | .async, true,  … => SolvesCover G h b P k
  | .sync,  _,     … => SSolves G h b P k
-- CostBoundWith: the same split (`SolvedCover … ∧ movesBefore … ≤ m` in the `.async, true` case);
-- EventualSolves, EventualCostBound get the flag too (asynchronous emergence is not assembled);
-- SolvesAt and CostBound pass `coverGoal axes`.
```

### 1.3 Corrections to the audit's candidate definitions

* **Renamed `Covers` to `CoversSafe`.** The audit's name clashes with `Formalization.Covers`
  (`Formalization/TeamFromInstance.lean`) in every file that opens both namespaces (`unfold Covers`
  was ambiguous in `GeneratedWhiteboards.lean`). The definition itself is the audit's, unchanged.
* The definitions are otherwise as the audit proposed, and they compile. They are not degenerate:
  `CoversSafe` decodes uniquely (`coversSafe_decodes`: if `u ≠ v`, a walk that covers for `u`
  contains `v`, and one that covers for `v` does not, and `trace` is a function). The triangle
  meets the goal (`triangleCover_solves`). The disjunction "path or walk" is **not** used.
* The flag is a `Bool` argument after the timing. `coverGoal axes` reduces by `rfl` for every
  generated axis value, so the `change`/`show` goals in `Generated*.lean` still elaborate (§4).

## 2. Per file: what changed

| file | change |
|---|---|
| `Papers/BlackHoleModel.lean` | §1.2. Generic `not_solvedBy_of_wrong_done`, `lemma2_1_by` (hypothesis `Decodes Ok`) and `transfer_by` (criteria `Ok₁`, `Ok₂`): the old proofs with `SolvedBy` in place of `Solved`. `not_solved_of_wrong_done`, `lemma2_1` and `transfer` are re-derived in one line each, with identical statements. Cover instances `not_solvedCover_of_wrong_done` and `lemma2_1_cover`. The triangle with the covering output: `triangleCoverProtocol` (on arrival the agent stops with `[e]`, the walk back through its entry port), `triCoverPhase`, `triangleCover_phase` and `triangleCover_solves`, copied from the old triangle with the output changed. The old triangle is untouched. Module docstring updated. |
| `Papers/Dobrev2006Searching.lean` | `theorem3_4_by` (any `Ok : ∀ V : Type, Net V D → V → V → List (Fin D) → Prop` with `∀ V N, Decodes (Ok V N)`): the old proof, with `SolvedBy`, `lemma2_1_by`, `not_solvesBy_of_failsBy` and `not_solvesBy_zero`. `theorem3_4` (statement unchanged) and `theorem3_4_cover` are instances. Table row updated. |
| `Assemble/BlackHole.lean` | `coverGoal`; the flag in `SolvesWith`, `EventualSolves`, `CostBoundWith` and `EventualCostBound`, passed by `SolvesAt` and `CostBound`; module docstring and `BlackHoleGoal` docstring. |
| `Survey/BlackHoleSearch/Proofs.lean` | `solvesBy_encode`, `solvesCover_encode` (from the goal-free `run_encode`). |
| `Survey/BlackHoleSearch/GeneratedWhiteboards.lean` | `trace_relabel`, `coversSafe_relabel`, `solvedBy_relabel`, `solvesBy_relabel_iff`, `solvesCover_relabel_iff` (the old `solved_relabel`, `solves_relabel_iff` are untouched). `lb_async_whiteboards` re-proved from `theorem3_4_cover` and `solvesCover_relabel_iff`. New `triangleCoverP` and `triangleCoverKnownAlgo`; `async_whiteboards_nonvacuous` re-proved with them. Docstrings. |
| `Survey/BlackHoleSearch/GeneratedShape.lean` | `exists_failing_cover`. `no_solver_async_whiteboards`, `no_solver_tokens`, `claim_async_whiteboards_rejects`, `claim_tokens_0_rejects` and `claim_tokens_1_rejects` now read it (statements unchanged; these are diagnostics, not rows). `exists_failing` is kept. Docstring. |
| `Survey/BlackHoleSearch/GeneratedIgnorance.lean` | docstring only: `CostBound` now reads `SolvedCover`. The proofs compile unchanged. |
| `Papers/BlackHoleNoLinkCertificate.lean` (new) | Theorem U (§5). |
| `MobilityMatters.lean` | imports the new file. |
| `scripts/generate_models.py` | the family's `goal_text` only. |
| `Survey/BlackHoleSearch/Models.lean` (regenerated once) | docstrings only. `generate_models.py --check` was clean before and after, and the diff of the regeneration is the goal text in the module docstring, in `familyGoal` and in the nine `model_<variant>` docstrings. `verify/survey/00-models.md` is unchanged. |
| `verify/survey/black-hole-search.md` | §3. |

Not changed: `BlackHoleSyncModel`, `BlackHoleEmerging`, the protocol files, `Generated.lean`,
`GeneratedTokens.lean`, the other `Generated*.lean`, `Variants/BlackHoleSearch/*` and
`Formalization/Claims.lean`. They all build unchanged: for their variants `coverGoal` is `false`,
so `SolvesWith … = Solves …` holds by `rfl`.

## 3. The rows

### 3.1 The row re-proved

`Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_whiteboards_0` (at least `Δ + 1`
agents), over `model_async_whiteboards`, whose goal is now `SolvesCover`:

* **proof**: `GeneratedWhiteboards.lb_async_whiteboards`. For `d ≥ 3`, an algorithm with at most
  `d` agents fails, for the covering goal, on the graph of Theorem 3.4 relabelled onto
  `Fin (d + 4)` (`theorem3_4_cover`, `solvesCover_relabel_iff`).
* **non-vacuity**: `GeneratedWhiteboards.async_whiteboards_nonvacuous`. Two agents
  (`triangleCoverKnownAlgo`, the coded `triangleCoverProtocol`) solve the triangle, an instance of
  the model, for the covering goal: the survivor stops at a neighbour of the home base with the
  walk `[e]` back home, which avoids the black hole and passes through both safe nodes
  (`triangleCover_solves`).
* axioms of both: `propext`, `Classical.choice`, `Quot.sound`. Status: **PROVED** (not downgraded).

### 3.2 Tracker rows whose text or status changed (`verify/survey/black-hole-search.md`)

No status word changed. Each row below got a dated note (10 Nov 2026) placed after its status
word. A new paragraph, **"The goal since 10 Nov 2026"**, in the section *The generated models*,
states the split, the reason (Theorem U) and the re-proof.

| row | before | after |
|---|---|---|
| `Dobrev2006Searching_async_whiteboards_0` | STATED ONLY; the Ignorance port was blocked (6 Nov) | STATED ONLY. Note: false in the model with the old goal for `d ≥ 4` (Theorem U); no longer refuted; needs Ignorance-R through `result_of_degree_class_cost`, whose `CostBound` reads `SolvedCover` |
| `lb_Dobrev2006Searching_async_whiteboards_0` | PROVED (`lb_async_whiteboards` from `theorem3_4`; witness `triangleKnownAlgo`) | PROVED, re-proved over the covering goal (`theorem3_4_cover`, `solvesCover_relabel_iff`; witness `triangleCoverKnownAlgo`) |
| `lb_Dobrev2006Searching_async_whiteboards_1` | STATED ONLY (vacuous by the team shape) | STATED ONLY. Note: same shape over the covering goal; `no_solver_async_whiteboards` reads `exists_failing_cover` |
| `optimal_time_async_whiteboards` | STATED ONLY | STATED ONLY. Note: the upper half is no longer refuted and needs Ignorance-R; the lower half is still vacuous |
| `Dobrev2013Tokens_tokens_0` | STATED ONLY | STATED ONLY. Note: no longer refuted by Theorem U; needs a token protocol (Ignorance-R uses unbounded whiteboards) |
| `Balamohan2016Tokens_tokens_1` | STATED ONLY | STATED ONLY. Note: no longer refuted; needs the 3-token protocol |
| `lb_Balamohan2016Tokens_tokens_0` | STATED ONLY | STATED ONLY. Note: the source's proof survives a covering goal; non-vacuity needs a token solver |
| `lb_Balamohan2016Tokens_tokens_1` | STATED ONLY (vacuous by the team shape) | STATED ONLY. Note: `no_solver_tokens` reads `exists_failing_cover`; still vacuous |

The row classes were recomputed with `site/build_progress.py` (`family_counts`): 19 proved,
2 restricted, 5 vacuous, 24 stated, exactly as before the repair.

## 4. Checks that the other rows are untouched

* A scratch file (`rfl` only) confirms that `coverGoal` is `true` for `axes_async_whiteboards` and
  `axes_tokens` and `false` for `axes_async_ring`, `axes_async_sod`, `axes_async_map`,
  `axes_tokens_map`, `axes_sync_map`, `axes_emerging_sync` and `axes_emerging_ring_sync`. It also
  confirms that `model_async_ring.Solves` is still `Solves`, and that `model_async_whiteboards.Solves`
  and `model_tokens.Solves` are `SolvesCover`.
* Every proved row's theorem was rebuilt from source: the full build recompiled every module
  downstream of `BlackHoleModel` and passed.
* Statements of existing theorems: unchanged, including `lemma2_1`, `transfer`,
  `not_solved_of_wrong_done`, `theorem3_4`, `solves_relabel_iff`, `exists_failing`,
  `solves_of_cost` and `result_of_degree_class_cost`. The diagnostics of `GeneratedShape` keep their
  statements; their meaning follows the model's goal.

## 5. Theorem U (ported, against the old goal)

`MobilityMatters/Papers/BlackHoleNoLinkCertificate.lean` (about 330 lines) follows §5.1 of the
repair report:

* `wheel`, `wheel02`, `wheel13 : PortGraph (Fin 5) 4`, defined by tables (`![…]`). The port
  labels are those of the repair report §1.4; a non-existent port leads to its own node. The fields
  are proved by `decide`.
* `wheel_props`, `wheel02_props`, `wheel13_props`: each graph is simple (`NoLoops`), 2-connected
  (`TwoConnected`) and of maximum degree at most `4` (`MaxDegreeLE`). 2-connectivity is checked by
  a sound bounded-reachability test (`reachB`, `reachB_sound`, `twoConnected_of_reachB`: every node
  reaches a root avoiding the removed node, and the links are symmetric).
* `degree_rim02/13`, `link_rim02/13` (the rim is the same in all three graphs) and `last_port` (a
  port into the hub of the wheel leads to the hub from no node of one of the two chord variants),
  all by `decide`.
* `follow_append_singleton`, `follow_eq_some_last`: the last step of a port path.
* `not_solves_of_wrong`: from `BlackHoleModel.transfer` with `f = g = id`.
* **`no_protocol_knows_a_link {S W} (P : Protocol S W 4) (k : ℕ) : ¬ (Solves wheel 0 4 P k ∧
  Solves wheel02 0 4 P k ∧ Solves wheel13 0 4 P k)`**.
* `no_link_certificate`: the class form (three simple 2-connected graphs on 5 nodes of maximum
  degree at most 4, the same home base and black hole, no protocol solves all three).
* Axioms: `propext`, `Classical.choice`, `Quot.sound`. The file compiles in about 4 s.

It is a theorem about the old goal and documents why the goal was changed. It is not booked as a
row, and the model's row `Dobrev2006Searching_async_whiteboards_0` is no longer refuted by it,
because that row now reads `SolvesCover`.

## 6. What the Ignorance-R port can now rely on

The row `Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0` follows from
`GeneratedIgnorance.result_of_degree_class_cost`, whose hypothesis is exactly:

```lean
∃ C : ℕ, ∀ d : ℕ, ∃ alg : KnownAlgo .async,
  alg.k = d + 1 ∧ ∀ w : GraphInst, maxDegree .arbitrary w ≤ d →
    CostBound axes_async_whiteboards alg w (C * w.n ^ 2 + C)
```

and, checked by `Iff.rfl` on the final build,

```lean
CostBound axes_async_whiteboards alg w m ↔
  ∀ b, b ≠ w.h → ∀ σ : ℕ → Fin alg.k × Bool, Fair σ →
    ∃ T, SolvedCover (net w.G) b (run (net w.G) b w.h (alg.P w.n w.D) σ T) ∧
      movesBefore (net w.G) b w.h (alg.P w.n w.D) σ T ≤ m
```

So the port must give, for every `d`, a protocol family `alg.P : ℕ → (D : ℕ) → Protocol ℕ ℕ D`
(states and boards coded by `ℕ`; `Proofs.encProtocol` with `solvesCover_encode`, and `run_encode`
for the moves, transport a protocol with richer types) with team `d + 1`. On every simple
2-connected `GraphInst` of maximum degree at most `d` (with any `n` and any port bound `D`), for
every `b ≠ h` and every fair schedule, it must reach an instant `T` at which:

* some agent is alive;
* **every** alive agent, including the agents that never moved (the team is `d + 1` even when
  `n` is small), has stopped with a port sequence `out` such that
  `CoversSafe (net w.G) b (pos i) out`: the walk from its node exists, never enters `b`, and
  passes through every node other than `b`;
* at most `C n² + C` moves were made before `T`.

Available: `trace`, `CoversSafe`, `coversSafe_decodes`, `SolvedCover`/`SolvesCover` and their
`SolvedBy`/`SolvesBy` forms, `not_solvedCover_of_wrong_done`, `lemma2_1_cover`, `transfer_by`, the
run lemmas of `BlackHoleModel` (all goal-free), `solvesCover_encode`, and the covering triangle as a
worked example (`triangleCover_phase`, `triangleCover_solves`). The repair report's suggested
output, each home-directory entry's `fwd ++ bwd` concatenated, is a port sequence whose
`trace` from `h` must be shown to cover. Lemmas that `trace` will need (`trace` of an append,
membership of the walk's nodes) are not written yet.

## 7. Builds and audit

| check | result |
|---|---|
| `LEAN_NUM_THREADS=3 lake build MobilityMatters.Papers.BlackHoleModel`, `…Dobrev2006Searching`, `…Assemble.BlackHole`, `…GeneratedWhiteboards`, `…GeneratedIgnorance` (targeted, in order) | OK |
| targeted build of the other black-hole modules (`GeneratedSyncOptimal`, `GeneratedEmerging`, `GeneratedSod`, `GeneratedTokens`, `GeneratedTokensMap`, `GeneratedRingDivide`, `GeneratedRingLower`, `GeneratedMapLogMoves`, `GeneratedResults`, `GeneratedSodLower`, `Variants.BlackHoleSearch.{AsyncWhiteboards,Tokens,SyncMap}`) | OK, no change needed |
| `lake env lean MobilityMatters/Papers/BlackHoleNoLinkCertificate.lean` | OK, no warnings |
| full `LEAN_NUM_THREADS=3 lake build` | **Build completed successfully (9794 jobs)**, run again after the last docstring edit: OK |
| `lake env lean scripts/audit_axioms.lean` | `checked 45309 theorems; non-standard axioms: 0` |
| `python3 scripts/generate_models.py --check` | `every generated file is up to date` |
| `grep` for `sorry`, `admit`, `native_decide`, `axiom` in the changed files | none (only the English word "admit" in docstrings) |

The site was not rebuilt. Nothing was committed.

## 8. Caveats

* The covering goal is **weaker** than the 2006 paper's goal (every link of the black hole) and
  incomparable with `Solved`. An upper bound proved for it is a weaker claim than the papers', and
  a lower bound is a stronger one. The stronger form (d1) of the audit (a walk plus a bounded list
  of suspected ports) is not done.
* `triangleCoverProtocol` duplicates the phase proof of `triangleProtocol` (about 120 lines)
  instead of relating the two runs. This was a deliberate choice, so that the old triangle is
  left untouched.
* The diagnostics of `GeneratedShape` (`no_solver_*`, `claim_*_rejects`,
  `lb_byTeam_denies_theorem3_7`) now speak about the covering goal for these two models. Their
  conclusions are unchanged and they are not rows.

## 9. What remains open

1. Ignorance-R (repair report §5.2, about 2 200–2 700 lines), to prove the hypothesis of §6.
2. The `tokens` rows: a token protocol (Ignorance-R does not transfer to `tokenize`).
3. The lower half of `optimal_time_async_whiteboards` and the two `Ω` time rows: vacuous by the
   team shape whatever the goal (a generator question).
4. Possibly strengthening the covering goal to (d1), with a bound to be chosen.

## Appendix: progress log (as saved during the work)

* (start) Read the audit in full and §0–§1, §5.1 of the repair report; mapped every user of the
  goal (`SolvesWith`, `CostBoundWith`, `theorem3_4`, `solves_relabel_iff`, `exists_failing`,
  `solves_of_cost`, the triangle witness).
* (step 1, done, built) `Papers/BlackHoleModel.lean`: `SolvedBy`, `Decodes`, `Reaches`,
  `reaches_decodes`, `trace`, `Covers` (later renamed `CoversSafe`), `covers_decodes` (`coversSafe_decodes`), `SolvedCover`, `SolvesBy`, `FailsBy`,
  `SolvesCover`, `FailsCover` and their `Iff.rfl` bridges; generic `not_solvedBy_of_wrong_done`,
  `lemma2_1_by`, `transfer_by`, with `not_solved_of_wrong_done`, `lemma2_1`, `transfer`
  re-derived in one line each (statements unchanged) and cover instances
  `not_solvedCover_of_wrong_done`, `lemma2_1_cover`. `lake build MobilityMatters.Papers.BlackHoleModel`: OK.
* (step 2, done, built) `triangleCoverProtocol`, `triCoverPhase`, `triangleCover_phase`,
  `triangleCover_solves` (the survivor reports `[e]`, the walk back home).
* (step 3, done, built) `Papers/Dobrev2006Searching.lean`: `theorem3_4_by` (any uniquely
  decoding criterion, the old proof with `SolvedBy`/`lemma2_1_by`); `theorem3_4` and
  `theorem3_4_cover` as instances. `lake build MobilityMatters.Papers.Dobrev2006Searching`: OK.
* (step 4, done, built) `Assemble/BlackHole.lean`: `coverGoal` (`true` exactly for
  `async`/`none`/`arbitrary`); the flag in `SolvesWith`, `EventualSolves`, `CostBoundWith`,
  `EventualCostBound`, passed by `SolvesAt` and `CostBound`. Checked by `rfl` (scratch file):
  `coverGoal` is `true` for `axes_async_whiteboards`, `axes_tokens` and `false` for the seven
  other assembled variants; `model_async_whiteboards.Solves` and `model_tokens.Solves` are
  `SolvesCover`, `model_async_ring.Solves` is still `Solves`.
* Renamed the audit's `Covers` to **`CoversSafe`**: `Formalization.Covers`
  (`Formalization/TeamFromInstance.lean`) clashes in every file that opens both namespaces.
* (steps 5–6, done, built) `Proofs.lean`: `solvesBy_encode`, `solvesCover_encode`.
  `GeneratedWhiteboards.lean`: `trace_relabel`, `coversSafe_relabel`, `solvedBy_relabel`,
  `solvesBy_relabel_iff`, `solvesCover_relabel_iff`; **`lb_async_whiteboards` re-proved** from
  `theorem3_4_cover`; `async_whiteboards_nonvacuous` re-proved with `triangleCoverKnownAlgo`
  (`triangleCoverP`, the coded `triangleCoverProtocol`). Axioms of both: `propext`,
  `Classical.choice`, `Quot.sound`.
* (step 7, done, built) `GeneratedShape.lean`: `exists_failing_cover`; `no_solver_async_whiteboards`,
  `no_solver_tokens`, `claim_async_whiteboards_rejects`, `claim_tokens_0_rejects`,
  `claim_tokens_1_rejects` read it (statements unchanged). `GeneratedIgnorance.lean`: proofs
  unchanged, docstring notes that `CostBound` reads `SolvedCover`. The other black-hole modules
  (`Generated*`, `Variants/BlackHoleSearch/*`) build unchanged.
* (step 8, done) Generator: the family's `goal_text` only; one regeneration; `--check` was clean
  before and after; the only diff is the docstrings of `Survey/BlackHoleSearch/Models.lean`.
  Tracker updated (rows below); the row classes recomputed with `site/build_progress.py`
  (`family_counts`): 19 proved, 2 restricted, 5 vacuous, 24 stated, as before.
* (step 9, done, compiled) **Theorem U ported**: `Papers/BlackHoleNoLinkCertificate.lean`
  (`wheel`, `wheel02`, `wheel13` by tables; `wheel_props`, … : simple, 2-connected by a bounded
  reachability check `reachB`, maximum degree at most `4`; `last_port`, `link_rim02/13`,
  `degree_rim02/13` by `decide`; `follow_append_singleton`, `follow_eq_some_last`;
  `not_solves_of_wrong` from `transfer`; **`no_protocol_knows_a_link`**, `no_link_certificate`).
  Axioms: `propext`, `Classical.choice`, `Quot.sound`. Added to `MobilityMatters.lean`.
* (final) Full build and audit passed (§7); a header docstring of `GeneratedWhiteboards.lean`
  was updated afterwards and the full build was run again: OK.
