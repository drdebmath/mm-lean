# Bounds the generator dropped: audit and repair (6 Nov 2026)

> **Third repair, 11 Nov 2026: the real parameters of the search families (G7,
> `proof/g7-real-parameters.md`).** `Framework.Model.realParam` (the target's speed `u` and
> distance `d`, the heavy robot's weight `w`) and the shapes `RClaimAt` / `RNeedsAt` let the
> generator state the search bounds written in `u`, `d`, `m`, `w`, the team `k` and the fault
> budget `f`, in the reviewed variants of `REAL_PARAM_VARIANTS` (25 moving-target-search, 20
> evacuation). `scripts/audit_dropped_bounds.py` now reports **217** findings (281 before; the
> cause `real-parameter` went from 100 to **12** unreviewed — linear-search 8, patrolling 4 —
> plus **26** "real-parameter (reviewed, not stated)", each with its reason in the table).
> 33 result statements changed and 43 obligations are new. Status changes are listed in
> `proof/g7-real-parameters.md` §§2–3 (moving-target-search: 7 rows to plain PROVED, 18 to
> STATED ONLY, 9 new rows PROVED; evacuation: 7 PROVED (WEAKENED) and 1 PROVED to STATED ONLY).

> **Second repair, the same day: the diameter.** `Framework.Model` has a field `diameter`
> (`graphDiameter` of the instance's graph), and the generator reads `D` in ten reviewed static,
> undirected graph variants. 13 dropped bounds are restored: 10 statements change and 6
> obligations are new. The findings go from 302 to **289**. One booked row goes back to plain
> **PROVED** (broadcast `static_0`, `O(D)`), one goes from PROVED (WEAKENED) to STATED ONLY
> (dispersion `tree_rooted_0`, `O(D²)`), and one new row is PARTIAL. See §10. Sections 0–9 describe the
> first repair; their tables and §6 give the counts after the second.

## 0. Status

* **Audit done** for all 59 families. `scripts/audit_dropped_bounds.py` reads every survey bound
  with the generator's own parser and compares it with the measure slot of the proposition that
  is actually emitted (after the team-from-instance reshaping). Before the repair it found
  **335** dropped bounds. **214** were result/optimality slots that came out as `Bound.finite`;
  7 of these are agent slots that the team-from-instance reading drops deliberately. **121**
  were lower bounds with no proposition, 118 of them because the bound was not parsed.
  After the repair **302** remain: 184 result slots (7 deliberate) and 118 lower bounds.
* **Fixed (33 bounds; 28 statements changed and 4 new obligations):** every dropped bound that
  the existing measures can state (`n`, `m`, `k`, `Δ` = `M.size/edges/team/degree`, the fault
  budget the model fixes, closed real forms). The other 302 need quantities that `Framework.Model`
  does not have. Section 4 lists what each kind of model would need.
* **Status changes: 5 rows.** Two dispersion rows, one energy-delivery row and one evacuation
  row go from booked on a weakened statement to **STATED ONLY**. The old proofs are kept under
  `_weakened` names, with the old statement written out. One broadcast row goes from
  **PROVED** to **PROVED (WEAKENED)**, because its O(D) bound was dropped and D cannot be
  stated. Four new obligations are **STATED ONLY**.
* Checks: `lake build MobilityMatters` exit 0, `lake env lean scripts/audit_axioms.lean` reports
  0 non-standard axioms, the three requested test suites pass, and so does the new
  `scripts/test_formalize_bounds.py`.

## 1. Method

`python3 scripts/audit_dropped_bounds.py [--json PATH]` imports `scripts/formalize.py`. It runs
the generator into a temporary file and wraps `emit_result`, `emit_lower_bound`,
`emit_optimality` and `emit_def`. For every survey value of a measure (agents/team, colours,
memory, time/moves) it records:

* **results and optimality:** the generator's reading of the value (`bound_of`, and the
  composite forms `plus_o_of`, `approx_ratio_of`, `poly_of`, `real_bound_of`), and the slot of
  that measure in the emitted proposition (`Claim`, `ClaimT`, `RClaim(T)`, `ThetaBound*`,
  `MeetsOn` for `k = n` rows, the degree-class `∀ d`, the approximation form). A row is a
  finding when the survey states a bound but the slot is `Bound.finite`. A family-specific
  shape (`RoundUpper`, `CompetitiveUpper`, `AgentUpper`, ... of collaborative exploration) is
  not a slot shape and was checked by hand: those carry their bounds.
* **lower bounds:** a finding when no proposition is emitted for a bound the survey states.

Each finding gets a cause: the first quantity in the value that the model has no field for, or
"prose" when the value is not a size bound. The before figures come from running the same
script against `HEAD:scripts/formalize.py`.

## 2. Generator changes (`scripts/formalize.py`)

Changes to the size parser (`latex_to_infix`, `_argument`, `_tokens`):

1. An implicit product before a bracket: `n\log^2 n` is `n * (log n)^2`, `(m-n+1)\,n`,
   `2(m-n+1)`. These were unparsed.
2. The escaped LaTeX braces `\{ … \}` (`\min\{Δ, \log n\}`, `\max\{…\}`) are read as brackets.
3. `\log\min(k,\Delta)`: a function bracket after a space. This also fixed a bug: the argument
   of `min/max/sqrt` used to lose its closing bracket.
4. A half-integer power `n^{1.5}` is read as `Nat.sqrt (n^3)`, the floor, which an O-bound absorbs.
5. A decimal coefficient of a parameter, `3.75n-2`, is read as `(375 * n / 100) - 2`, the floor.
6. Constant folding (`_fold`): `3(1)+2` becomes `5`.

New composite forms:

7. **`poly_of`**: `\text{poly}(n)`, `\mathrm{poly}(n)`, `n^{O(1)}` and `\text{poly}(n, m)`
   become `∃ p : ℕ, Claim … (Bound.bigO (fun w => (n + 1)^p))`. With `m`, the base is
   `(n + m + 1)`. **`\tilde O(f)` is no longer read as `O(f)`.** That reading strengthened the
   source; it is now `∃ p, O(f · (log₂ n + 1)^p)`. `emit_def` removes the `∃ p` wrapper, applies
   the family's team shape to the claim inside, and puts the wrapper back. A family-specific
   shape that already states the polynomial (`AgentUpper`) does not get the wrapper.
8. **`FAULT_AT_BUDGET`**: a reviewed table `(family, variant) → (faults, budget)`. For these
   variants the fault count `f` in a result's bounds is replaced by the budget that the
   variant's model fixes (`crashes := 1`, from `generate_models.GRAPHROBOT_CRASH_BUDGET` and
   `GRAPH_CRASHES`). The table covers `exploration-luminous`
   `ring-fsync-perpetual-crash`, `ring-async-perpetual-crash`, `ring-async-perpetual-crash-phi2`
   and `dispersion` `crash`. Each obligation gets a note saying that its bounds are stated at
   `f = 1`. The generator stops if the variant's `faults` axis changes, or if an entry matches
   no record. The docstring keeps the survey's own `f` form.
9. **`real_bound_of`**: a closed form followed by its approximation, `1+4\pi/3+\sqrt3 \approx
   6.921`, is read as the closed form.
10. The reviewed `PER_INSTANCE_UNIFORM` entry for `exploration/designer-ports/optimal_time` now
    matches the new generated form. The best result's `3.5n-2` is now read. The reviewed
    statement is unchanged (`O(n)`, the survey's `Θ(n)`).

`scripts/audit_dropped_bounds.py` (the audit) and `scripts/test_formalize_bounds.py` (10 tests
of items 1–9) are new.

## 3. Statements that changed (28), and new obligations (4)

Diff of `MobilityMatters/Formalization/Claims.lean`, before and after. `exploration.obligation_optimal_memory_designer_ports` changed because its time slot comes from the best result, whose `3.5n-2` is now read.

**black-hole-search**

- `obligation_DiLuna2025DynamicBHS_dynamic_ring_0`
  - before: `Claim M (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) (Bound.finite)`
  - after: `Claim M (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.sqrt ((M.size w ^ 3))))`
- `obligation_Kaur2026Black_emerging_sync_0`
  - before: `Claim M (Bound.atMost (fun _ => 4)) (Bound.finite) (Bound.finite) (Bound.finite)`
  - after: `∃ p : ℕ, Claim M (Bound.atMost (fun _ => 4)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w + 1) ^ p))`
- `obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_1` — **new**: `NeedsOmegaTime M (fun w => Nat.sqrt ((M.size w ^ 3)))`
- `obligation_optimal_time_dynamic_ring` — **new**: `ThetaBoundTime M (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.sqrt ((M.size w ^ 3)))) (fun w => Nat.sqrt ((M.size w ^ 3)))`

**collision-free-exploration**

- `obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0`
  - before: `ClaimT M (Bound.finite) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)`
  - after: `∃ p : ℕ, ClaimT M (Bound.finite) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.bigO (fun w => (M.size w + 1) ^ p))`

**deciding-agents**

- `obligation_Izumi2022Deciding_single_whiteboards_0`
  - before: `ClaimT M Bound.finite (Bound.finite) (Bound.exact 1) (Bound.finite)`
  - after: `∃ p : ℕ, ClaimT M Bound.finite (Bound.finite) (Bound.exact 1) (Bound.bigO (fun w => (M.size w + 1) ^ p))`

**dispersion**

- `obligation_Molla2021ByzantineGraphs_byzantine_0`
  - before: `∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w ∧ 1 ≤ M.size w / 2 - 1) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 9))) alg`
  - after: `∃ p : ℕ, (∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w ∧ 1 ≤ M.size w / 2 - 1) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 9) * (Nat.log2 (M.size w) + 1) ^ p)) alg)`
- `obligation_Pattanayak2021Tolerating_crash_0`
  - before: `ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.finite)`
  - after: `ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => (1 * (min (M.edges w) ((M.team w * M.degree w))))))`
- `obligation_Sudo2024NearLinear_base_5`
  - before: `ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.finite)`
  - after: `ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => ((M.team w * Nat.log2 (M.team w)) * Nat.log2 ((min (M.team w) (M.degree w))))))`
- `obligation_Sudo2024NearLinear_rooted_1`
  - before: `ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.finite)`
  - after: `ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => (M.team w * Nat.log2 ((min (M.team w) (M.degree w))))))`

**energy-delivery**

- `obligation_Bartschi2020Collaborative_general_1`
  - before: `ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.finite)`
  - after: `∃ p : ℕ, ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w + M.edges w + 1) ^ p))`

**evacuation**

- `obligation_Czyzowicz2017Faulty_disk_three_byzantine_0`
  - before: `Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)`
  - after: `RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((1 + ((4 * Real.pi) / 3)) + Real.sqrt (3)))`
- `obligation_lb_Czyzowicz2017Faulty_disk_three_crash_0` — **new**: `RNeeds M (1 + ((4 * Real.pi) / 3))`

**exploration**

- `obligation_Czyzowicz2012Periodic_designer_ports_2`
  - before: `Claim M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.finite)`
  - after: `Claim M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.atMost (fun w => (((35 * M.size w) / 10) - 2)))`
- `obligation_Disser2019Pebbles_pebbles_0`
  - before: `Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)`
  - after: `∃ p : ℕ, Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w + 1) ^ p))`
- `obligation_Gasieniec2008Periodic_designer_ports_1`
  - before: `Claim M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.finite)`
  - after: `Claim M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.atMost (fun w => (((375 * M.size w) / 100) - 2)))`
- `obligation_Reingold2008Undirected_known_n_0`
  - before: `Claim M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.finite)`
  - after: `∃ p : ℕ, Claim M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => (M.size w + 1) ^ p))`
- `obligation_Sudo2026Tight_dynamic_labelled_0`
  - before: `Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)`
  - after: `Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => ((((M.edges w - M.size w) + 1) * M.size w) + (M.size w * (Nat.log2 (M.size w) ^ 2)))))`
- `obligation_lb_Carnevale2026Hiding_temporal_offline_1` — **new**: `NeedsOmegaTime M (fun w => ((M.degree w * M.size w) * (1 + Nat.log2 ((M.size w / M.degree w)))))`
- `obligation_optimal_memory_designer_ports`
  - before: `Claim M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.finite)`
  - after: `Claim M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => 1)) (Bound.atMost (fun w => (((35 * M.size w) / 10) - 2)))`

**exploration-luminous**

- `obligation_Ooshita2024Crash_ring_async_perpetual_crash_0`
  - before: `Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)`
  - after: `Claim M (Bound.atMost (fun w => 6)) (Bound.atMost (fun w => 4)) (Bound.finite) (Bound.finite)`
- `obligation_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0`
  - before: `Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)`
  - after: `Claim M (Bound.atMost (fun w => 4)) (Bound.atMost (fun w => 4)) (Bound.finite) (Bound.finite)`
- `obligation_Ooshita2024Crash_ring_fsync_perpetual_crash_0`
  - before: `Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)`
  - after: `Claim M (Bound.atMost (fun w => 3)) (Bound.atMost (fun w => 5)) (Bound.finite) (Bound.finite)`
- `obligation_Ooshita2025Colors_ring_fsync_perpetual_crash_1`
  - before: `Claim M (Bound.finite) (Bound.atMost (fun _ => 1)) (Bound.finite) (Bound.finite)`
  - after: `Claim M (Bound.atMost (fun w => 9)) (Bound.atMost (fun _ => 1)) (Bound.finite) (Bound.finite)`
- `obligation_Ooshita2025Colors_ring_fsync_perpetual_crash_2`
  - before: `Claim M (Bound.finite) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)`
  - after: `Claim M (Bound.atMost (fun w => 6)) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)`
- `obligation_Ooshita2025Colors_ring_fsync_perpetual_crash_3`
  - before: `Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)`
  - after: `Claim M (Bound.atMost (fun w => 4)) (Bound.bigO (fun w => Nat.log2 (1))) (Bound.finite) (Bound.finite)`

**gathering-graphs**

- `obligation_Dieudonne2016Anonymous_anonymous_0`
  - before: `ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.finite)`
  - after: `∃ p : ℕ, ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w + 1) ^ p))`

**leader-election-agents**

- `obligation_Kshemkalyani2025NearLinear_no_knowledge_1`
  - before: `∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.finite) alg`
  - after: `∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => (M.size w * (Nat.log2 (M.size w) ^ 2)))) alg`

**mis-agents**

- `obligation_Kaur2026MIS_no_knowledge_1`
  - before: `∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.finite) alg`
  - after: `∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => (max ((M.size w * (Nat.log2 (M.size w) ^ 2))) (M.edges w)))) alg`

**mst-agents**

- `obligation_Chand2025Trees_dispersed_1`
  - before: `∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.finite) alg`
  - after: `∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => ((M.size w * Nat.log2 (M.size w)) + (M.degree w * (Nat.log2 (M.size w) ^ 2))))) alg`
- `obligation_Kshemkalyani2024AgentLE_dispersed_0`
  - before: `∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.edges w + (M.size w * Nat.log2 (M.size w))))) alg`
  - after: `∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => (Nat.log2 (M.size w) * (min (M.degree w) (Nat.log2 (M.size w)))))) (Bound.bigO (fun w => (M.edges w + (M.size w * Nat.log2 (M.size w))))) alg`
- `obligation_Kshemkalyani2025NearLinear_arbitrary_1`
  - before: `∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => (M.degree w * Nat.log2 (M.size w)))) (Bound.finite) alg`
  - after: `∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => (M.degree w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => (M.edges w + (M.size w * (Nat.log2 (M.size w) ^ 2))))) alg`

**For the dispersion lane (rebinding):** four dispersion statements changed:
`obligation_Sudo2024NearLinear_base_5` and `obligation_Sudo2024NearLinear_rooted_1` (their time
is restored); `obligation_Molla2021ByzantineGraphs_byzantine_0` (`Õ(n^9)` is now
`∃ p, O(n^9 (log n + 1)^p)`); and `obligation_Pattanayak2021Tolerating_crash_0` (its time is now
`O(1 · min(m, kΔ))` at `f = 1`). No other dispersion obligation changed. The rotor theorems of
the other six WEAKENED rows still type-check against their unchanged obligations.

## 4. Status changes

| family | row | before | after | reason |
|---|---|---|---|---|
| dispersion | `obligation_Sudo2024NearLinear_base_5` | PROVED (WEAKENED) | STATED ONLY | time `O(k log k · log min(k,Δ))` restored; the rotor program's time is not bounded; the proof is kept as `UniformRotorUpper.obligation_Sudo2024NearLinear_base_5_rotor_weakened` |
| dispersion | `obligation_Sudo2024NearLinear_rooted_1` | PROVED (WEAKENED) | STATED ONLY | time `O(k log min(k,Δ))` restored; the proof is kept as `…_rooted_1_rotor_weakened` |
| energy-delivery | `obligation_Bartschi2020Collaborative_general_1` | PROVED (DEGENERATE: …, FACTOR AND TIME LOST) | STATED ONLY | time `poly(n, m)` restored; the model does not model the planner's time (`Proofs.no_time_claim`), so the restored statement cannot hold there; the proof is kept as `Proofs.obligation_Bartschi2020Collaborative_general_1_weakened` |
| evacuation | `obligation_Czyzowicz2017Faulty_disk_three_byzantine_0` | PROVED (WEAKENED: time unconstrained) | STATED ONLY | `RClaim … (RBound.atMost (1 + 4π/3 + √3))` restored; the three-robot tour needs `1 + 2π` > 6.92; the proof is kept as `EvacuationRows.Repaired.Czyzowicz2017Faulty_disk_three_byzantine_0_weakened` |
| broadcast-agents | `obligation_Das2026Broadcast_static_0` | **PROVED** | PROVED (WEAKENED: THE GENERATOR LOST THE TIME BOUND O(D)) | the row was booked as plain PROVED, but its generated statement has dropped `O(D)`, and the diameter `D` is not a measure of the model, so the statement cannot be restored |
| black-hole-search | `obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_1` | (not emitted) | STATED ONLY | new: `Ω(n^{1.5})`; the variant has no model |
| black-hole-search | `obligation_optimal_time_dynamic_ring` | (not emitted) | STATED ONLY | new: `Θ(n^{1.5})`; no model |
| exploration | `obligation_lb_Carnevale2026Hiding_temporal_offline_1` | (not emitted) | STATED ONLY | new: `Ω(Δ n (1 + log(n/Δ)))` |
| evacuation | `obligation_lb_Czyzowicz2017Faulty_disk_three_crash_0` | (not emitted) | STATED ONLY | new: `RNeeds (1 + 4π/3)` |

Annotations that do not change any class:
* `leader-election-amoebots`: the three `PROVED (TEAM 2)` rows (Dufoulon2021, Derakhshandeh2015,
  Emek2019) now read `PROVED (TEAM 2; GENERATOR LOST THE TIME BOUND)`. Their time bounds are in
  `L_out`, `L_max` and `D`, which are not measures.
* The STATED ONLY rows whose statements changed have a dated note in `exploration-luminous.md`
  (6 rows), `dispersion.md` (Pattanayak, Molla), `black-hole-search.md` (2) and
  `evacuation-disk.md` (2).

Counts (`build_progress.family_counts`), before → after:

| family | before | after |
|---|---|---|
| dispersion | proved 10, restricted 27, stated 132 | proved 10, restricted 25, stated 134 |
| energy-delivery | restricted 4, vacuous 6, stated 2 | restricted 3, vacuous 6, stated 3 |
| broadcast-agents | proved 4, restricted 1, vacuous 5, stated 10 | proved 3, restricted 2, vacuous 5, stated 10 |
| evacuation | proved 31, restricted 21, vacuous 26, stated 33 | proved 31, restricted 20, vacuous 26, stated 35 |
| black-hole-search | proved 18, restricted 1, vacuous 5, stated 24 | proved 18, restricted 1, vacuous 5, stated 26 |
| exploration | proved 8, stated 58 | proved 8, stated 59 |
| exploration-luminous, leader-election-amoebots, collision-free-exploration, deciding-agents, gathering-graphs, leader-election-agents, mis-agents, mst-agents, pattern-formation | unchanged | unchanged |

## 5. Misreadings that are not weakenings

Four cases. None of them is left as a `Bound.finite` slot, so the counts above do not include
them.

* `dispersion` `obligation_Molla2021ByzantineGraphs_byzantine_0`: `\tilde O(n^9)` was read as
  `O(n^9)`, which **strengthened** the source. **Fixed** (item 7).
* `decontamination` `obligation_Ilcinkas2009Monotonicity_unknown_monotone_0`:
  `O(n/\log n)\cdot\text{opt}` agents. `harmless_remainder` accepts `\cdot\text{opt}` as a
  trailing word, so the factor `opt` is dropped. The team class "every team of at least
  `A·n/log n + A`" is then **stronger** than the source, and probably false: graphs with search
  number `opt` near `n` need more agents. The generated note and the tracker already say so.
  It is **not fixed**, because `opt` (the connected monotone search number) is not a measure;
  the row is STATED ONLY. The lower bound `Ω(n/log n)·opt` is not emitted.
* `exploration` `obligation_lb_Disser2019Pebbles_pebbles_0`: `\Omega(\log\log n)\ \text{pebbles}`
  is stated as a lower bound on the **bits**. The trailing unit is accepted in the same way, so
  the measure is wrong. It is **not fixed**, because the pebble count is not a measure of the
  model (it would need a measure field). The row is STATED ONLY.
* `collaborative-exploration` tree-silent `O(k)·optimal` and the anonymous-small-team
  `Ω(log log n) agents` have the same parser behaviour. The family table overrides both with
  the right shapes (`CompetitiveUpper` / `CompetitiveLower`, `AgentLower`), so nothing is lost.

## 6. Remaining dropped bounds and what the model would need

The repair stops where a value needs a quantity that `Framework.Model` does not have (it has
`team`, `size`, `edges`, `degree`, and since the second repair `diameter`; the real families have
`cost`). Grouped by what is missing:

* **Real parameters of the search families (100):** evacuation, linear search, moving-target
  search and patrolling. The value is written with `k`, `f`, the target speed `u`, a robot speed
  `v`, a weight `w`, a start `x`/`y`, `α`, `σ`, `ρ`, `M = 1/(1-u)`, or piecewise. `RBound`
  takes a closed real number. A restoration needs real accessors for these parameters on the
  `Search`/`movingtarget` instances, and a parser for piecewise and `sin`/`arccos`/`\min_γ`
  forms. Most of these rows are booked as PROVED (WEAKENED …) or PROVED (GENERATOR LOST THE
  BOUND …), so they are already honest.
* **Labels (40):** rendezvous, gathering-graphs, subgraph counting and amoebot leader election
  use `λ`, `L`, `ℓ` (the largest label or the label length) or the amoebot boundary lengths
  `L_out`, `L_max`. These need a label-space field on the instance. The rendezvous rows that
  are booked already say GENERATOR LOST THE TIME BOUND.
* **Diameter (24, after the second repair; 37 before it):** `Model.diameter` exists since the second
  repair (§10), and the generator reads `D` in the variants of `DIAMETER_VARIANTS`. What is
  left: `D` in variants outside that table (**14**: the dynamic broadcast variant, where the
  diameter of which snapshot is meant is not fixed; the directed dispersion variants (3); the
  collaborative-exploration rows (8), whose `D` is the depth of the rooted tree, which
  `measures.depth` carries and `collaborative_team_shape` would have to route, and whose
  Dereniowski bounds have `o(1)` and `γ` terms; the skipped family `exploration-recolourable`;
  and amoebot leader election, `O(L_out + D)`, which needs the boundary length as well), the
  diameter `Δ₀` of the start configuration in the plane (**8**: gathering and near-gathering,
  a real quantity of the robots' start; `Model.diameter` is a graph diameter), and the least
  maximum degree `Δ*` of a spanning tree (**2**, collision-free map graphs; the audit used to
  count it as a diameter).
* **Temporal and structural parameters (25):** `T`, `η`, `δ`, `μ`, `ζ`, `σ`, `tw`, `θ`, `κ`,
  `ϑ`, `τ`, `γ`. Each needs its own field. Several of these variants have no model at all
  (dynamic graphs).
* **Prose or relative values (27):** "partition optimal for k = 2", "decidable in P",
  "cover time", "NP-hard", "×partition". These are not size bounds, and only a hand-written
  statement can capture them.
* **Undefined in the cell (18):** `X(n)`, the bound `N` on `n` that the agents know, `B`, `C`,
  `x`, `g`, `deg(v)`.
* **Directed graphs (13):** `Δ_out` and the deficiency `φ`. `M.degree` is the port bound of the
  port graph, not the out-degree, so it is not used for them.
* **Distance (13):** the initial distance `d` (rendezvous, treasure hunt) or `dist(v_s,v_t)`
  (energy delivery).
* **Faults (10):** the black-hole Byzantine variants have no model (`weak-byzantine` is not
  assembled), so they have no budget. The exploration-luminous and gathering-graphs lower
  bounds in `f` are not emitted, because lower bounds do not go through `FAULT_AT_BUDGET`:
  emitting them makes new obligations that need the per-instance review.
* **Team from instance, deliberate (7):** the decontamination search number and
  `D + 2(m-n+1)`, dynamic-exploration `2η+1`, and the gathering-graphs **good**-agent bounds
  (`f+1`, `f+2`, `2f+1`). The team class is not expressible.
* **Unit (4), relation (3), exponential (2), no proposition (2), `budget` (1):** see the table.

### Booked rows that still rest on a dropped bound (all honestly qualified)

Each of these is restricted, and each qualifier names the loss:
* dispersion: `Shintaku2020Knowledge_base_3` (`ℓ`), the three `Italiano2022Directed` rows (`Δ_out`, `φ`, `D`) and
  `Saxena2025PathConnected_dynamic_global_1` (`T`), all PROVED (WEAKENED);
* energy-delivery `Chalopin2014Line_path_0` (`dist`), TIME LOST;
* leader-election-amoebots (3), TEAM 2 with the loss now named;
* pattern-formation `Alsaedi2025Pattern_fat_randomized_fsync_0` (`κ`), TEAM 2 sub-family;
* the rendezvous rows, GENERATOR LOST THE TIME BOUND;
* evacuation, linear search, patrolling and moving-target search, WEAKENED or GENERATOR LOST
  THE BOUND;
* broadcast-agents `Das2026Broadcast_static_0`, rebooked above, and back to plain PROVED after the
  second repair (§10); dispersion `Augustine2018Tradeoffs_tree_rooted_0` (`D`) is STATED ONLY since
  the second repair.

## 7. Caveats

* The cause classifier is a heuristic over the LaTeX: the first quantity it recognises
  determines the cause. The per-row table gives the exact survey value, so every
  classification can be checked.
* `CollisionFreeExploration/TeamShapes.lean` keeps a hand-written `ClaimsT` copy of the 6 Nov
  pilot. Its `obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0` still has the
  old time slot. No theorem relates that row to `Claims`, so nothing breaks, but the copy is
  out of date.
* The fault-budget statements are the source's claim **for one `f`**. That is weaker than "for
  every `f`", but it is the most the fixed-budget models can state.
* The `scripts/test_ownership_obligation_links.py` failure
  (`stale_ownership_evidence`, 19 evacuation-line records) is not caused by this change: it
  fails on the unchanged tree too.

## 8. Checks

* `python3 scripts/formalize.py --out <scratch>`: dry run, then compared with the old file
  definition by definition (28 changed, 4 new). Then `python3 scripts/formalize.py` in place,
  and `python3 scripts/generate_models.py --check`: every generated file is up to date.
* `python3 site/build_progress.py` rebuilt `site/progress.html`.
* `cd site && python3 -m unittest test_progress_snapshot`: 33 tests OK. No pinned status
  needed changing.
* `python3 scripts/test_formalize_sector.py`: 11 OK. `python3 scripts/test_linked_source_drift.py`:
  20 OK. `python3 scripts/test_formalize_bounds.py` (new): 10 OK.
* `lake build MobilityMatters`: exit 0. `lake env lean scripts/audit_axioms.lean`: 37749
  theorems, 0 non-standard axioms.

## 9. The audit tables

### Counts by cause (after the second repair; after the first in brackets, then before it)

The audit's classifier was refined in the second repair: `Δ₀` (`plane-diameter`) and `Δ*`
(`spanning-degree`) are no longer counted as diameters. The bracketed figures are those of the same
classifier on the generator of commit 32b35dc.

| cause | rows | what the model would need |
|---|---:|---|
| real-parameter | 100 (100; 102) | the real value is written with a parameter of the instance or of the strategy (`k`, `f`, `u`, `v`, `w`, `x`, `y`, `α`, `σ`, `ρ`, `M`, `m`), piecewise, or with `sin`/`arccos`; `RBound` would need real accessors for these parameters |
| labels | 40 (40; 40) | the label space (largest label `λ`/`L`, label length `ℓ`) or the amoebot boundary lengths (`L_out`, `L_max`) as a measure |
| diameter | 14 (27; 27) | `D` outside `DIAMETER_VARIANTS` of `scripts/formalize.py`: a dynamic graph, a directed graph, the depth of a rooted tree (collaborative exploration), `o(1)`/`γ` terms, or a family not reviewed |
| plane-diameter | 8 (8; 8) | the diameter `Δ₀` of the start configuration of robots in the plane, a real quantity; the plane assemblers have no graph |
| spanning-degree | 2 (2; 2) | the least maximum degree `Δ*` of a spanning tree, as a field of the instance |
| prose | 27 (27; 27) | the survey's value is prose or relative to another algorithm (`optimal`, `partition`, `simple`, `cover time`, `exponential`), not a size bound |
| temporal | 25 (25; 25) | a temporal, structural or algorithmic parameter (`T`, `η`, `δ`, `μ`, `ζ`, `σ`, `tw`, `θ`, `κ`, `ϑ`, `τ`, `γ`) of the instance |
| undefined | 18 (18; 18) | a quantity the model has no field for or the survey does not define in the cell (`X(n)`, the bound `N` on `n` the agents know, `B`, `C`, `x`, `g`, `deg(v)`, `\|B\|`) |
| directed | 13 (13; 13) | the out-degree `Δ_out` / the deficiency `φ` of a directed graph |
| distance | 13 (13; 13) | the initial distance `d` (rendezvous, treasure hunt, energy delivery) or the dimension, as a field of the instance |
| faults | 10 (10; 21) | the fault count `f` as a parameter (the models fix the budget at 1; `FAULT_AT_BUDGET` reads `f` at that budget only where the budget and the measure were reviewed) |
| team-from-instance | 7 (7; 7) | deliberate: the team is the instance's, so a resource bound on the agents is a team class, and this class is not expressible |
| unit | 4 (4; 4) | a second resource (pebbles, agents) in the same cell, and the memory measured in it |
| relation | 3 (3; 3) | a value with a side condition or a range (`(u ≤ 1/3)`, `k ≥ 8`, `5 ≤ k ≤ n-3`, `c ≥ 4`) |
| no proposition | 2 (2; 2) | parsed, but not emitted: the `·opt` / `Ω(1)` value is not a bound the reviewed per-instance tables state |
| exponential | 2 (2; 4) | an exponent the size parser does not read (`n^{O(1)}` aside: rational or parameter exponents) |
| measure not in model | 1 (1; 1) | a measure the model has no field for (`budget`) |
| syntax | 0 (0; 18) | fixed |
| **total** | **289** (302; 335) | |

### Counts by family (after the second repair)

| family | result slots | lower bounds | booked rows among them (restricted/proved) |
|---|---:|---:|---:|
| black-hole-search | 4 | 1 | 0 |
| broadcast-agents | 0 | 3 | 0 |
| centralised-transformations | 1 | 0 | 0 |
| collaborative-exploration | 3 | 6 | 0 |
| collision-free-exploration | 3 | 1 | 0 |
| convex-hull-amoebots | 1 | 0 | 0 |
| decontamination | 5 | 1 | 0 |
| dispersion | 16 | 7 | 5 |
| dynamic-exploration | 2 | 1 | 0 |
| energy-delivery | 1 | 5 | 1 |
| energy-distribution-amoebots | 1 | 1 | 0 |
| evacuation | 22 | 21 | 20 |
| exploration | 13 | 5 | 0 |
| exploration-luminous | 0 | 3 | 0 |
| exploration-recolourable | 3 | 1 | 0 |
| gathering | 3 | 3 | 0 |
| gathering-graphs | 6 | 3 | 0 |
| gathering-oblivious-graphs | 2 | 2 | 0 |
| leader-election-amoebots | 3 | 0 | 3 |
| linear-search | 6 | 4 | 4 |
| map-construction | 4 | 0 | 0 |
| moving-target-search | 27 | 20 | 27 |
| near-gathering | 1 | 1 | 0 |
| oblivious-exploration | 1 | 0 | 0 |
| online-exploration | 2 | 2 | 0 |
| patrolling | 12 | 5 | 4 |
| pattern-formation | 1 | 0 | 1 |
| pattern-sequences | 2 | 2 | 0 |
| rendezvous | 15 | 9 | 5 |
| scattering | 1 | 2 | 0 |
| subgraph-counting-agents | 4 | 0 | 0 |
| treasure-hunt | 8 | 4 | 0 |
| uniform-circle-formation | 2 | 1 | 0 |

### Every remaining row

Status is the tracker class (`stated`, `restricted`, `proved`, ...); a lower bound marked "— (no obligation)" is not emitted at all (its comment in `Claims.lean` keeps the survey's words).

| family | kind | obligation | measure | survey value | cause | status |
|---|---|---|---|---|---|---|
| black-hole-search | lower | — | time | `\text{NP-hard}` | prose | — (no obligation) |
| black-hole-search | result | `obligation_DiLuna2025Byzantine_byzantine_0` | agents | `2f+2` | faults | stated |
| black-hole-search | result | `obligation_DiLuna2025Byzantine_byzantine_0` | time | `O(n+f)` | faults | stated |
| black-hole-search | result | `obligation_DiLuna2025Byzantine_byzantine_whiteboards_0` | agents | `(f+1)(\Delta+1)` | faults | stated |
| black-hole-search | result | `obligation_DiLuna2025Byzantine_byzantine_whiteboards_0` | time | `O(m+f)` | faults | stated |
| broadcast-agents | lower | — | agents | `\min_v \deg(v)` | undefined | — (no obligation) |
| broadcast-agents | lower | — | agents | `\|B\|` | undefined | — (no obligation) |
| broadcast-agents | lower | — | time | `\lceil D/2 \rceil` | diameter | — (no obligation) |
| centralised-transformations | result | `obligation_Michail2019Transformation_rotation_0` | moves | `\text{decidable in P}` | prose | stated |
| collaborative-exploration | lower | — | time | `\Omega\big(\tfrac{\log k}{\log\log k}\,(\tfrac nk + D)\big)` | diameter | — (no obligation) |
| collaborative-exploration | lower | — | time | `\Omega(\log^2 k)\cdot(n+kD)` | diameter | — (no obligation) |
| collaborative-exploration | lower | — | time | `D^2/3` | diameter | — (no obligation) |
| collaborative-exploration | lower | — | time | `\Omega(D)` | diameter | — (no obligation) |
| collaborative-exploration | lower | — | time | `D(1+\tfrac1{\gamma}-o(1))` | diameter | — (no obligation) |
| collaborative-exploration | lower | — | time | `D(1+\tfrac2c-o(1))` | diameter | — (no obligation) |
| collaborative-exploration | result | `obligation_Dereniowski2015Fast_large_global_0` | time | `D(1+\tfrac{1}{\gamma-1}+o(1))` | diameter | stated |
| collaborative-exploration | result | `obligation_Dereniowski2015Fast_large_local_0` | time | `D(1+\tfrac{2}{\gamma-1}+o(1))` | diameter | stated |
| collaborative-exploration | result | `obligation_Mutzari2026Competitive_connected_0` | time | `O(\min(\sqrt{D}, k^{1/3})\log k)\cdot\text{optimal}` | prose | stated |
| collision-free-exploration | lower | — | time | `\Omega(n\Delta^*)` | spanning-degree | — (no obligation) |
| collision-free-exploration | result | `obligation_Bhagat2025Deterministic_two_radius_2_0` | time | `O(X(n)\log n)` | undefined | stated |
| collision-free-exploration | result | `obligation_Czyzowicz2017Collisionfree_map_graphs_0` | time | `O(n\Delta^*)` | spanning-degree | stated |
| collision-free-exploration | result | `obligation_Papin2026Deterministic_two_radius_2_1` | time | `O(X(n))` | undefined | stated |
| convex-hull-amoebots | result | `obligation_Daymude2020Hull_basic_0` | time | `O(B)` | undefined | stated |
| decontamination | lower | — | agents | `\Omega(n/\log n)\cdot\text{opt}` | no proposition | — (no obligation) |
| decontamination | result | `obligation_Bar2026Monotone_dynamic_monotone_0` | agents | `D+2(m-n+1)` | team-from-instance | stated |
| decontamination | result | `obligation_Bar2026Monotone_dynamic_monotone_1` | agents | `D+m-n+1` | team-from-instance | stated |
| decontamination | result | `obligation_Bar2026Monotone_dynamic_monotone_1` | time | `O(\delta(n+m))` | temporal | stated |
| decontamination | result | `obligation_Bar2026Monotone_dynamic_monotone_2` | time | `O(\delta n^2)` | temporal | stated |
| decontamination | result | `obligation_Barriere2002Capture_trees_0` | agents | `\text{optimal}` | team-from-instance | stated |
| dispersion | lower | — | memory | `\Omega(\log L + \log\Delta)` | labels | — (no obligation) |
| dispersion | lower | — | memory | `\Omega(\log L)` | labels | — (no obligation) |
| dispersion | lower | — | time | `\Omega(D^2)` | diameter | — (no obligation) |
| dispersion | lower | — | time | `\Omega(D^2)` | diameter | — (no obligation) |
| dispersion | lower | — | time | `\Omega(k\cdot\min\{k,\phi\})` | directed | — (no obligation) |
| dispersion | lower | — | time | `\Omega(k + \log L)` | labels | — (no obligation) |
| dispersion | lower | — | time | `\Omega(k + \log L)` | labels | — (no obligation) |
| dispersion | result | `obligation_Das2025SilentRing_silent_ring_0` | memory | `O(\log L)` | labels | stated |
| dispersion | result | `obligation_Das2025SilentRing_silent_ring_0` | time | `O(k + \log L)` | labels | stated |
| dispersion | result | `obligation_Gorain2022Silent_silent_0` | memory | `O(\log L + \log\Delta)` | labels | stated |
| dispersion | result | `obligation_Gorain2022Silent_silent_0` | time | `O(k\log L + k^2\log\Delta)` | labels | stated |
| dispersion | result | `obligation_Italiano2022Directed_directed_0` | memory | `\Theta(\log(k+\Delta_{out}))` | directed | restricted |
| dispersion | result | `obligation_Italiano2022Directed_directed_0` | time | `O(k^2\Delta_{out})` | directed | restricted |
| dispersion | result | `obligation_Italiano2022Directed_directed_1` | memory | `O(k\log(k+\Delta_{out}))` | directed | restricted |
| dispersion | result | `obligation_Italiano2022Directed_directed_1` | time | `O(\phi k^2)` | directed | restricted |
| dispersion | result | `obligation_Italiano2022Directed_directed_hop_0` | memory | `O(k\log(k+\Delta_{out}))` | directed | restricted |
| dispersion | result | `obligation_Italiano2022Directed_directed_hop_0` | time | `O(kD)` | diameter | restricted |
| dispersion | result | `obligation_Molla2019Randomness_more_agents_1` | time | `\text{cover time}` | prose | stated |
| dispersion | result | `obligation_Mondal2025SimulatingChirality_dynamic_ring_2` | time | `O(\ell n)` | labels | stated |
| dispersion | result | `obligation_Moses2024Shepherd_strong_byzantine_1` | time | `O(X(n) + n^3)` | undefined | stated |
| dispersion | result | `obligation_Saxena2025PathConnected_dynamic_global_1` | memory | `O(\log\max(k,T))` | temporal | restricted |
| dispersion | result | `obligation_Saxena2025PathConnected_dynamic_global_1` | time | `\Theta(kT)` | temporal | restricted |
| dispersion | result | `obligation_Shintaku2020Knowledge_base_3` | time | `O(\min(m, k\Delta, k^2)\log \ell)` | labels | restricted |
| dynamic-exploration | lower | — | agents | `2\eta+1` | temporal | — (no obligation) |
| dynamic-exploration | result | `obligation_DiLuna2020Dynamic_ring_0` | time | `3N-6` | undefined | stated |
| dynamic-exploration | result | `obligation_Gotoh2021Dynamic_temporal_0` | agents | `2\eta+1` | team-from-instance | stated |
| energy-delivery | lower | — | budget | `3` | measure not in model | — (no obligation) |
| energy-delivery | lower | — | time | `\text{NP-hard}` | prose | — (no obligation) |
| energy-delivery | lower | — | time | `\text{NP-hard}` | prose | — (no obligation) |
| energy-delivery | lower | — | time | `\text{NP-hard}` | prose | — (no obligation) |
| energy-delivery | lower | — | time | `\text{weakly NP-hard}` | prose | — (no obligation) |
| energy-delivery | result | `obligation_Chalopin2014Line_path_0` | time | `O\big(\mathrm{dist}(v_s,v_t)^2\, k^{1+4\log \mathrm{dist}(v_s,v_t)}\big)` | distance | restricted |
| energy-distribution-amoebots | lower | — | time | `\Omega(n/s)` | temporal | — (no obligation) |
| energy-distribution-amoebots | result | `obligation_Weber2023Energy_unfair_1` | time | `O(n^2\,T_A(n))` | temporal | stated |
| evacuation | lower | — | time | `3+\pi/k` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `3+2\pi/k-O(k^{-2})` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `1+\tfrac{2}{\sigma}\arccos\left(-\tfrac{2}{\sigma}\right)+\sqrt{1-\tfrac{4}{\sigma^2}}` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `\text{matching for } v \ge 2.75` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `1+\pi/3+4\sin(\alpha/2)` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `\text{matching}` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `\text{matching}` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `(a+b+c)/2` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `1+\sqrt{2w/(1+w)}` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `1+\sqrt{2w/(1+w)}` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `1+2\pi(f+1)/k` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `3+\pi/k` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `1+2\pi(f+1)/k` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `3+2\pi/k-O(k^{-2})` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `1+2\pi(f+1)/k` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `3+2\pi/k-O(k^{-2})` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `1+2\pi(f+1)/k` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `1+4\pi/k` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `3/2+y` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `1+x+\sqrt{1+(1-2x)^2}` | real-parameter | — (no obligation) |
| evacuation | lower | — | time | `1+\pi/7+5\sin(\pi/7)+\tfrac{w}{w+1}\cos(3\pi/14)` | real-parameter | — (no obligation) |
| evacuation | result | `obligation_Bagheri2019Triangles_triangle_many_wireless_1` | time | `1+\sqrt3/3\ (k \ge 8)` | real-parameter | restricted |
| evacuation | result | `obligation_Bampas2019Speeds_line_two_speeds_f2f_0` | time | `\tfrac{1+3v}{1-v}\ (v \le \tfrac13),\ 9v\ (v \ge \tfrac13)` | real-parameter | restricted |
| evacuation | result | `obligation_Bampas2019Speeds_line_two_speeds_wireless_0` | time | `\tfrac{1+3v}{1-v}\ (v \le \sqrt{17}-4),\ \tfrac{2+v+\sqrt{v^2+8v}}{2}\ \text{above}` | real-parameter | restricted |
| evacuation | result | `obligation_Behrouz2025Byzantine_disk_byzantine_f2f_1` | time | `3+2\pi(f+1)/k+\max_{2\le j\le k} 2(j-1)\sin\bigl(\tfrac{f-j+2}{j-1}\cdot\tfrac{\pi}{k}\bigr)` | real-parameter | restricted |
| evacuation | result | `obligation_Behrouz2025Byzantine_disk_byzantine_wireless_1` | time | `1+2\pi(f+1)/k+\max\{G_e(k^*),H_e(k^*)\}` | real-parameter | restricted |
| evacuation | result | `obligation_Czyzowicz2014Evacuating_disk_many_wireless_0` | time | `3+\pi/k+O(k^{-4/3})` | real-parameter | restricted |
| evacuation | result | `obligation_Czyzowicz2015Wireless_square_boundary_two_wireless_0` | time | `1+x+\sqrt{1+(1-2x)^2}` | real-parameter | restricted |
| evacuation | result | `obligation_Czyzowicz2015Wireless_triangle_boundary_many_wireless_0` | time | `3/2+y` | real-parameter | restricted |
| evacuation | result | `obligation_Czyzowicz2015Wireless_triangle_two_wireless_0` | time | `3/2+y` | real-parameter | restricted |
| evacuation | result | `obligation_Czyzowicz2018Priority_disk_priority_0` | time | `2+4(\sqrt2-1)\pi/\sigma` | real-parameter | restricted |
| evacuation | result | `obligation_Georgiou2019SearchFetch_fetch_two_f2f_0` | time | `1+\pi-\alpha/2+3\sin(\alpha/2)` | real-parameter | restricted |
| evacuation | result | `obligation_Georgiou2019SearchFetch_fetch_two_wireless_0` | time | `1+\pi-\alpha+4\sin(\alpha/2)` | real-parameter | restricted |
| evacuation | result | `obligation_Georgiou2023OptimalCircle_disk_search_byzantine_0` | time | `1+4\pi/k` | real-parameter | restricted |
| evacuation | result | `obligation_Georgiou2023OptimalCircle_disk_search_crash_0` | time | `1+2\pi(f+1)/k` | real-parameter | restricted |
| evacuation | result | `obligation_Georgiou2023WeightedLine_line_weighted_f2f_0` | time | `6.60258 \text{ to } 6.82843` | real-parameter | stated |
| evacuation | result | `obligation_Georgiou2023WeightedLine_line_weighted_wireless_0` | time | `1+\sqrt{2w/(1+w)}` | real-parameter | stated |
| evacuation | result | `obligation_Georgiou2025WeightedDisk_disk_weighted_wireless_0` | time | `1+d+\tfrac{2w}{w+1}\sin d` | real-parameter | restricted |
| evacuation | result | `obligation_Georgiou2026Triangle_triangle_two_wireless_1` | time | `(a+b+c)/2` | real-parameter | restricted |
| evacuation | result | `obligation_Lamprou2020Fast_disk_two_speeds_0` | time | `\tfrac{1+2\arccos(-2/v)}{v}+\sqrt{1-4/v^2}` | real-parameter | restricted |
| evacuation | result | `obligation_Leonardos2023Symmetric_disk_byzantine_f2f_0` | time | `3+4\pi/k+2\sin(\pi/k)\ (f=1)` | real-parameter | restricted |
| evacuation | result | `obligation_Leonardos2023Symmetric_disk_byzantine_wireless_0` | time | `3+4\pi/k\ (f=1)` | real-parameter | restricted |
| evacuation | result | `obligation_Leonardos2023Symmetric_disk_crash_f2f_0` | time | `3+2\pi(f+1)/k` | real-parameter | restricted |
| exploration | lower | — | memory | `\omega((\log n)^{1-\varepsilon})` | exponential | — (no obligation) |
| exploration | lower | — | memory | `2\ \text{pebbles}` | unit | — (no obligation) |
| exploration | lower | — | memory | `\Omega(n\log\Delta_{out})` | directed | — (no obligation) |
| exploration | lower | — | time | `\Omega(\phi^2 m)` | directed | — (no obligation) |
| exploration | lower | — | time | `n+\tfrac{n}{\max\{1,T-1\}}(\delta-1)-O(\delta)` | temporal | — (no obligation) |
| exploration | result | `obligation_Adamson2026Exploration_temporal_offline_3` | time | `O(n^{4/3}\,\mathrm{tw}^{9/2}\log^{5/2} n)` | temporal | stated |
| exploration | result | `obligation_Albers2000Exploring_directed_labelled_1` | time | `\phi^{O(\log\phi)}\,m` | directed | stated |
| exploration | result | `obligation_Bender2002Pebble_directed_pebble_known_n_0` | time | `O(N^2 n^6 \Delta_{out}^2)` | directed | stated |
| exploration | result | `obligation_Deng1999Exploring_directed_labelled_0` | time | `\phi^{O(\phi)}\,m` | directed | stated |
| exploration | result | `obligation_Disser2019Pebbles_pebbles_0` | memory | `O(1)\ \text{bits},\ O(\log\log n)\ \text{pebbles}` | unit | stated |
| exploration | result | `obligation_Fleischer2005Exploring_directed_labelled_2` | time | `O(\phi^8 m)` | directed | stated |
| exploration | result | `obligation_Fraigniaud2004Digraphs_directed_pebble_0` | memory | `O(n\Delta_{out}\log n)` | directed | stated |
| exploration | result | `obligation_Fraigniaud2004Digraphs_directed_pebble_0` | time | `\text{exponential}` | prose | stated |
| exploration | result | `obligation_Ilcinkas2018Ring_dynamic_ring_0` | time | `n+\tfrac{n}{\max\{1,T-1\}}(\delta-1)+O(\delta)` | temporal | stated |
| exploration | result | `obligation_Kammer2026Weisfeiler_temporal_offline_1` | time | `O(\sigma n\log^3 n)` | temporal | stated |
| exploration | result | `obligation_Lahtin2026Exploration_temporal_offline_2` | time | `O(\mu n\log\mu)` | temporal | stated |
| exploration | result | `obligation_Pattanayak2024Memoryless_memoryless_pebbles_0` | memory | `0\ \text{bits},\ 2\ \text{pebbles}` | unit | stated |
| exploration | result | `obligation_Sudo2026Tight_dynamic_labelled_1` | time | `O(\zeta m + n\log^2 n)` | temporal | stated |
| exploration-luminous | lower | — | agents | `f+2` | faults | — (no obligation) |
| exploration-luminous | lower | — | agents | `3f+3` | faults | — (no obligation) |
| exploration-luminous | lower | — | agents | `2f+2` | faults | — (no obligation) |
| exploration-recolourable | lower | — | colours | `\deg(v)\ \text{at each node } v` | undefined | — (no obligation) |
| exploration-recolourable | result | `obligation_Bampas2009LockIn_rotor_router_designer_0` | colours | `\deg(v)` | undefined | untracked |
| exploration-recolourable | result | `obligation_Yanovski2003Ant_rotor_router_0` | colours | `\deg(v)` | undefined | untracked |
| exploration-recolourable | result | `obligation_Yanovski2003Ant_rotor_router_0` | time | `O(mD)` | diameter | untracked |
| gathering | lower | — | time | `\Omega(\Delta_0)` | plane-diameter | — (no obligation) |
| gathering | lower | — | time | `\Omega(\Delta_0)` | plane-diameter | — (no obligation) |
| gathering | lower | — | time | `\Omega(\Delta_0^2)` | plane-diameter | — (no obligation) |
| gathering | result | `obligation_Castenow2022Unifying_limited_fsync_1` | time | `O(\Delta_0^2)` | plane-diameter | stated |
| gathering | result | `obligation_Poudel2021TimeOptimal_limited_compass_rigid_0` | time | `O(\Delta_0)` | plane-diameter | stated |
| gathering | result | `obligation_Poudel2021TimeOptimal_limited_one_axis_0` | time | `O(\Delta_0)` | plane-diameter | stated |
| gathering-graphs | lower | — | team | `f+2` | faults | — (no obligation) |
| gathering-graphs | lower | — | team | `f+1` | faults | — (no obligation) |
| gathering-graphs | lower | — | team | `f+2` | faults | — (no obligation) |
| gathering-graphs | result | `obligation_Bouchard2016Byzantine_byzantine_1` | agents | `f+1` | team-from-instance | stated |
| gathering-graphs | result | `obligation_Bouchard2022Polynomial_byzantine_2` | time | `\text{poly}(n,\log\lambda)` | labels | stated |
| gathering-graphs | result | `obligation_Devismes2026Homonymous_homonymous_0` | time | `\text{poly}(n,\log\lambda)` | labels | stated |
| gathering-graphs | result | `obligation_Dieudonne2014Mischief_byzantine_0` | agents | `2f+1` | team-from-instance | stated |
| gathering-graphs | result | `obligation_Dieudonne2014Mischief_weak_byzantine_0` | agents | `f+2` | team-from-instance | stated |
| gathering-graphs | result | `obligation_Dieudonne2014Mischief_weak_byzantine_0` | time | `\text{poly}(n,\log L)` | labels | stated |
| gathering-oblivious-graphs | lower | — | time | `\Omega(d)` | distance | — (no obligation) |
| gathering-oblivious-graphs | lower | — | time | `\Omega(d)` | distance | — (no obligation) |
| gathering-oblivious-graphs | result | `obligation_Cicerone2025Gathering_infinite_grid_rr_0` | time | `O(d)` | distance | stated |
| gathering-oblivious-graphs | result | `obligation_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0` | time | `O(\ell\,d + n)` | labels | stated |
| leader-election-amoebots | result | `obligation_Derakhshandeh2015Leader_randomized_chirality_0` | time | `O(L_{max})` | labels | restricted |
| leader-election-amoebots | result | `obligation_Dufoulon2021Efficient_deterministic_chirality_0` | time | `O(L_{out}+D)` | diameter | restricted |
| leader-election-amoebots | result | `obligation_Emek2019Deterministic_deterministic_none_0` | time | `O(L_{out}n^2)` | labels | restricted |
| linear-search | lower | — | time | `1+\frac{2m^m}{(m-1)^{m-1}}` | real-parameter | — (no obligation) |
| linear-search | lower | — | time | `\min_{\gamma>1}\Bigl(1+\frac{2}{m}\cdot\frac{1+\gamma+\dots+\gamma^{m-1}}{\ln\gamma}\Bigr)` | real-parameter | — (no obligation) |
| linear-search | lower | — | time | `2\rho^{\rho}/(\rho-1)^{\rho-1}+1` | real-parameter | — (no obligation) |
| linear-search | lower | — | time | `\text{matching}` | real-parameter | — (no obligation) |
| linear-search | result | `obligation_BaezaYates1993Searching_rays_0` | time | `1+\frac{2m^m}{(m-1)^{m-1}}` | real-parameter | stated |
| linear-search | result | `obligation_Bampas2019Speeds_two_speeds_1` | time | `\text{optimal for every speed ratio}` | prose | restricted |
| linear-search | result | `obligation_Chrobak2015GroupSearch_two_speeds_0` | time | `9\ (v \ge 1/3)` | real-parameter | restricted |
| linear-search | result | `obligation_Czyzowicz2019FaultyLine_line_crash_0` | time | `2\rho^{\rho}/(\rho-1)^{\rho-1}+1` | real-parameter | restricted |
| linear-search | result | `obligation_Czyzowicz2021Byzantine_line_byzantine_0` | time | `\text{depends on } f/k` | prose | restricted |
| linear-search | result | `obligation_Kao1996Randomized_rays_randomized_0` | time | `\min_{\gamma>1}\Bigl(1+\frac{2}{m}\cdot\frac{1+\gamma+\dots+\gamma^{m-1}}{\ln\gamma}\Bigr)` | real-parameter | stated |
| map-construction | result | `obligation_Chalopin2010Map_single_0` | memory | `O(N^6\Delta^2\log N)` | undefined | untracked |
| map-construction | result | `obligation_Chalopin2010Map_single_0` | time | `O(N^6\Delta^2\log N)` | undefined | untracked |
| map-construction | result | `obligation_Chalopin2010Map_single_1` | memory | `O(N^3\Delta^2\log N\log\Delta)` | undefined | untracked |
| map-construction | result | `obligation_Chalopin2010Map_single_1` | time | `O(N^6\Delta^3\log N)` | undefined | untracked |
| moving-target-search | lower | — | time | `\frac{(3+u)^2}{(1-u)^2}` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `\frac{3-u}{1-u}` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `\frac{3+u}{1+u}\ (u \le 1),\ 1+\frac{1}{u}\ (u \ge 1)` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `1+\frac1u\ (u \ge \tfrac13),\ \frac{(3-u)^2}{(1+u)^2}\ (u < \tfrac13)` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `\text{not } O\big((1-u)^{-4+\varepsilon}\big)` | prose | — (no obligation) |
| moving-target-search | lower | — | time | `\frac{3-u}{1-u}` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `\text{not } O\big((1-u)^{-4+\varepsilon}\big)` | prose | — (no obligation) |
| moving-target-search | lower | — | time | `\frac{(3+u)^2}{(1-u)^2}` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `\frac{3-u}{1-u}` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `1+\frac1u` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `\frac{3-u}{1-u}` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `\frac{3+u}{1+u}\ (u \le 1),\ 1+\frac{1}{u}\ (u \ge 1)` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `\frac{3-u}{1-u}` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `\frac{3+u}{1+u}\ (u \le 1),\ 1+\frac{1}{u}\ (u \ge 1)` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `\frac{3-u}{1-u}` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `1+\frac1u` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `3+2\sqrt2\ (u = 0)` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `1+\frac{2}{1-u}` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `1+\frac1u` | real-parameter | — (no obligation) |
| moving-target-search | lower | — | time | `(m-1)+2+2\sqrt2\ (u = 0)` | real-parameter | — (no obligation) |
| moving-target-search | result | `obligation_Alpern2003Theory_line_one_away_speed_0` | time | `\frac{(3+u)^2}{(1-u)^2}` | real-parameter | restricted |
| moving-target-search | result | `obligation_Coleman2022Line_line_one_away_distance_0` | time | `5\ (u \le \tfrac12),\ 1+\frac{16\log^2\frac{1}{1-u}}{(1-u)^4}\ (u > \tfrac12)` | real-parameter | restricted |
| moving-target-search | result | `obligation_Coleman2022Line_line_one_away_full_0` | time | `\frac{3-u}{1-u}` | real-parameter | restricted |
| moving-target-search | result | `obligation_Coleman2022Line_line_one_away_none_0` | time | `1+\frac{16}{d}\,(\log\log M+3)\,M^8\log^2 M` | real-parameter | restricted |
| moving-target-search | result | `obligation_Coleman2022Line_line_one_toward_full_0` | time | `\frac{3+u}{1+u}\ (u \le 1),\ 1+\frac{1}{u}\ (u \ge 1)` | real-parameter | restricted |
| moving-target-search | result | `obligation_Coleman2022Line_line_one_toward_none_0` | time | `1+\frac1u` | real-parameter | restricted |
| moving-target-search | result | `obligation_Coleman2022Line_line_one_toward_speed_0` | time | `1+\frac1u\ (u \ge \tfrac13),\ \frac{(3-u)^2}{(1+u)^2}\ (u < \tfrac13)` | real-parameter | restricted |
| moving-target-search | result | `obligation_Coleman2024Linear_line_one_away_distance_1` | time | `9\ (u \le \tfrac34),\ 56.18\,(1-u)^{-4+(\log_2\log_2\frac{1}{1-u})^{-2}}\ (u > \tfrac34)` | real-parameter | restricted |
| moving-target-search | result | `obligation_Coleman2024Linear_line_one_away_none_1` | time | `1+\frac{8}{d}\ (E \le 4),\ 1+\frac{56.18\,E^{4-(\log_2\log_2 E)^{-2}}-1}{d}\ (E > 4)` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2025Linear_line_two_sr_away_distance_0` | time | `1+O(M^{10/3}\log M),\ M = \tfrac{1}{1-u}` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2025Linear_line_two_sr_away_none_0` | time | `1+O(M^{16/3}\log M\,(\log\log M)^{3/2})` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2025Linear_line_two_sr_away_speed_0` | time | `\frac{\sqrt{u^2-2u+2}+1}{\sqrt{u^2-2u+2}-1}` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2025Linear_line_two_sr_toward_none_0` | time | `1+\frac1u` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2025Linear_line_two_sr_toward_speed_0` | time | `\frac{\sqrt{u^2+2u+2}+1}{\sqrt{u^2+2u+2}-1}\ (u \le \tfrac13),\ 1+\frac1u\ (u \ge \tfrac13)` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Capturing_rays_two_f2f_away_distance_0` | time | `1+O\bigl(M^{2^{(m+2)/2}}\log^2 M\bigr),\ M = \tfrac{1}{1-u}\ (m \text{ even})` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Capturing_rays_two_f2f_away_none_0` | time | `1+O\bigl(M^{2^{(m+4)/2}}\log^2 M\log\log M\bigr)\ (m \text{ even})` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Capturing_rays_two_f2f_away_speed_0` | time | `1+\frac{(m+2)^{(m+2)/2}(1+u)^{m/2}}{m^{m/2}(1-u)^{(m+2)/2}}\ (m \text{ even})` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Capturing_rays_two_sr_away_distance_0` | time | `O(M)+O\bigl(M^{2^{(m+1)/2}+1}\log^2 M\bigr),\ M = \tfrac{1}{1-u}\ (m \text{ odd})` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Capturing_rays_two_sr_away_none_0` | time | `O\bigl(\tfrac{1}{1-u}\bigr)+O\Bigl(\frac{\log\log M}{d(1-u)}\log^2 M\,M^{2^{(m+3)/2}}\Bigr)\ (m \text{ odd})` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Capturing_rays_two_sr_away_speed_0` | time | `\frac{2}{1-u}+\frac{(m-1)(1+u^2)}{(1+u)(1-u)}\Bigl(\frac{(m+1)(1+u)}{(m-1)(1-u)}\Bigr)^{(m+1)/2}\ (m \text{ odd})` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Linear_line_two_f2f_away_distance_0` | time | `O(M^8\log^2 M),\ M = \tfrac{1}{1-u}` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Linear_line_two_f2f_away_full_0` | time | `\frac{3-u}{1-u}` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Linear_line_two_f2f_away_none_0` | time | `12M^7 + 192(\log\log M+3)M^{10}\log^2 M/d` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Linear_line_two_f2f_away_speed_0` | time | `\frac{(3+u)^2}{(1-u)^2}` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Linear_line_two_f2f_toward_full_0` | time | `\frac{3+u}{1+u}\ (u \le 1),\ 1+\frac{1}{u}\ (u \ge 1)` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Linear_line_two_f2f_toward_none_0` | time | `1+\frac1u` | real-parameter | restricted |
| moving-target-search | result | `obligation_Jawhar2026Linear_line_two_f2f_toward_speed_0` | time | `\frac{(3-u)^2}{(1+u)^2}\ (u<\tfrac13),\ 1+\frac1u\ (u \ge \tfrac13)` | real-parameter | restricted |
| near-gathering | lower | — | time | `\Omega(\Delta_0^2)` | plane-diameter | — (no obligation) |
| near-gathering | result | `obligation_Castenow2022Unifying_ssync_disoriented_0` | time | `O(\Delta_0^2)` | plane-diameter | stated |
| oblivious-exploration | result | `obligation_DAngelo2015Unified_ring_exclusive_perpetual_2` | agents | `5 \le k \le n - 3` | relation | stated |
| online-exploration | lower | — | time | `\min(\vartheta, 2)` | temporal | — (no obligation) |
| online-exploration | lower | — | time | `\tfrac{1+\vartheta}{2}` | temporal | — (no obligation) |
| online-exploration | result | `obligation_Gehnen2025Graph_estimates_0` | time | `\vartheta` | temporal | stated |
| online-exploration | result | `obligation_Gehnen2025Graph_estimates_complete_0` | time | `\tfrac{1+\vartheta}{2}` | temporal | stated |
| patrolling | lower | — | time | `\text{partition is not optimal}` | prose | — (no obligation) |
| patrolling | lower | — | time | `L \le \sum_i \frac{v_i}{1+v_i/v_{\max}} < 2\times\text{partition}` | prose | — (no obligation) |
| patrolling | lower | — | time | `L \le \sum_i v_i` | real-parameter | — (no obligation) |
| patrolling | lower | — | time | `(f+1)\|E\|/k` | real-parameter | — (no obligation) |
| patrolling | lower | — | time | `\text{NP-hard}` | prose | — (no obligation) |
| patrolling | result | `obligation_Czyzowicz2011Patrolling_circle_0` | time | `\text{cyclic optimal for } k \le 4` | prose | stated |
| patrolling | result | `obligation_Czyzowicz2011Patrolling_circle_two_way_0` | time | `\tfrac{36}{35}\times\text{simple}` | prose | stated |
| patrolling | result | `obligation_Czyzowicz2011Patrolling_segment_0` | time | `\text{partition optimal for } k=2` | prose | restricted |
| patrolling | result | `obligation_Czyzowicz2017Patrolmen_graph_faulty_0` | time | `(f+1)\,\mathrm{CPT}(G)/k` | real-parameter | stated |
| patrolling | result | `obligation_Dumitrescu2014Fence_circle_1` | time | `\text{cyclic not optimal}` | prose | stated |
| patrolling | result | `obligation_Dumitrescu2014Fence_circle_two_way_1` | time | `\to\tfrac32\times\text{simple}` | prose | stated |
| patrolling | result | `obligation_Dumitrescu2014Fence_segment_2` | time | `\to\tfrac{25}{24}\times\text{partition}` | prose | stated |
| patrolling | result | `obligation_Haeupler2019Optimal_circle_3` | time | `\frac{1}{33\ln\log_2 k}\sum_i v_i` | real-parameter | stated |
| patrolling | result | `obligation_Haeupler2019Optimal_segment_4` | time | `\to 2\times\text{partition}` | prose | stated |
| patrolling | result | `obligation_Kawamura2015Fence_segment_1` | time | `\text{partition optimal for } k=2,3` | prose | restricted |
| patrolling | result | `obligation_Kawamura2020Simple_circle_2` | time | `\tfrac{21}{20}\times\text{simple}` | prose | restricted |
| patrolling | result | `obligation_Kawamura2020Simple_segment_3` | time | `\tfrac43\times\text{partition}` | prose | restricted |
| pattern-formation | result | `obligation_Alsaedi2025Pattern_fat_randomized_fsync_0` | time | `O(n)+O(\kappa\log n)` | temporal | restricted |
| pattern-sequences | lower | — | colours | `\max\{\alpha(S)/\min_i\alpha(S_i),\ \mu(S)^{1/\alpha(S)}\}` | temporal | — (no obligation) |
| pattern-sequences | lower | — | colours | `\text{with } c \text{ colours, length} \le \tbinom{n+c-1}{c-1}` | relation | — (no obligation) |
| pattern-sequences | result | `obligation_Das2020Luminous_lights_async_0` | colours | `\alpha(S)+\mu(S)+O(1)` | temporal | stated |
| pattern-sequences | result | `obligation_Feletti2026Dancing_dancing_sequential_0` | colours | `c \ge 4` | relation | stated |
| rendezvous | lower | — | memory | `\Omega(\log \nu+\log\log n)` | temporal | — (no obligation) |
| rendezvous | lower | — | time | `\Omega(\log \lambda)` | labels | — (no obligation) |
| rendezvous | lower | — | time | `\Omega(n+\log \lambda)` | labels | — (no obligation) |
| rendezvous | lower | — | time | `\Omega(\mathrm{ball}(d)+d\log L)` | labels | — (no obligation) |
| rendezvous | lower | — | time | `\Omega(\mathrm{ball}(d)+d\log L)` | labels | — (no obligation) |
| rendezvous | lower | — | time | `\Omega(d\log \lambda)` | labels | — (no obligation) |
| rendezvous | lower | — | time | `\Omega(d\log^*\sigma_{\max})` | labels | — (no obligation) |
| rendezvous | lower | — | time | `\Omega(\max(W,\log L))` | labels | — (no obligation) |
| rendezvous | lower | — | time | `2^{\Omega(d)}` | distance | — (no obligation) |
| rendezvous | result | `obligation_Bhagat2024Deterministic_labelled_infinite_trees_0` | time | `O(\mathrm{ball}(d)\log L)` | labels | restricted |
| rendezvous | result | `obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0` | time | `O(d\log L)` | labels | restricted |
| rendezvous | result | `obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_1` | time | `O(d^2+\log^2 L)` | labels | restricted |
| rendezvous | result | `obligation_Bourreau2026Optimal_node_labels_paths_1` | time | `O(d\log^*\sigma_{\min})` | labels | stated |
| rendezvous | result | `obligation_Dessmark2006Deterministic_labelled_0` | time | `O(n^5\sqrt{\tau\log \lambda}\,\log n+n^{10}\log^2 n\log \lambda)` | labels | stated |
| rendezvous | result | `obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0` | time | `O(d\log \lambda)` | labels | restricted |
| rendezvous | result | `obligation_Dessmark2006Deterministic_labelled_trees_0` | time | `O(n+\log \lambda)` | labels | restricted |
| rendezvous | result | `obligation_Dieudonne2015Polynomial_async_2` | time | `\text{poly}(n,\log \lambda)` | labels | stated |
| rendezvous | result | `obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0` | memory | `O(\log \nu+\log\log n)` | temporal | stated |
| rendezvous | result | `obligation_Kowalski2008Meet_labelled_1` | time | `O(\log^3 \lambda+n^{15}\log^{12}n)` | labels | stated |
| rendezvous | result | `obligation_Miller2025Fast_node_labels_paths_0` | time | `O(d^2(\log^*\sigma_{\max})^3)` | labels | stated |
| rendezvous | result | `obligation_Miller2025Fast_node_labels_paths_2` | time | `O(d\log^*\sigma_{\max})` | labels | stated |
| rendezvous | result | `obligation_Pattanayak2024Treasure_infinite_degrees_0` | time | `O((W\log L)^3)` | labels | stated |
| rendezvous | result | `obligation_Pelc2019Time_anonymous_1` | time | `(n+\tau)^{O(n+\tau)}` | temporal | stated |
| rendezvous | result | `obligation_TaShma2014Deterministic_labelled_2` | time | `\tilde O(n^5\log \lambda)` | labels | stated |
| scattering | lower | — | time | `\text{not } O(1)` | prose | — (no obligation) |
| scattering | lower | — | time | `\Omega(g^2)` | undefined | — (no obligation) |
| scattering | result | `obligation_Izumi2018Connectivity_limited_0` | time | `O(\min\{n,g^2+\log n\})` | undefined | stated |
| subgraph-counting-agents | result | `obligation_Chand2025Butterfly_butterflies_0` | memory | `O(\Delta\log L)` | labels | stated |
| subgraph-counting-agents | result | `obligation_Chand2025Butterfly_butterflies_0` | time | `O(n\log L + \Delta)` | labels | stated |
| subgraph-counting-agents | result | `obligation_Chand2026Triangle_triangles_0` | memory | `O(\Delta\log L)` | labels | stated |
| subgraph-counting-agents | result | `obligation_Chand2026Triangle_triangles_0` | time | `O(n\log^2 n + \Delta\log L)` | labels | stated |
| treasure-hunt | lower | — | memory | `\Omega(d\log(m/C))` | distance | — (no obligation) |
| treasure-hunt | lower | — | time | `\Omega(w(s,v^*))` | distance | — (no obligation) |
| treasure-hunt | lower | — | time | `\Omega(e(d))` | distance | — (no obligation) |
| treasure-hunt | lower | — | time | `\Omega(d\log\Delta)` | distance | — (no obligation) |
| treasure-hunt | result | `obligation_Bouchard2023Almost_labelled_0` | time | `O(e(d)\log d)` | distance | stated |
| treasure-hunt | result | `obligation_Gorain2022Pebble_pebbles_0` | memory | `O(d\log\Delta)\ \text{pebbles}` | unit | stated |
| treasure-hunt | result | `obligation_Gorain2022Pebble_pebbles_0` | time | `O(d\log\Delta+\log^3\Delta)` | distance | stated |
| treasure-hunt | result | `obligation_Miller2015Tradeoffs_advice_0` | memory | `O(d\log(d\cdot m/C)+\log\log m)` | distance | stated |
| treasure-hunt | result | `obligation_Miller2015Tradeoffs_advice_0` | time | `C` | undefined | stated |
| treasure-hunt | result | `obligation_Pattanayak2024Treasure_infinite_degrees_0` | time | `O(w(s,v^*))` | distance | stated |
| treasure-hunt | result | `obligation_TaShma2014Deterministic_finite_0` | time | `O(n^{2\theta})` | temporal | stated |
| treasure-hunt | result | `obligation_Xin2007Faster_finite_1` | time | `O(n^{\theta(1+1/a)})` | temporal | stated |
| uniform-circle-formation | lower | — | colours | `\Omega(1)` | no proposition | — (no obligation) |
| uniform-circle-formation | result | `obligation_Pattanayak2024TimeColor_opaque_lights_2` | colours | `O(n^{1/2^x})` | exponential | stated |
| uniform-circle-formation | result | `obligation_Pattanayak2024TimeColor_opaque_lights_2` | time | `O(x)` | undefined | stated |

## 10. The second repair: the diameter (6 Nov 2026)

### The model

* `Framework.graphDiameter G := G.diam` (Mathlib's `SimpleGraph.diam`), defined once for the
  simple graph that the graph assemblers carry. It is **total**: `0` on a graph with one node, and
  `0` on a disconnected (or infinite, unbounded) graph, since `diam = ediam.toNat` and
  `⊤.toNat = 0`. The instances of the graph families are connected, so the junk value is never
  the diameter of an admitted instance with two nodes or more. `dist_le_graphDiameter`: on a
  connected finite graph every distance is at most the diameter.
* `Model.diameter : World → ℕ`, a new field with the default `fun _ => 0`. A required field
  would break about 120 model constructions, most of them without a graph. The default is safe
  because the generator reads `D` only in variants whose model sets the field (below).
* Set by the assemblers: `GraphAgents.assemble` (`graphDiameter w.H`, the underlying simple
  graph; the dispersion, exploration, BFS, leader-election, MIS, collaborative-exploration, …
  models), `BroadcastAgents.assemble` (`w.G`), `EnergyDelivery.assemble` (`w.G`),
  `CollisionFree.assemble` (`CFGraph.toSimpleGraph`, the graph under the ports),
  `DecidingAgents.assemble` (`SimpleGraph.fromRel` of `PGraph.Adj`), and `BlackHole.assemble`
  (`BlackHole.diameter`: the simple graph under the ports, for both topologies). It is carried by
  `Model.teamFromInstance` (so by every `assembleT`), `withBoundFixed` (the `bound-n` models),
  `GraphRobots.restrictModel`, and `Model.excluding` (a `with` update). `DynamicGraph` assembles no
  `Model`, so it gets nothing. The `GraphRobots` ring/grid/torus models and the plane and amoebot
  models keep the default: none of their rows reads `D`.

### The generator

* `scripts/formalize.py`: `DIAMETER_VARIANTS`, a reviewed table of ten (family, variant)
  pairs with the reason for each. For these variants only, `params()` adds `D ↦ M.diameter w` to
  the size parameters, and `\Delta^D` is read as `M.degree w ^ M.diameter w` (the one parameter
  read as an exponent). `diameter_scope` stops the generator when a variant in the table is not
  static and undirected any more, or when its family is not assembled by one of
  `DIAMETER_ASSEMBLERS` (checked against `generate_models.FAMILIES`). Entries that match no
  variant also stop it.
* The ten variants are `bfs-agents/dispersed`, `broadcast-agents/static`,
  `dispersion/{tree, tree-rooted, anonymous-randomized}`, `exploration/{perpetual, one-pebble}`,
  `leader-election-agents/known-n-delta`, `mis-agents/known-n-delta` and
  `collision-free-exploration/two-presence-pebbles`. In each the source's `D` is the diameter, or
  a distance at most the diameter (broadcast: the distance of the farthest agent from the source;
  [Augustine2018Tradeoffs]: the proof bounds the depth). An upper bound `O(f(D))` with `f`
  monotone is then implied by the source. For [Disser2020General]'s `Ω(D²)`, the source's `D` is
  the height of the tree, at least half its diameter, so `Ω(diam²)` is implied as well.
* `broadcast_team_shape` kept only the team of a `Claim` and reset the three other slots to
  `Bound.finite`; that would have dropped `O(D)` again. It now keeps the slots and accepts only
  the reviewed ones. The new lower bound `⌈D/2⌉` of [Moses2026Broadcasting] has a reviewed
  shape: the generic `∃ w, D/2 ≤ time` is degenerate (an instance of diameter 1 meets it). The
  reviewed shape asks for admitted instances of **every** large diameter (`N ≤ D`), with the
  ceiling `(D + 1) / 2` and an unbounded time counting as large. The input-team `Ω`-shapes
  (`NeedsOmegaTimeT`) already have such a growth clause (`N ≤ f w`).
* Not read: the dynamic broadcast variant (which snapshot?), the directed dispersion variants,
  collaborative exploration (the `D` there is the depth from the root; `measures.depth`), and the
  plane `Δ₀`. See §6.

### Statements that changed (10), and new obligations (6)

The definitions of `Claims.lean` were compared one by one before and after.

**bfs-agents**: `obligation_Chand2025Trees_dispersed_0`: time `Bound.finite` →
`Bound.bigO (min (D·Δ) (m log n) + n log n + Δ log² n)`.

**broadcast-agents**:
- `obligation_Das2026Broadcast_static_0`: `ClaimT M (Bound.exact 2) … (Bound.finite)` →
  `… (Bound.bigO (fun w => M.diameter w))`.
- `obligation_lb_Moses2026Broadcasting_static_0` (**new**): `∀ alg, (∀ w, M.admits alg w →
  M.Solves alg w) → ∀ N, ∃ w, M.admits alg w ∧ N ≤ M.diameter w ∧ (¬ M.timeBounded alg w ∨
  (M.diameter w + 1) / 2 ≤ M.time alg w)`.
- `obligation_optimal_time_static` (**new**): the `O(D)` claim ∧ the lower bound above.

**collision-free-exploration**: `obligation_Das2025Collisionfree_two_presence_pebbles_0`: time
`Bound.finite` → `Bound.bigO (fun w => M.degree w ^ M.diameter w)`.

**dispersion**:
- `obligation_Augustine2018Tradeoffs_tree_rooted_0`: time `Bound.finite` → `O(D²)`.
- `obligation_optimal_memory_tree_rooted`: its claim half, the same.
- `obligation_Molla2019Randomness_anonymous_randomized_0`: memory `Bound.finite` →
  `O(max (log Δ) (log D))`.
- `obligation_lb_Disser2020General_tree_0` and `obligation_lb_Disser2020General_tree_rooted_0`
  (**new**): `NeedsOmegaTimeT M (fun w => M.diameter w ^ 2)`.

**exploration**:
- `obligation_Fraigniaud2005Automaton_perpetual_0` and `obligation_Fraigniaud2005Space_one_pebble_0`:
  memory `Bound.finite` → `O(D · log Δ)`.
- `obligation_lb_Fraigniaud2005Automaton_perpetual_0` (**new**):
  `NeedsOmega M bits (fun w => M.diameter w * Nat.log2 (M.degree w))`.
- `obligation_optimal_memory_perpetual` (**new**): `ThetaBound` of the two.

**leader-election-agents** `obligation_Kshemkalyani2026Leader_known_n_delta_0` and **mis-agents**
`obligation_Kshemkalyani2026Leader_known_n_delta_1`: time `Bound.finite` →
`O(n log² n + D·Δ·log n)`.

### Status changes

| family | row | before | after | reason |
|---|---|---|---|---|
| broadcast-agents | `obligation_Das2026Broadcast_static_0` | PROVED (WEAKENED: THE GENERATOR LOST THE TIME BOUND O(D)) | **PROVED** | the generated statement carries `O(D)` again, and the existing algorithm meets it: `meetAlg` meets within the distance of the two agents (`Core.meet_static_time`), so its time is at most the diameter on every admitted instance (`Core.meet_time_le_diameter`); `TeamShapes.static_two_time`, booked as `Proofs.obligation_Das2026Broadcast_static_0` |
| broadcast-agents | `obligation_lb_Moses2026Broadcasting_static_0` | (not emitted) | STATED ONLY | new |
| broadcast-agents | `obligation_optimal_time_static` | (not emitted) | PARTIAL | new; the upper half is `Proofs.obligation_optimal_time_static_upper` (= `static_two_time`) |
| dispersion | `obligation_Augustine2018Tradeoffs_tree_rooted_0` | PROVED (WEAKENED) | STATED ONLY | time `O(D²)` restored; the rotor program's time is not bounded, and the group DFS's `4k + 3` rounds are not `O(D²)` (a star has `D = 2`); the proof is kept, with the old statement written out, as `UniformRotorUpper.obligation_Augustine2018Tradeoffs_tree_rooted_0_rotor_weakened` |
| dispersion | `obligation_lb_Disser2020General_tree_0`, `obligation_lb_Disser2020General_tree_rooted_0` | (not emitted) | STATED ONLY | new |
| exploration | `obligation_lb_Fraigniaud2005Automaton_perpetual_0`, `obligation_optimal_memory_perpetual` | (not emitted) | STATED ONLY | new |

The other changed statements were STATED ONLY and stay so, with a dated note in their trackers.

Counts (`build_progress.family_counts`), before → after:

| family | before | after |
|---|---|---|
| broadcast-agents | proved 3, restricted 2, vacuous 5, stated 10 | proved 4, restricted 1, vacuous 5, partial 1, stated 11 |
| dispersion | proved 12, restricted 25, stated 132 | proved 12, restricted 24, stated 135 |
| exploration | proved 8, stated 59 | proved 8, stated 61 |
| bfs-agents, leader-election-agents, mis-agents, collision-free-exploration | stated 1; stated 4; stated 5; proved 10, vacuous 2, stated 17 | unchanged |

### Dropped bounds after the second repair

**289** findings (302 before): 175 result slots (7 of them deliberate) and 114 lower bounds
(111 not parsed). The 13 restored are 9 result slots (the result statements above) and 4 lower
bounds, now emitted (broadcast `static`, dispersion `tree` and `tree-rooted`, exploration
`perpetual`). By cause:
diameter 37 → 14, and 10 of the 37 were not graph diameters (`Δ₀`, `Δ*`). The tables of §9 are
the new ones.

### Caveats

* `NeedsOmega` (the shape of the exploration family, which is not an input-team family) has its
  growth clause on the **size**, not on `f`. For `Ω(D log Δ)` that is not degenerate: a graph of
  `n` nodes, degree `Δ` and diameter `D` has `n ≤ Δ^D + 1` nodes, so `D log Δ` grows with `n`. A
  lower bound in `D` alone would need the `N ≤ f w` clause of the `T` shapes. No such row is
  emitted outside the input-team families.
* `CollisionFreeExploration/TeamShapes.lean` keeps its hand-written `ClaimsT` copy without the time
  (see §7).
* The broadcast `⌈D/2⌉` row (21 in the tracker) is the next cheap one: on a path of `N + 1` nodes
  with the two agents at its ends, two agents close their distance by at most two per round.

### Checks

* `.venv/bin/python scripts/formalize.py --out <scratchpad>/Claims.new.lean`: the dry run;
  `Claims.lean` was compared definition by definition (10 changed, 6 new). Then the generator
  was run in place. `generate_models.py` and `generate_models.py --check`: every generated file is
  up to date (no model file changed).
* `scripts/audit_dropped_bounds.py`: 289 findings. Its classifier now has `plane-diameter` and
  `spanning-degree`. The before figures (302) come from the same classifier run on the generator
  of commit 32b35dc.
* `site/build_progress.py` rebuilt `site/progress.html`. `cd site && python -m unittest
  test_progress_snapshot`: 33 OK. `scripts/test_formalize_sector.py` 11 OK,
  `scripts/test_linked_source_drift.py` 20 OK, `scripts/test_formalize_bounds.py` 13 OK (3 new
  tests of the diameter scope).
* `lake build MobilityMatters`: exit 0. `lake env lean scripts/audit_axioms.lean`: 0
  non-standard axioms.
