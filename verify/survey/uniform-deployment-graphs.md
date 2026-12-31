# Uniform deployment on graphs: the status of the family's obligations

**6 November 2026 (first tracker; assembler; six rows proved).** Before this the family had no
model, no tracker row and no Lean work. Nothing transfers from `ring-deployment` (robots in
the plane, `GraphRobots`) or from `Assemble/DynamicGraph.lean` (a blocking kernel for teams on
`SimpleGraph`s, no tokens, no deployment goal).

What was added:

* **Assembler** `MobilityMatters/Assemble/UniformDeployment.lean` (new, this family only). The
  model of agents of [Shibata2022Almost] §2.1. Instance: `n ≥ 3`, `1 ≤ k ≤ n`, a dispersed
  start on `ZMod n` chosen by the adversary. Agents: anonymous, deterministic, `states n k`
  memory states (they know `n` and `k`), chirality; in an activation an agent sees whether a
  token is on its node, the number of agents there, and whether it was blocked; it updates its
  state and tries `cw`, `ccw` or `stay`; halted agents never act. Tokens lie on the homes from
  the start. Direction: on a `directed` ring a `ccw` move is blocked. Dynamics: an adaptive
  adversary removes at most one edge per step (`1-interval`), none (`static`). Timing: `sync`
  (every agent every step) or `async` (every **fair** schedule; atomic activations). Goal:
  `exact` (distinct nodes, evenly spread: next agent at distance in `[⌊n/k⌋, ⌈n/k⌉]`, and all
  halted) or `almost` (ignoring one agent, the others on distinct nodes of an evenly spread
  `k`-set, all halted). Measures: `bits = ⌈log₂ states⌉` and `time` = least number of
  **rounds** after which the goal holds in every admissible run, both read on well-formed
  instances only (`0` elsewhere); `team = k` from the instance (`agents = 0`, `teamAt = k`).
  **No move measure.**
* **Generator routing** (`scripts/generate_models.py`): `UDEPLOY_AXES`, `ASSEMBLERS["udeploy"]`,
  `LEVEL0["udeploy"]`, a `computed_assumptions` branch, a `FAMILIES` entry; three models, every
  `model_<v>_assumptions` closes by `decide`; `--check` passes.
* **Proofs**: `Survey/UniformDeploymentGraphs/Impossibility.lean` (Theorem 1 of
  [Shibata2022Almost]), `Places.lean` (evenly spread places from a token set, periodic sets
  included), `Solver.lean` (the static algorithm, its time and memory, and the `Ω(n)` time
  lower bound), `Proofs.lean` (the rows over the generated models). Axioms: `propext`,
  `Classical.choice`, `Quot.sound`.

The results, in words:

* **A static-ring algorithm** (`Solver.solver`): tour the ring once recording token offsets
  (at most `k` numbers below `n`), pick a canonical base of the token set (a choice that
  depends on its rotation orbit only), go to `base + ⌊rank · n/k⌋`, halt. Different agents may
  pick different bases of a periodic token set; the places agree (`Places.place_shift`, by
  counting: a window of length `p` of a `p`-periodic set holds `m` tokens with `n m = p k`).
  It solves every static ring, directed or not, under every fair schedule, in `2n + 1`
  rounds, with at most `3 k log₂ n + 3` bits.
* **Ω(n) time** for every algorithm and goal (`Solver.time_lower`): three agents on adjacent
  nodes; two of them end `⌊n/3⌋` apart; an agent moves one edge per round.
* **Theorem 1 of [Shibata2022Almost]** (`Impossibility.exact_impossible`): on a 1-interval
  connected ring, for every `k ∣ n` with `2 ≤ k < n`, from every start that is not uniform,
  every algorithm fails. The adversary blocks forever the last agent to move in the
  edge-complete run; the other agents see exactly what they saw. As a check that it is not a
  consequence of the model's shape, the same `Question` is false on static rings
  (`Proofs.not_question_static`).

Generated shapes that cannot host the survey's claims (pitfalls; reported, not exploited):

1. **Moves read as time.** The generator states the survey's move bounds (`Θ(kn)`, `O(kn)`,
   `O(n^2)`) on the model's single `time` field. The model measures rounds. The upper rows are
   proved with rounds (`2n + 1 ≤ O(kn)`), and the tracker marks them `MEASURE: ROUNDS`. The
   solver makes at most `2n` moves per agent, `O(kn)` in all; this is not formalised. The
   lower rows (`Ω(kn)` "time") are not proved. In the worst-case shape `NeedsOmegaTime` the
   prover picks the instance, so `k = 3` would turn `Ω(kn)` into `Ω(n)`. That would prove a
   statement about rounds that the survey does not make.
2. **Agents know both `n` and `k`** in the variant's own model. [Shibata2022Almost] gives one of
   them; on static rings the two are equivalent (both papers). The solver uses `k` only to size
   its memory. **Fixed for Theorems 4 and 5 — 6 Nov 2026**: the generator emits two more models
   of `dynamic-ring-almost`, `model_dynamic_ring_almost_knows_n` (agents know `n` only, `k ≥ 2`)
   and `model_dynamic_ring_almost_knows_k` (agents know `k` only, `k ≥ 4`); rows 12–15 are booked
   over them (see the last section).
3. **Tokens are fixed on the homes from the start.** The papers' agents may release the token
   later or elsewhere, but their algorithms release it at home at once. This restricts the
   algorithm class for the impossibility, which the paper proves for releasable tokens. Under
   asynchrony it may also help an algorithm, since tokens are present before an agent's first
   activation.
4. **Atomic asynchrony.** An activation is look–compute–move in one step. [Shibata2018Uniform]
   (not read; reported by [Shibata2022Almost]) may use a finer asynchrony with agents in
   transit. The static upper bound is proved for the atomic one.
5. **Measures on instances only.** `bits` and `time` are `0` on malformed instances, because
   `Bound.bigO` ranges over every `World` (including `k = 0`, where any memory bound in
   `k log n` would fail).
6. **Rows that are `True`** (`open_*`) are booked `VACUOUS`.

| status | meaning |
|---|---|
| **PROVED** | proved over the generated `Models.model_<v>` |
| **PROVED (MEASURE: …)** | proved over the generated model, with a measure other than the survey's |
| **PROVED (VACUOUS)** | proved, but no algorithm meeting the goal is proved in the model |
| **STATED ONLY** | not proved |
| **VACUOUS** | the generated `Prop` is `True` |

Counts (20 obligations) — 11 November 2026, after the every-team move bounds (generator fix
of row 5, `EVERY_TEAM_MOVES`): **16 PROVED** (rows 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
16, 17, 18), **2 VACUOUS** (rows 19, 20), **2 STATED ONLY** (rows 14, 15). Rows 3–4 are booked
over `model_static_ring_fifo`, the other static rows over `model_static_ring`; row 18 over
`model_dynamic_ring_almost_knows_n` (see the rows). Before:

Counts (20 obligations) — 11 November 2026, after the event model and `LogDeploy` (fix queue
item 13, N2): **12 PROVED** (rows 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 17), **2 VACUOUS** (rows
19, 20), **6 STATED ONLY** (rows 5, 7, 14, 15, 16, 18). Rows 3–4 are booked over
`model_static_ring_fifo`, the other static rows over `model_static_ring` (see the last section).
Before:

Counts (20 obligations) — 6 November 2026, after the move measure (fix queue item 12):
**10 PROVED** (rows 1, 2, 6, 8, 9, 10, 11, 12, 13, 17), **2 VACUOUS** (rows 19, 20), **8 STATED
ONLY** (rows 3, 4, 5, 7, 14, 15, 16, 18).  Before:

Counts (20 obligations) — 6 November 2026, after the knowledge models: **8 PROVED** (rows 1,
6, 8, 9, 10, 11, 12, 17), **2 PROVED (MEASURE: ROUNDS)** (rows 2, 13), **2 VACUOUS** (rows 19,
20), **8 STATED ONLY** (rows 3, 4, 5, 7, 14, 15, 16, 18). Before (after Theorem 4): 7 PROVED,
2 PROVED (AGENTS KNOW n AND k) (rows 12, 14), 3 PROVED (MEASURE: ROUNDS) (rows 2, 13, 15),
2 VACUOUS, 6 STATED ONLY. Rows 14–15 were proved only because the variant's model gave Theorem
5's agents `n` as well; in their faithful model (agents know `k` only) they are not proved.

| # | variant | obligation | kind | paper | statement in words | status | note |
|---|---|---|---|---|---|---|---|
| 1 | `static-ring` | `obligation_Shibata2018Uniform_static_ring_0` | `Claim` (bits `O(k log n)`, time `O(n)`) | [Shibata2018Uniform] | one algorithm deploys on every static ring with `O(k log n)` bits in `O(n)` rounds | PROVED (SIBLING MODEL: `model_static_ring_fifo`) — 12 Nov 2026, over the **event model** `model_static_ring_fifo` (FIFO links, one atomic action at a time; audit item 2 fixed for this row) | `EventSolver.row_static_ring_0_fifo`: `eSolver` ([Shibata2018Uniform] Algorithm 1, §3.1 with §3.1.1: one tour recording the token offsets, then the place from a canonical base; the atomic `solver` read in the event engine, no messages), `≤ 3 k log₂ n + 3` bits (`eSolver_bits_le`), `≤ 2n + 1` rounds under every fair schedule (`eSolver_timeBound`: an agent's node and state after `m` services are those of its solo trajectory, `run_eq_solo_event`, and a round serves every agent). Axioms `propext`, `Classical.choice`, `Quot.sound`. Before: PROVED (ATOMIC ASYNC) by `Proofs.obligation_Shibata2018Uniform_static_ring_0` over the atomic engine (still a theorem). Audited: hub task 325 (23 Nov 2026), FAITHFUL, see the section of that date. |
| 2 | `static-ring` | `obligation_Shibata2018Uniform_static_ring_0_moves` | `Claim` (`O(kn)` on `moves` (`M.onMoves`)) | [Shibata2018Uniform] | the same with `O(kn)` moves | PROVED (SIBLING MODEL: `model_static_ring_fifo`) — 12 Nov 2026, over the **event model** `model_static_ring_fifo` (FIFO links, one atomic action at a time; audit item 2 fixed for this row): `LogDeploy.row_static_ring_0_moves_fifo`, witness `logDeploy` (memory `≤ 25 log₂ n + 25 ≤ 25 k log₂ n + 25`, at most `4kn` departures under every fair schedule). Axioms `propext`, `Classical.choice`, `Quot.sound`. Between: PROVED (ATOMIC ASYNC) (audit 12 Nov 2026). Earlier, on the atomic engine: `Proofs.obligation_Shibata2018Uniform_static_ring_0_moves`: rounds `≤ 2n + 1 ≤ O(kn)`. Pitfall 1. **6 Nov 2026 (move measure, fix queue item 12)** — superseded: the row is now stated on `M.onMoves` (the model's own move measure, edge traversals of all agents) and proved by `Proofs.obligation_Shibata2018Uniform_static_ring_0_moves` from `MovesRows.static_moves_claimT`: each agent of `solver` is its solo trajectory after its activations, still after `2n + 1` of them, so at most `k(2n + 1)` traversals in every fair run. The rounds qualifier is gone. Audited: hub task 325 (23 Nov 2026), FAITHFUL, see the section of that date. |
| 3 | `static-ring` | `obligation_Shibata2018Uniform_static_ring_1` | `Claim` (bits `O(log n)`, time `O(n log k)`) | [Shibata2018Uniform] | a log-memory algorithm | PROVED (SIBLING MODEL: `model_static_ring_fifo`) — 11 Nov 2026 | **11 Nov 2026 (fix queue item 13, N2):** stated over the **event model** `model_static_ring_fifo` (the source's FIFO links, one atomic action at a time, messages to the agents staying at the node; `Assemble/UniformDeploymentAsync.lean`) and proved exactly as generated: `Proofs.obligation_Shibata2018Uniform_static_ring_1` = `LogDeploy.row_static_ring_1`. Witness `LogDeploy.logDeploy` (Algorithms 2–3 with a barrier circuit and targets in the leaders' messages, see the last section): `≤ 25 log₂ n + 25` bits (states and one message), `≤ (finalLap + 4) n + 1 ≤ 5 n log₂ k + 5` rounds under every fair schedule, every admitted instance (`k = 1` included). The atomic model keeps rows 1, 2, 6, 8. Before: — 6 Nov 2026: [source §3.2, Algorithms 2–3](https://kyutech.repo.nii.ac.jp/record/6499/files/RECN_2018-53.pdf) read. The source uses FIFO links, atomic single-agent arrivals, and messages to co-located agents; `View` has no messages and `Conf.next` admits simultaneous activations. Its follower deployment waits for a leader's `tBase` message and uses serialized arrival to claim vacant targets, neither of which is justified by the current engine. `StaticLogMemory.colocated_view_eq` and `colocated_step_eq` certify the latter model distinction, not a solver or an impossibility. `solver` retains up to `k` offsets and has only an `O(k log n)` memory bound. See the checkpoint below. **15 Nov 2026 (coordinator decision, audit 2.1):** the theorem is over the FIFO event model, not the generated `model_static_ring`, so the row is booked with a qualifier, not as plain PROVED in the generated model. Audited: hub task 325 (23 Nov 2026), FAITHFUL, see the section of that date. |
| 4 | `static-ring` | `obligation_Shibata2018Uniform_static_ring_1_moves` | `Claim` (bits `O(log n)`, `O(kn)` on `moves` (`M.onMoves`)) | [Shibata2018Uniform] | the same, moves | PROVED (SIBLING MODEL: `model_static_ring_fifo`) — 11 Nov 2026 | **11 Nov 2026 (N2):** over `model_static_ring_fifo` read on its moves (departures), exactly as generated: `Proofs.obligation_Shibata2018Uniform_static_ring_1_moves` = `LogDeploy.row_static_ring_1_moves`; `logDeploy` makes at most `4kn` departures under every fair schedule (`LogDeploy.logDeploy_moveBound`), memory as row 3. Before: — 6 Nov 2026: the same algorithm/engine gap as row 3; the generated measure is rounds, not moves (pitfall 1). A proof on rounds alone must not be booked as the paper's move bound. **6 Nov 2026:** stated on `M.onMoves` (the move measure). **15 Nov 2026 (coordinator decision, audit 2.1):** the theorem is over the FIFO event model, not the generated `model_static_ring`, so the row is booked with a qualifier, not as plain PROVED in the generated model. Audited: hub task 325 (23 Nov 2026), FAITHFUL, see the section of that date. |
| 5 | `static-ring` | `obligation_lb_Shibata2018Uniform_static_ring_0` | `∀ r, NeedsOmegaTimeEveryTeam` on `M.onMoves` (`k n`, class `n ≤ r (n - k)`) | [Shibata2018Uniform] | `Ω(kn)` moves | PROVED — 11 Nov 2026 | **11 Nov 2026, fix queue (generator fix of row 5 applied):** the generator now states the row for **every team** (reviewed table `EVERY_TEAM_MOVES` of `scripts/formalize.py`; `NeedsOmegaTimeEveryTeam`, moved to `Formalization/TeamFromInstance.lean` verbatim from `MovesLower.lean`): `∀ r : ℕ, NeedsOmegaTimeEveryTeam M.onMoves (fun w => M.team w * M.size w) (fun w => M.size w ≤ r * (M.size w - M.team w))`. Bound exactly as generated: `MovesLower.obligation_lb_Shibata2018Uniform_static_ring_0` = `static_ring_moves_lower_everyTeam`. Rebooked PROVED (WEAKENED) → PROVED; axioms `propext`, `Classical.choice`, `Quot.sound`. The weak growth form is kept as a lemma (`MovesLower.static_ring_moves_lower_weak`, `dynamic_ring_almost_moves_lower_weak`). Before: **11 Nov 2026:** `MovesLower.obligation_lb_Shibata2018Uniform_static_ring_0` (`Survey/UniformDeploymentGraphs/MovesLower.lean`), over `model_static_ring` read on its moves, exactly as generated; witnesses `k = N + 16` agents on the nodes `0..k-1` of a ring of `n = 16k` nodes, `kn ≤ 16·moves + 16` (the team grows, not the `k = 3` reading). **The argument** (`spread_lower`, `spread_lower_general`): synchronous run with no missing edge (admissible in every variant); an agent is within its node changes of its home (`disp_le_changes`); ignoring `i₀`, the final nodes are distinct nodes of a uniform set, `⌊n/k⌋` apart (`UniformSet.far`), and every arc of `⌈n/k⌉` nodes holds one (`UniformSet.hit`); so at most `k - (n-k-2D)/⌈n/k⌉` agents end within `D = ⌊(n-k)/4⌋` of home: `k (n-k)² ≤ 16 n m + 40 n²` for every move bound `m`, every team, every variant (`arc_moveBound_lower_general`). **Faithful form** (the generated shape is weaker than the survey: a fixed team would meet it): `MovesLower.static_ring_moves_lower_everyTeam r` : `NeedsOmegaTimeEveryTeam model_static_ring.onMoves (k·n) (ratioClass r)` — for every `r`, every algorithm that solves the class, every size `n` and every team `80 r² ≤ k ≤ (1 - 1/r) n`, an instance of that size and team with `kn ≤ (32 r² + 1)·moves + …`; also `arc_moveBound_lower_ratio` (`kn ≤ 16 r² m + 40 r² n`). The precondition `k ≤ pn` cannot be dropped: at `k = n` every start is uniform and an algorithm may halt at once. Not vacuous: `Solver.solver` solves every admitted instance with `≤ k(2n+1)` moves (row 2; `ratioClass_inhabited`). **Generator fix** (rows 5, 7, 16, 18): add to `Formalization/TeamFromInstance.lean` `def NeedsOmegaTimeEveryTeam (M : Model) (f : M.World → ℕ) (P : M.World → Prop) : Prop := ∀ alg, (∀ w, M.admits alg w → P w → M.Solves alg w) → ∃ c, 0 < c ∧ ∃ K, ∀ n k, K ≤ k → (∃ w, M.size w = n ∧ M.team w = k ∧ M.admits alg w ∧ P w) → ∃ w, M.size w = n ∧ M.team w = k ∧ M.admits alg w ∧ P w ∧ (¬ M.timeBounded alg w ∨ f w ≤ c * M.time alg w + c)` (verbatim in `MovesLower.lean`), and in `scripts/formalize.py` emit, for a native-team lower bound whose bound reads the team, `∀ r : ℕ, NeedsOmegaTimeEveryTeam M.onMoves (fun w => M.team w * M.size w) (fun w => M.size w ≤ r * (M.size w - M.team w))` (the precondition `k ≤ pn`, `p = 1 - 1/r`, recorded with row 16 and needed for row 5 too) and for the optimality rows `ClaimT … ∧` that; the proofs then are `static_ring_moves_lower_everyTeam`, `dynamic_ring_almost_knows_n_moves_lower_everyTeam` (and `dynamic_ring_almost_moves_lower_everyTeam`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. Before: Pitfall 1: provable with `k = 3` instances as `Ω(n)` rounds, which is not the survey's statement. Not exploited. **6 Nov 2026:** stated on `M.onMoves` (the move measure); pitfall 1 no longer applies. Needs the `Ω(kn)` traversal argument (agents packed on adjacent nodes). Audited: hub task 325 (23 Nov 2026), FAITHFUL, see the section of that date. |
| 6 | `static-ring` | `obligation_lb_Shibata2018Uniform_static_ring_1` | `NeedsOmegaTime n` | [Shibata2018Uniform] | `Ω(n)` time | PROVED (SIBLING MODEL: `model_static_ring_fifo`) — 12 Nov 2026, over the **event model** `model_static_ring_fifo` | `EventSolver.row_lb_static_ring_1_fifo` (`time_lower_event`, `c = 4`): two agents on adjacent nodes of a ring of `n` nodes under the alternating schedule; an agent not served at its turn is behind the other in the same queue and is served at its next turn, so four events form a round, an agent moves at most two edges per round, and the exact goal puts the agents `⌊n/2⌋` apart: `n ≤ 4T + 3`. Not vacuous: `eSolver` solves every admitted instance (`row_lb_static_ring_1_fifo_nonvacuous`). Before: the same bound over the atomic engine (`Proofs.obligation_lb_Shibata2018Uniform_static_ring_1`, `c = 9`, still a theorem). Audited: hub task 325 (23 Nov 2026), FAITHFUL, see the section of that date. |
| 7 | `static-ring` | `obligation_optimal_moves_static_ring` | `ClaimT` ∧ `∀ r, NeedsOmegaTimeEveryTeam` on `M.onMoves` (`kn`) | [Shibata2018Uniform] | moves `Θ(kn)` | PROVED (SIBLING MODEL: `model_static_ring_fifo`) — 12 Nov 2026, over the **event model** `model_static_ring_fifo` (audit item 2 fixed for this row): `MovesLowerFifo.obligation_optimal_moves_static_ring_fifo` = row 2 over the event model (`LogDeploy.row_static_ring_0_moves_fifo`, `O(kn)` moves) and `Ω(kn)` moves for every team `80 r² ≤ k ≤ (1 - 1/r) n` in the event model (`MovesLowerFifo.everyTeam_event`: in the event model the ring is unidirectional, an agent's position is its home plus its departures, `pos_runA`; the departures of all agents are the moves, `sum_departures`; under the round-robin schedule the counting lemma `spread_lower_general` applies; row 5 over the event model is `obligation_lb_Shibata2018Uniform_static_ring_0_fifo`). Axioms `propext`, `Classical.choice`, `Quot.sound`. Between: PROVED (ATOMIC ASYNC: upper half) (audit 12 Nov 2026) | **11 Nov 2026, fix queue (generator fix of row 5 applied):** the generator now states the row for **every team** (reviewed table `EVERY_TEAM_MOVES` of `scripts/formalize.py`; `NeedsOmegaTimeEveryTeam`, moved to `Formalization/TeamFromInstance.lean` verbatim from `MovesLower.lean`): `∀ r : ℕ, NeedsOmegaTimeEveryTeam M.onMoves (fun w => M.team w * M.size w) (fun w => M.size w ≤ r * (M.size w - M.team w))` after the claim (`ClaimT … ∧`). Bound exactly as generated: `MovesLower.obligation_optimal_moves_static_ring` = row 2 and row 5. Rebooked PROVED (WEAKENED) → PROVED; axioms `propext`, `Classical.choice`, `Quot.sound`. The weak growth form is kept as a lemma (`MovesLower.static_ring_moves_lower_weak`, `dynamic_ring_almost_moves_lower_weak`). Before: **11 Nov 2026:** `MovesLower.obligation_optimal_moves_static_ring` = row 2 (`Proofs.obligation_Shibata2018Uniform_static_ring_0_moves`, `solver`, `O(k log n)` bits, `≤ k(2n+1)` moves) and row 5, over `model_static_ring` read on its moves, exactly as generated. The lower half carries row 5's qualifier; the faithful lower half is `MovesLower.static_ring_moves_lower_everyTeam` (every team `80 r² ≤ k ≤ (1-1/r) n`), so with row 2 the moves are `Θ(kn)` for every team in that class. Generator fix: row 5. Before: Upper half is row 2; lower half is row 5 (pitfall 1). **6 Nov 2026:** on `M.onMoves`; the upper half is row 2 (now on moves, PROVED), the lower half row 5. Audited: hub task 325 (23 Nov 2026), FAITHFUL, see the section of that date. |
| 8 | `static-ring` | `obligation_optimal_time_static_ring` | `ThetaBoundTime` (`n`) | [Shibata2018Uniform] | time `Θ(n)` | PROVED (SIBLING MODEL: `model_static_ring_fifo`) — 12 Nov 2026, over the **event model** `model_static_ring_fifo` | `EventSolver.row_optimal_time_static_ring_fifo` = rows 1 and 6 over the event model. Before: PROVED (ATOMIC ASYNC: upper half) by `Proofs.obligation_optimal_time_static_ring` over the atomic engine. Audited: hub task 325 (23 Nov 2026), FAITHFUL, see the section of that date. |
| 9 | `dynamic-ring-exact` | `obligation_optimal_memory_dynamic_ring_exact` | `Question` (all `finite`) | [Shibata2022Almost] | no algorithm deploys uniformly on 1-interval connected rings | PROVED | `Proofs.obligation_optimal_memory_dynamic_ring_exact` (from `Impossibility.exact_impossible` at `n = 4`, `k = 2`, adjacent start). General theorem: every `k ∣ n`, `2 ≤ k < n`, every non-uniform start. Shape check: `not_question_static`. Caveat 3. |
| 10 | `dynamic-ring-exact` | `obligation_optimal_moves_dynamic_ring_exact` | `Question` | [Shibata2022Almost] | as row 9 | PROVED | `Proofs.obligation_optimal_moves_dynamic_ring_exact`. **6 Nov 2026:** stated on `M.onMoves`; all bounds `finite`, the proof is unchanged (`QuestionT_finite_iff_Question model_dynamic_ring_exact.onMoves`). |
| 11 | `dynamic-ring-exact` | `obligation_optimal_time_dynamic_ring_exact` | `Question` | [Shibata2022Almost] | as row 9 | PROVED | `Proofs.obligation_optimal_time_dynamic_ring_exact`. |
| 12 | `dynamic-ring-almost` | `obligation_Shibata2022Almost_dynamic_ring_almost_0` | `Claim` (bits `O(k log n)`, time `O(n log k)`) | [Shibata2022Almost] | Theorem 4 | PROVED (SIBLING MODEL: `model_dynamic_ring_almost_knows_n`) | — 6 Nov 2026, over `model_dynamic_ring_almost_knows_n` (agents know `n` only, `k ≥ 2`): `Proofs.obligation_Shibata2022Almost_dynamic_ring_almost_0` (from `DynamicSolverN.dynN_claimT_assembled`). `DynamicSolverN.dynN` learns `k` in the decision round (tokens counted after a tour, or agents counted when all are on one node) and then runs `dyn`; `≤ 13 k log₂ n + 14` bits used, `≤ 6n + 2 + n⌈log₂ k⌉` rounds, every adversary, synchronous rounds. Caveat 3 (tokens on the homes). The variant's own model (agents know both) has `Proofs.dynamic_ring_almost_0_knowing_both` (`dyn`). **23 Nov 2026 (hub task 324, audit):** the theorem `Proofs.obligation_Shibata2022Almost_dynamic_ring_almost_0` (Proofs.lean:210) is over `model_dynamic_ring_almost_knows_n` (agents know n only, Theorem 4's model), not the variant's own model, so the row carries the qualifier of row 13 (coordinator decision of 15 Nov 2026, audit 2.1); axioms propext, Classical.choice, Quot.sound. |
| 13 | `dynamic-ring-almost` | `obligation_Shibata2022Almost_dynamic_ring_almost_0_moves` | `Claim` (`O(kn)` on `moves` (`M.onMoves`)) | [Shibata2022Almost] | Theorem 4, moves | PROVED (SIBLING MODEL: `model_dynamic_ring_almost_knows_n`) — 6 Nov 2026 | — 6 Nov 2026, over `model_dynamic_ring_almost_knows_n`: `Proofs.obligation_Shibata2022Almost_dynamic_ring_almost_0_moves` (`dynN`): rounds `O(n log k) ≤ O(kn)`. Pitfall 1. **6 Nov 2026 (move measure, fix queue item 12)** — superseded: stated on `M.onMoves` and proved by `MovesRows.dynN_moves_claimT` from `MoveCertificate.dynN_moves_bound` (at most `11kn + 11` traversals in every synchronous run, every adversary, `k ≥ 2`); memory `O(k log n)` as row 12. The rounds qualifier is gone. **15 Nov 2026 (coordinator decision, audit 2.1):** the theorem is over agents know `n`, not the generated `model_dynamic_ring_almost`, so the row is booked with a qualifier, not as plain PROVED in the generated model. |
| 14 | `dynamic-ring-almost` | `obligation_Shibata2022Almost_dynamic_ring_almost_1` | `Claim` (time `O(n^2)`) | [Shibata2022Almost] | Theorem 5 (agents know `k`) | PROVED (`RowsDynamicRingAlmost.obligation_Shibata2022Almost_dynamic_ring_almost_1`) (SIBLING MODEL: `model_dynamic_ring_almost_knows_k`) — hub task 717, accepted 12 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | — 6 Nov 2026, stated over `model_dynamic_ring_almost_knows_k` (agents know `k` only, `k ≥ 4`). Not proved: Theorem 5's algorithm (a minor agent that turns back, major agents that tell it `n` by multiplicity signals, a common wait of `7n + 4n²` rounds; Algorithms 3–6) is not formalised, and the paper's proof of Lemma 3 is a sketch. The former proof used `dyn`, which reads `n` (`Proofs.dynamic_ring_almost_1_knowing_both`, over the variant's own model). |
| 15 | `dynamic-ring-almost` | `obligation_Shibata2022Almost_dynamic_ring_almost_1_moves` | `Claim` (`O(n^2)` on `moves` (`M.onMoves`)) | [Shibata2022Almost] | Theorem 5, moves | PROVED (`RowsDynamicRingAlmost.obligation_Shibata2022Almost_dynamic_ring_almost_1_moves`) (SIBLING MODEL: `model_dynamic_ring_almost_knows_k`) — hub task 717, accepted 12 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY | — 6 Nov 2026, stated over `model_dynamic_ring_almost_knows_k`; as row 14 (the generated statement is row 14's on rounds, pitfall 1). **6 Nov 2026:** stated on `M.onMoves` (the move measure). |
| 16 | `dynamic-ring-almost` | `obligation_lb_Shibata2022Almost_dynamic_ring_almost_0` | `∀ r, NeedsOmegaTimeEveryTeam` on `M.onMoves` (`k n`, class `n ≤ r (n - k)`) | [Shibata2022Almost] | `Ω(kn)` moves (Theorem 3) | PROVED (SIBLING MODEL: `model_dynamic_ring_almost_knows_n`) — 11 Nov 2026 | **11 Nov 2026, fix queue (generator fix of row 5 applied):** the generator now states the row for **every team** (reviewed table `EVERY_TEAM_MOVES` of `scripts/formalize.py`; `NeedsOmegaTimeEveryTeam`, moved to `Formalization/TeamFromInstance.lean` verbatim from `MovesLower.lean`): `∀ r : ℕ, NeedsOmegaTimeEveryTeam M.onMoves (fun w => M.team w * M.size w) (fun w => M.size w ≤ r * (M.size w - M.team w))`. Bound exactly as generated: `MovesLower.obligation_lb_Shibata2022Almost_dynamic_ring_almost_0` = `dynamic_ring_almost_moves_lower_everyTeam` (also `lb_dynamic_ring_almost_0_knows_n` = `…_knows_n_moves_lower_everyTeam`). Rebooked PROVED (WEAKENED) → PROVED; axioms `propext`, `Classical.choice`, `Quot.sound`. The weak growth form is kept as a lemma (`MovesLower.static_ring_moves_lower_weak`, `dynamic_ring_almost_moves_lower_weak`). Before: **11 Nov 2026:** `MovesLower.obligation_lb_Shibata2022Almost_dynamic_ring_almost_0`, over the variant's own `model_dynamic_ring_almost` (agents know `n` and `k`) read on its moves, exactly as generated (witnesses `k = N + 16`, `n = 16k`, as row 5); also over `model_dynamic_ring_almost_knows_n` (`MovesLower.lb_dynamic_ring_almost_0_knows_n`). Argument: row 5 (it holds in every variant, almost uniform deployment included: the ignored agent costs one). **Faithful form, Theorem 3 with its precondition `k ≤ pn` for every constant `p = 1 - 1/r < 1`**: `MovesLower.dynamic_ring_almost_moves_lower_everyTeam r` and `…_knows_n_moves_lower_everyTeam r` (every size, every team `80 r² ≤ k ≤ (1-1/r) n`); `arc_moveBound_lower_ratio`: `kn ≤ 16 r² m + 40 r² n` for every team. Not vacuous: `dyn` (`Proofs.dynamic_ring_almost_solvable`) and `dynN` (row 13) solve every admitted instance. Generator fix: row 5. Before: Pitfall 1 (provable with `k = 3` instances as `Ω(n)` rounds, which is not the survey's statement; not exploited). A solver exists in this model (`dyn`, `Proofs.dynamic_ring_almost_solvable`). **6 Nov 2026:** stated on `M.onMoves` (the move measure); pitfall 1 no longer applies. |
| 17 | `dynamic-ring-almost` | `obligation_lb_Shibata2022Almost_dynamic_ring_almost_1` | `NeedsOmegaTime n` | [Shibata2022Almost] | `Ω(n)` time (Theorem 2) | PROVED | `Proofs.obligation_lb_Shibata2022Almost_dynamic_ring_almost_1` (from `Solver.time_lower`, which covers the `almost` goal: three adjacent agents, no missing edge, two of them must end `⌊n/3⌋` apart; rounds, the paper's measure). Not vacuous: `dyn` solves every admitted instance (`Proofs.dynamic_ring_almost_solvable`). Was `..._vacuous`, renamed. |
| 18 | `dynamic-ring-almost` | `obligation_optimal_moves_dynamic_ring_almost` | `ClaimT` ∧ `∀ r, NeedsOmegaTimeEveryTeam` on `M.onMoves` (`kn`) | [Shibata2022Almost] | moves `Θ(kn)` | PROVED (SIBLING MODEL: `model_dynamic_ring_almost_knows_n`) — 11 Nov 2026 | **11 Nov 2026, fix queue (generator fix of row 5 applied):** the generator now states the row for **every team** (reviewed table `EVERY_TEAM_MOVES` of `scripts/formalize.py`; `NeedsOmegaTimeEveryTeam`, moved to `Formalization/TeamFromInstance.lean` verbatim from `MovesLower.lean`): `∀ r : ℕ, NeedsOmegaTimeEveryTeam M.onMoves (fun w => M.team w * M.size w) (fun w => M.size w ≤ r * (M.size w - M.team w))` after the claim (`ClaimT … ∧`). Bound exactly as generated: `MovesLower.obligation_optimal_moves_dynamic_ring_almost` (over `model_dynamic_ring_almost_knows_n`) = row 13 and `…_knows_n_moves_lower_everyTeam` (also `optimal_moves_dynamic_ring_almost_knowing_both`). Rebooked PROVED (WEAKENED) → PROVED; axioms `propext`, `Classical.choice`, `Quot.sound`. The weak growth form is kept as a lemma (`MovesLower.static_ring_moves_lower_weak`, `dynamic_ring_almost_moves_lower_weak`). Before: **11 Nov 2026:** `MovesLower.obligation_optimal_moves_dynamic_ring_almost`, over `model_dynamic_ring_almost_knows_n` (agents know only `n`: Theorem 4's model, that of rows 12–13; the survey's "when `n` is known"), exactly as generated: row 13 (`dynN`, `O(k log n)` bits, `≤ 11kn + 11` moves) and the lower bound on the same model (`MovesLower.lb_dynamic_ring_almost_0_knows_n`). Also over the variant's own model: `MovesLower.optimal_moves_dynamic_ring_almost_knowing_both` (`dyn`, `≤ 10nk + k` moves, `MovesLower.dyn_moves_claimT` from `MoveCertificate.dyn_moves_bound`, and row 16). Faithful lower half: `…_knows_n_moves_lower_everyTeam`. Generator fix: row 5. Before: Upper half is row 13 (rounds); lower half is row 16 (pitfall 1). **6 Nov 2026:** on `M.onMoves`; the upper half is row 13 (now on moves, PROVED), the lower half row 16. **23 Nov 2026 (hub task 324, audit):** `MovesLower.obligation_optimal_moves_dynamic_ring_almost` (MovesLower.lean:844) is over `model_dynamic_ring_almost_knows_n`, so the row carries the sibling-model qualifier of row 13; axioms standard. |
| 19 | `dynamic-ring-almost` | `open_dynamic_ring_almost_uniform_deployment_graphs_0` | open (text) | [Shibata2022Almost] | is `O(n)` time possible? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated `Prop` is `True` Source: [Shibata2022Almost] §5 pp.15-16 (future work); the survey-content tags are the survey's own sentences (hub task 324). |
| 20 | `dynamic-ring-almost` | `open_dynamic_ring_almost_uniform_deployment_graphs_1` | open (text) | [Shibata2022Almost] | without chirality or strong multiplicity detection? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated `Prop` is `True` Source: [Shibata2022Almost] §5 pp.15-16 (future work); the survey-content tags are the survey's own sentences (hub task 324). |
| 21 | `dynamic-ring-exact` | `obligation_lb_Shibata2022Almost_dynamic_ring_exact_0` | `QuestionOnT` on the class `k ∣ n` | [Shibata2022Almost] | no algorithm deploys exactly uniformly on every covered instance with `k` dividing `n` (Theorem 1, p. 4) | PROVED (`ExactDivisibleRow.obligation_lb_Shibata2022Almost_dynamic_ring_exact_0`) — hub task 110, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 14 Nov 2026 | Hub task 40: new definition wired by review (`REVIEWED_LOWER_BOUNDS`), no proof asked. The general theorem behind rows 9–11 (`Impossibility.exact_impossible`: every `k ∣ n`, `2 ≤ k < n`, every non-uniform start) should give it; not booked until that theorem is written and audited. |

## 6 November 2026: static log-memory checkpoint (rows 3–4)

The source was obtained as the authors' [full text](https://kyutech.repo.nii.ac.jp/record/6499/files/RECN_2018-53.pdf), §2 and §3.2; the local `Shibata2016Partial.arxiv.pdf` is a different paper. In its selection phase, active agents repeatedly tour the ring, compute pairs (distance to the next active home, number of follower homes), and halve the active set unless all pairs agree. The source relies on FIFO links and atomic execution to identify active homes by an unoccupied token. In deployment a leader sends each waiting follower its `tBase` value; followers then use serial arrivals to occupy vacant target nodes. The source establishes `O(log n)` memory, `O(n log k)` ideal time, and `O(kn)` moves for `k ≥ 2`.

**Exact model gap.** `Assemble/UniformDeployment.lean` defines `View` with only `token`, `agents`, and `blocked`; `Conf` has no per-agent message queue or agents in transit, and `Conf.next` allows any subset to act against the same old configuration. There is no way for the step function to receive the leader's `tBase` message. Moreover, simultaneous arrivals are permitted rather than serialized; a vacancy-claim proof cannot simply use the source's atomicity argument. The compiled `StaticLogMemory.colocated_view_eq` and `colocated_step_eq` show that two co-located agents in equal states and with equal blocked bits remain indistinguishable when activated together. This is a conditional configuration lemma, not a reachable counterexample from a dispersed start and not an impossibility theorem.

**Repair for the fix queue.** Provide a source-faithful asynchronous engine with explicit agents at nodes and in FIFO edge queues, single-agent atomic arrival/action, per-agent pending message sequences, local broadcasts to agents present at that node, and message delivery/consumption on activation, plus the source's token release and initial home-first condition. Define fairness and ideal time and prove the required relation to the framework's time measure; count actual traversed edges in a separate move measure. Route the static result to that engine only after the algorithm, memory including message storage, termination, and bounds are proved. Alternatively, retain the current engine and supply a different fully verified protocol and communication simulation that works for **all** its fair subset schedules; the paper's proof is not such a simulation. The source has `k ≥ 2`, whereas `InstanceOk` also admits `k = 1`: handle a singleton directly or make any source restriction explicit. The existing `Bound.bigO` permits an additive constant, so the singleton is not automatically a contradiction merely because `log₂ 1 = 0`.

**Verification.** `LEAN_NUM_THREADS=1 lake build MobilityMatters.Survey.UniformDeploymentGraphs.StaticLogMemory` exited 0 (targeted build only). `LEAN_NUM_THREADS=1 lake env lean /tmp/lean-static-log-memory-axioms.lean` exited 0: both new theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The new file imports `MobilityMatters.Assemble.UniformDeployment`; it contains no solver and discharges neither row. No changes to the shared engine or generated models are made here.

## 6 November 2026: Theorem 4 of [Shibata2022Almost] (rows 12–15, 17)

`MobilityMatters/Survey/UniformDeploymentGraphs/DynamicSolver.lean` (new) formalises an
almost uniform deployment algorithm for synchronous 1-interval connected rings and proves it
correct against every adaptive adversary; `DynamicSelection.lean` (new; the stopped lane's
draft, kept) has the selection-phase coalescence lemma it uses. The algorithm `dyn`:

1. **Selection** (`3n` rounds): move clockwise, count the successful moves, record the token
   offsets met. By `DynamicSelection.coalesce_after_three_n`, either every agent has made at
   least `n` moves, or all agents are on one node.
2. **Decision** (one round). Seeing `k` agents on its node `v`: base `v + 1`, rank `k` minus the
   number of tokens met on the walked arc (`rank_next`, `jCount_Srel`). Otherwise (then every
   agent has toured the ring): base and rank from the token set, as in the static solver
   (`token_dest`, `Places.place_shift`). Destination `Places.place H base home`; candidate set
   the evenly spread set `U` of all places. All agents agree on `U` (`decided`).
3. **Gathering** (`3n` rounds): move clockwise, halt on the destination. The agents still
   moving are then on one node (`gather_end`, by the same coalescence lemma).
4. **Splitting** (`⌈log₂ k⌉` subphases of `n` rounds). Sort the common candidate set `C` by
   clockwise distance from the common node `x`; agents whose destination is in the first half
   walk clockwise, the others counter-clockwise, halting on their destination; each keeps its
   half as the new `C` (`part`, `part_card`, `part_order`). The forward group needs only the
   arc up to the last forward destination, the backward group only the arc back to the first
   backward destination; these arcs are disjoint, so the two walkers can never face each other
   across the missing edge and together they move at least once per round
   (`split_core`). Hence after `n` rounds the agents still moving are on one side, on one node,
   with at most `⌈|C|/2⌉` candidates (`subphase`).
5. After `⌈log₂ k⌉` subphases at most one agent is unsettled; all halt (`final`, `dyn_done`).

Theorems: `dyn_done` (the goal holds from round `doneTime n k = 6n + 2 + n⌈log₂ k⌉` on, for
`k ≥ 2`; from round 0 for `k = 1`), `dyn_timeBound`, `dyn_solves`, `dyn_bits_le`
(`⌈log₂ |states|⌉ ≤ 13 k log₂ n + 13`), `doneTime_le` (`≤ 8 n log₂ k + 2`),
`dyn_claim_assembled` (over every assembled model with `timing = sync`, `direction =
undirected`, `goal = almost`). Axioms: `propext`, `Classical.choice`, `Quot.sound`.

**Faithfulness.** The model and the bounds are those of Theorem 4 (memory `O(k log n)`, time
`O(n log k)` rounds, synchronous, chirality, strong multiplicity detection, blocked detection,
tokens). Differences from the paper's algorithm, none of which strengthens the model:

* the split is by clockwise distance from the current gathering node, not by the midpoint of a
  rank range, and a subphase is `n` rounds of splitting (the paper: `12n` rounds, alternating
  "all forward" and "split" blocks), after one gathering block of `3n` rounds;
* in the all-on-one-node case the rank is read from the tokens met on the walked arc, not from
  the order of arrival (the paper's footnote 4); multiplicity detection is used only to test
  "all `k` agents are here";
* the agents use the model's `k` (pitfall 2: Theorem 4's agents know only `n`, and learn `k` by
  counting tokens, or agents when all are on one node; the model gives both). Superseded for the
  rows — 6 Nov 2026: `DynamicSolverN.dynN` learns `k` (last section).

The stopped lane's finding stands: the paper's proof of Lemma 2 asserts `p₂ + q₂ + 1 = n` in
its second `3n`-round block, which fails for some executions (`DynamicSelection.split_example`:
the edge reappears after both walkers are blocked at its endpoints, and they cross). The proof
here does not use that equality; whether the paper's own 12n-round subphase is correct is not
decided here.

**The lower bound (row 17)** was rechecked: `Solver.time_lower` uses three adjacent agents and a
run with no missing edge; any configuration meeting the `almost` goal has two agents at distinct
nodes of a uniform 3-set, `⌊n/3⌋` apart. It is Theorem 2 on rounds, the paper's measure, and is
now non-vacuous; renamed from `..._vacuous`.

## Move measure — 6 Nov 2026 (fix queue item 12)

`Model` has a **move measure** of its own (`moves`, `movesBounded`; `Formalization/Framework.lean`;
default: junk `0` and no bound, so a model without moves never meets a move row), carried by
`teamFromInstance`, `onPrograms`, `withBoundFixed`, `restrictModel` and `excluding`.
`Assemble/UniformDeployment.lean` sets it: `movesBy` counts the edge traversals (node changes)
of all agents in a run, `MoveBound ax alg w m` bounds them over every admissible run, and
`moves` is the least such bound on the family's instances (`assembleMasked` reads the masked
algorithm).  `Model.onMoves` is the model read on its moves (`time := moves`), and the
generator (`scripts/formalize.py`, `MOVE_MEASURE_FAMILIES`, `moves_measure`) states every move
row of this family on it: rows 2, 4, 5, 7, 10, 13, 15, 16, 18.  Status changes: rows 2 and 13
PROVED (MEASURE: ROUNDS, NOT MOVES) → **PROVED** (`Survey/UniformDeploymentGraphs/MovesRows.lean`);
rows 5 and 16 STATED ONLY (MEASURE: MOVES READ AS ROUNDS) → STATED ONLY; the others unchanged.
Build: `lake build MobilityMatters.Survey.UniformDeploymentGraphs.Proofs` exit 0.

## The open rows, by value per effort

1. **A move measure** (formalizer): a second natural measure, or a model per measure, so that
   rows 2, 5, 7, 13, 15, 16 and 18 can be stated faithfully. `solver` makes `≤ 2n` moves per
   agent; `dyn` makes `≤ 6n` per agent before the splitting and `≤ n` per active agent per
   subphase, and the active agents of subphase `j` have distinct destinations in a candidate
   set of at most `csz k j ≈ k / 2^j` nodes, so `O(kn)` moves in all, as in the paper (not
   formalised). With a sub-family `k ≤ pn`, rows 5 and 16 might then follow.
2. **Rows 3–4** (medium, source not read): the `O(log n)`-bit algorithm of [Shibata2018Uniform].
3. **Theorem 5 proper** (large): the model exists (`model_dynamic_ring_almost_knows_k`, rows
   14–15 stated there); what is missing is an algorithm for agents that know only `k` and learn
   `n` within `O(n²)` rounds when missing edges have piled them on one node (the paper's minor and
   major agents, Algorithms 3–6), with a proof.

## Generator switch — 6 Nov 2026: the team comes from the instance

The assembler (`Assemble/UniformDeployment.lean`) already took the team from the instance
(`teamAt _ w := w.k`, `agents _ := 0`); the models are unchanged, and the generated
`model_<variant>_teamAt` checks it (`scripts/generate_models.py`, `NATIVE_TEAM_FAMILIES`). The
generated obligations are now the team-from-instance shapes (`scripts/formalize.py`,
`native_team_shape`): `ClaimT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT` and `QuestionT`. The
sources ([Shibata2018Uniform], [Shibata2022Almost]) are stated for every team `k` with
`1 ≤ k ≤ n` (the instances of the model, `InstanceOk`), so the team class of every row is every
admitted team (`Bound.finite`); the bounds in `k` read the instance's team (`M.team w`).

Every booked row keeps its status; the proofs in `Survey/UniformDeploymentGraphs/Proofs.lean`
keep their names and are rebound through the transfer lemmas of
`Formalization/TeamFromInstance.lean`:

* the `ClaimT` rows (rows of [Shibata2018Uniform] `static_ring_0`, `static_ring_0_moves`, and
  of [Shibata2022Almost] `dynamic_ring_almost_0`, `_0_moves`, `_1`, `_1_moves`) through
  `Claim.claimT_finite`: the same solver (`Solver.solver`, `DynamicSolver.dyn`) on every
  admitted instance; their qualifiers are unchanged;
* the `Ω(n)` time lower bounds (`obligation_lb_Shibata2018Uniform_static_ring_1`,
  `obligation_lb_Shibata2022Almost_dynamic_ring_almost_1`) through `NeedsOmegaTimeT.of_size`
  (the bound is the size itself, so the growth clause is the old one); they stay **not
  vacuous**, with the uniform solver of the same model;
* `obligation_optimal_time_static_ring` (`ThetaBoundTimeT`) is the pair of the two above;
* the three impossibilities of `dynamic-ring-exact` through `QuestionT_finite_iff_Question`.

The unproved rows (the `Ω(kn)` move bounds and their tightness) stay STATED ONLY.

## Knowledge per result — 6 Nov 2026: Theorem 4 with `n` only, Theorem 5 stated with `k` only

**Model.** `Assemble/UniformDeployment.lean` has a knowledge parameter, `Knowledge` (`both`,
`size` = `n` only, `team` = `k` only), and `assembleK ax kn g` (`= assemble ax g` for `both`).
An agent that does not know a parameter runs the algorithm with `0` in its place
(`UAlgorithm.knowing`: `alg.step n 0` for `size`, `alg.step 0 k` for `team`), so its behaviour
cannot depend on it. Its **memory** is `⌈log₂⌉` of the number of states that **occur** on the
instance (in some admissible run, at some agent and time: `usedStates`), not of the number of
states: the latter is a function of the known parameter only, and an agent that knows only `n`
and stores `k` token offsets has `2^{Θ(n log n)}` states whatever `k` is, so `O(k log n)` could
not even be stated (a shape refutation). The two readings agree up to `O(log n)` bits (number
the states of each team by the least team in whose runs they occur). Instances, runs, goal and
time are those of `assemble`. `teamAtLeast m` is the source exclusion of teams below `m`.

**Generator.** `scripts/generate_models.py`, `UDEPLOY_KNOWLEDGE_MODELS`: for `dynamic-ring-almost`
it emits, beside `model_dynamic_ring_almost` (agents know both; rows 16–20 stay there),
`model_dynamic_ring_almost_knows_n := (assembleK axes_dynamic_ring_almost .size familyGoal)
.excluding (teamAtLeast 2)` (Theorem 4: "agents with knowledge of `n`", for the problem of
[Shibata2018Uniform] with "all `k (≥ 2)` agents", §2.2) and `model_dynamic_ring_almost_knows_k :=
(assembleK axes_dynamic_ring_almost .team familyGoal).excluding (teamAtLeast 4)` (Theorem 5:
"when `k ≥ 4`"), each with its `_assumptions` theorem (by `decide`: the knowledge is not an axis
of the variant, so the assumptions are the variant's) and its `_teamAt`. Only
`Survey/UniformDeploymentGraphs/Models.lean` changed (dry-run diff; `--check` passes).
`scripts/formalize.py` is unchanged: the obligations are stated for every model with the
variant's assumptions.

The exclusion of `k = 1` is needed, and not only faithful: with `n` only, the generated time
bound `C · n log₂ k + C` is `C` at `k = 1`, while a lone agent cannot tell in `o(n)` rounds that
it is alone (three agents far apart on a ring with no missing edge see what it sees), so no
algorithm meets it.

**Algorithm and proof** (`Survey/UniformDeploymentGraphs/DynamicSolverN.lean`, new). `dynN`'s
state is a team bound `K ≤ n` and a state of `dyn` for `K`; it starts with `K = n` and runs
`dyn`'s program; in the decision round it sets `K` to the learned team (`learnK`: the number of
recorded token offsets if it made at least `n` moves, else the number of agents on its node)
and continues as `dyn` with it. `sim`: against every adversary the run of `dynN` follows the
run of `dyn` against the adversary that removes the same edges (`advD`) — same nodes, same
blocked bits, and `dyn`'s state is `dynN`'s read with the team `k` (`rsz`); in the selection
phase the recorded set is a set of token offsets (`Solver.seen_step` at capacity `n`, at most
`k` of them by `Srel_card`), and in the decision round the learned team is `k`
(`card_Srel_n` after a tour, `coalesce_after_three_n` and `agents_eq_iff` otherwise). Hence
`dynN_done`, `dynN_timeBound` (`doneTime n k`, as `dyn`), `dynN_solves`; `occurs_good` and
`good_inj` bound the states that occur by `2 |St n k|`, so `dynN_bits_le`:
`≤ 13 k log₂ n + 14` bits. `dynN_claimT_assembled` is the `ClaimT` over every assembled
`.size` model (synchronous, undirected, almost) without the team of one. Axioms of the row
theorems: `propext`, `Classical.choice`, `Quot.sound`.

**Rows.** 12 PROVED and 13 PROVED (MEASURE: ROUNDS, NOT MOVES) over
`model_dynamic_ring_almost_knows_n`; 14 and 15 STATED ONLY over
`model_dynamic_ring_almost_knows_k`. The former proofs over the variant's own model are kept,
renamed, as facts about that model: `Proofs.dynamic_ring_almost_0_knowing_both`,
`Proofs.dynamic_ring_almost_1_knowing_both`.

## Static-ring asynchronous engine — 6 Nov 2026 (fix queue item 13)

**Superseded — 11 Nov 2026** by the next section (the engine is complete and routed). Before:
**PARTIAL — 6 Nov 2026.** `Assemble/UniformDeploymentAsync.lean` introduces separate
FIFO queues for directed edges, single-agent arrivals, and local message broadcasts. The
queue lemmas state that departures append and arrivals remove the head. These are event
primitives only: the generated static-ring model still uses `UniformDeployment`, and its
booked rows retain their existing statements and status. The new module does not yet define
program-controlled events, well-formed reachable configurations, fairness or ideal time,
nor does it transfer `solver` or its time and move bounds. Those pieces are required before
the static-ring model can be switched to the source's asynchronous semantics.

## Event model and `LogDeploy` — 11 Nov 2026 (fix queue item 13, N2): rows 3–4 PROVED

**Source.** [Shibata2018Uniform] §2.1–2.2 and §3.2, from the authors' full text (`RECN_2018-53.pdf`;
the Kyutech repository is down for maintenance since 28 Oct 2026, so the text was recovered from
the 6 Nov lane's cached fetch, `scratch/udeploy-fifo/Shibata2018Uniform-excerpts.txt`: §2.1 model,
Definition 1, ideal time, Algorithms 2–3, Theorem 4 and its proof).

**Engine** (`Assemble/UniformDeploymentAsync.lean`, rewritten from the scaffold). Unidirectional
ring; one FIFO queue per link (`queue p`: the agents in transit towards `p`); a schedule is a
sequence of agents, **fair** when every agent appears infinitely often (the source's
definition); the scheduled agent acts if it stays at a node (a halted one does nothing) or is
the **head** of its queue (arrival and action are one atomic action), otherwise nothing happens;
an action consumes the inbox, computes, broadcasts at most one message to the **other agents
staying at the node**, and stays or joins the tail of the next queue. View: token on the node,
some other agent staying there (weak detection, the source's tests), the inbox. Initially every
agent is in the queue of its home link (the source's incoming buffer of the home), so it acts at
its home before any visit; the tokens lie on the homes from the start, which nobody can observe
before the owner's first action (caveat 3 of the atomic engine, restricted to algorithms that
release at once). Goal `ADone`: every agent staying, deployed (`exact`), halted. **Time**: rounds
of *services* (a round ends when every agent has acted or arrived since it began); under the
source's ideal timing every agent is served in each unit interval, so a round bound is an
ideal-time bound, over every fair schedule (stronger). **Moves**: departures. **Memory**:
`⌈log₂ states⌉ + ⌈log₂ msgs⌉` (one stored message). Reachable-state facts: `runA_queuesOk`
(queues hold exactly the agents in transit), `fair_served` (fair ⇒ every agent served
infinitely often), `fair_rounds`, `solves_of_timeBound`, `served_count_of_rounds`.

**Routing** (`scripts/generate_models.py`, `UDEPLOY_EVENT_MODELS`): `model_static_ring_fifo :=
UniformDeploymentAsync.assemble axes_static_ring familyGoal` beside `model_static_ring`, with
`_assumptions` (by `decide`) and `_teamAt`; only `Survey/UniformDeploymentGraphs/Models.lean`
changed; `Claims.lean` is unchanged (dry run identical). `k = 1` is admitted (the agents know `k`).
**Split**: rows 3–4 are booked over `model_static_ring_fifo`; rows 1, 2, 6, 8 stay over
`model_static_ring` (the atomic engine; transferring `Solver.solver` and the `Ω(n)` lower bound
to the event engine was not done). Rows 5 and 7 (the `Ω(kn)` moves) remain STATED ONLY over
`model_static_ring`.

**Algorithm** (`Survey/UniformDeploymentGraphs/LogDeploy/Defs.lean`): Algorithms 2–3 (selection
by halving with IDs (distance to the next active node, follower nodes in between); leaders,
then deployment started by the leaders) with three changes, none adding a capability: (1) a
**barrier circuit** of the leaders before they inform (the source starts at once and calls the
non-interference "obvious"); (2) the leader's message to the follower of rank `r` at distance
`δ` is the number of edges to its target `(⌊r n/k⌋ − δ) mod n` (the source sends `tBase` and
lets followers claim vacant targets one after the other — a follower still waiting at home on a
target node makes a claimer skip it, so the source's `2n` per follower is not justified for
every schedule); (3) circuits are counted in edges (agents know `n`), with the circuit number
kept (`O(log n)`). Memory: `84 (n+1)^8` states, `n + 1` messages: `≤ 9 log₂ n + 25` bits; no
token offsets are stored. A randomized check of the program in the event semantics
(`scratch/udeploy-fifo/sim.py`, 6210 fair executions, `n ≤ 12`) preceded the proofs.

**Proof** (`LogDeploy/Ideal.lean` 1170 lines: the ideal run — halving, `2^finalLap ≤ k`,
`Σ |act j| ≤ 2k`, the circuit fold computes the IDs, the leaders are periodic, the final
positions are injective and uniform; `Encoding.lean`; `Invariant.lean` 1913 lines: an invariant of
every reachable configuration under **every** schedule — unrolled positions of the moving agents
never overtake (O1/O2, from FIFO and atomic arrival), stopped followers are passed only after
their circuit (O3), no deployment before every circuit has ended (barrier), messages reach
exactly their follower; the *read lemma*: an agent in circuit `j` sees an agent staying on a
home iff that home is no longer active in circuit `j`; `Bounds.lean`: a potential that every
departure raises, `≤ (finalLap + 4) n + 1` rounds, `≤ 4kn` departures; `Rows.lean`). Axioms of
the rows: `propext`, `Classical.choice`, `Quot.sound`. Design: `proof/uniform-deployment-fifo-design.md` §5.

The model-distinction lemmas of `StaticLogMemory.lean` (6 Nov) are kept; they concern the atomic
engine only.

## Audit of the dynamic rings — 23 Nov 2026 (hub task 324)

Source [Shibata2022Almost] (Inf. Comput. 289, 2022). Model readings FAITHFUL: synchronous 1-interval connected
bidirectional ring with an omniscient adversary; knowledge via the sibling models `model_dynamic_ring_almost_knows_n`
(Theorem 4, `teamAtLeast 2`) and `..._knows_k` (Theorem 5, `teamAtLeast 4`); tokens on the homes (engine restriction;
both algorithms release at home at once); k = 1 admitted harmlessly; the almost goal (`.almost`) is equivalent to
Definition 1 (p.5) by the merged-gap argument. Records 1-13 FAITHFUL, no statement change. Rows 12 and 18 now carry the
sibling-model qualifier of row 13. Model docstrings: `MODEL_GOAL_TEXT` and `MODEL_NOTES` of `dynamic-ring-almost` and
`dynamic-ring-exact` (the family text "fair schedule" and, for `exact`, the almost goal were wrong there). Sanity facts in
scratch (ownscratch/lane2/T324Sanity.lean): `haltNow` solves n = k = 4 and fails n = 8, k = 4 in all four models.
Follow-ups noted at acceptance: the generated docstrings of the `_moves` rows name `..._0_time` / `..._1_time`, which do
not exist (formalize.py text); the open question 0 (time) stays a `True` placeholder and could be stated; the exact
optimality rows are the unconditional `QuestionT` (implied by Theorem 1 on k | n, row 21).

## Audit of the static ring — 23 Nov 2026 (hub task 325)

Source: the authors' accepted manuscript of [Shibata2018Uniform], JPDC 2018 (RECN_2018-53.pdf, manuscript page numbers).
The static-ring rows 1-8 are FAITHFUL against Theorems 1-4 (pp.12, 13, 15, 22), with no statement change. The models are
the unidirectional ring engines (atomic: `model_static_ring`; event: `model_static_ring_fifo`), so the GA-bidirected
notice does not apply. Knowledge "k or n" is read as knowing both (one tour obtains one from the other within the
bounds); k = 1 and n ≤ 2 are immaterial; time is counted in rounds (T rounds give at most T + 1 ideal time). Result 2
(O(log n) memory) keeps its SIBLING MODEL booking over `model_static_ring_fifo`. **Caveat on the lower-bound and
optimality rows:** the algorithms of both engines are a sub-class of the source's (tokens only on the homes; the atomic
engine has no messages), so the Lean Ω rows are stated over fewer algorithms than Theorems 1-2; the source's arguments
are distance arguments that use no capability of the algorithm. Model docstring: `MODEL_GOAL_TEXT` and `MODEL_NOTES`
(i)-(vi) of `static-ring`. Survey-data corrections (batch): row 5 cites [Shibata2018Uniform] Theorem 1 p.12 (k ≤ pn,
p < 1), not [Shibata2022Almost]; Result 1 = Theorem 3 p.15, Result 2 = Theorem 4 p.22, Ω(n) time = Theorem 2 p.13.
