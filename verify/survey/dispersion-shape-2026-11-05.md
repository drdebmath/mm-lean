# Dispersion: bridging the restricted lower bounds into the generated models (5 Nov 2026)

Scope: the lower-bound rows of `verify/survey/dispersion.md` that were `PROVED (SUB-FAMILY)` or
`PROVED (EXPLICIT … RELAXATION)`.  Lean files: `MobilityMatters/Survey/Dispersion/FixedTeamShape.lean`,
`MobilityMatters/Survey/Dispersion/GridOrientedTimeLower.lean`; `time_lower_uniform` was added to
`GridTimeLower.lean` and `RingTimeLower.lean`. The existing `time_lower` is now derived from it,
with an unchanged statement.

**Update (6 Nov 2026).**  The assembler fixes of §4 are done for this family: the generated
models are `assembleT` (one program for every team), the `Ω` shapes are `NeedsOmegaT` /
`NeedsOmegaTimeT` with the growth clause (§4.1), and the `k = n` rows carry the instance
predicate `team = size` (§4.2).  §4.3 (the identifier convention) is still open.  The new
statuses are in `dispersion.md`, "The team from the instance (6 Nov 2026)".

## 1. One row bridged

| row | new status | theorem |
|---|---|---|
| `obligation_lb_Kshemkalyani2020Grids_grid_oriented_0` | PROVED (EXPLICIT MOVEMENT RELAXATION) — 6 Nov 2026: the generated model is now the uniform one and the discharge over it has no non-vacuity witness; see `dispersion.md`, "The team from the instance". On 5 Nov: PROVED over `model_grid_oriented` | `GridOrientedExport.orientedtime`; `GridOrientedTimeLower.obligation_lb_Kshemkalyani2020Grids_grid_oriented_0_generated` (generated, not booked) |

* **Argument.** `GridTimeLower.time_lower` uses neither the orientation nor the port numbering,
  and `axes_grid_oriented` differs from `axes_grid` only in `orientation`.
* **Uniform constant.** The constant is `c = 2` for every team: `FixedTeamShape.grid_oriented_time_uniform`.
* **Non-vacuity.** `GridOrientedTimeLower.nonvacuous`: the idle one-agent algorithm meets the goal in
  every admitted instance, with time `0`.
* **Fidelity.** The engine records `oriented` but does not yet enforce it, so the witness grids are
  not compass-labelled. The bound concerns locality only, so a compass cannot weaken it.

## 2. The obstacle shared by the ten memory rows: the fixed team

The rows are `obligation_lb_Augustine2018Tradeoffs_{base,rooted,async,ring,tree,tree_rooted,crash}_1`,
`…_byzantine_2` and `obligation_lb_Kshemkalyani2020Grids_{grid,grid_oriented}_1`. All of them are
`NeedsOmega M bits (fun w => Nat.log2 (M.team w))`.

`assemble.admits alg w` requires `w.team = alg.1.program.agents`, and `NeedsOmega` chooses `c` after
`alg`. So `c = log₂ k + 1` works for **any** measure once admitted instances of every size exist:
`FixedTeamShape.needsOmega_of_fixed_team`. In Lean this is witnessed for `ring` with the zero
measure (`zero_measure_meets_log_team_ring`) and with the obligation itself (`degenerate_ring_1`,
named so that it is not booked). A discharge of the generated row therefore says nothing about
memory.

**Can the content-bearing form be proved over the current model?** The content-bearing form is
`NeedsOmegaUniform`: one constant for every team. It cannot be proved as things stand:

* the label is part of the instance, is not counted, and co-located agents read it (S11, and
  `Assemble/GraphAgents.lean`, the ids axis);
* the survey's precondition says that **memory counts the identifier**, and with the label free,
  the Augustine–Moses symmetry argument (identical states cannot separate) does not apply;
* on rings and paths an O(1)-bit procedure plausibly disperses any team. The unsettled agent with
  the smallest label among the co-located ones settles, and the others leave by the port they did
  not enter. The stored triple (state, data, entry port) takes O(1) values. This is an argument,
  not a Lean proof, so I do not claim a refutation;
* with the label counted, every algorithm has at least `log₂ k` bits by definition, so the bound
  is definitional. Under the rules the values below it would not exist, so it would be vacuous.

The faithful reading remains the papers' model (`paperPathModel`, `paperRingModel`): the label is
stored in the state, and the k distinct initial states cost `⌈log₂ k⌉` bits. For the grid, the
reading is the counted-memory relaxation of `GridMemory`. **These rows keep their status.**

## 3. The three bounds in the size under `k = n`: not statable

The rows are `obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0` (`NeedsOmegaTime M size`),
`obligation_lb_Molla2020WeakRing_byzantine_ring_0` (`NeedsOmegaTime M size`) and
`obligation_lb_Augustine2018Tradeoffs_byzantine_ring_1` (`NeedsOmega M bits (log₂ ∘ size)`).

The generated axes have `count = k-le-n`, and the team is fixed per algorithm, so `k = n` cannot
hold at every size. The idle one-agent algorithm meets the goal on every admitted instance with
time `0`, and the instances have unbounded size. So the two time obligations are **false** in the
generated models, whatever the axes are.

I checked this in Lean, in a scratch file only (`size_time_false`, `dynamic_ring_0_false`,
`byzantine_ring_0_false`; axioms `propext, Classical.choice, Quot.sound`). It is deliberately not
in the library, because a refutation that comes from the shape of the model is not a result. The
memory row fails the same way: the idle agent stores a single triple, so it uses 0 bits. That is
an argument, not checked in Lean. **These rows keep their status.**

## 4. Assembler fixes needed (for the coordinator)

1. **A uniform-constant `Ω` shape** for the families whose algorithms have a fixed team. One
   option is `NeedsOmegaUniform`, as in `FixedTeamShape.lean`: `∃ c, ∀ alg, solves → ∀ N, ∃ w …`.
   Another is a team-indexed algorithm family `k ↦ A_k` with the constant uniform in `k`.
   * Without this, every generated `Ω(g(team))` row is degenerate. That includes the rows already
     booked: `RingTimeLower` (`base_0`, `rooted_0`, `ring_0`), `RingTimeLowerGlobal`,
     `AsyncTimeLower` and `GridTimeLower`.
   * Their proofs already give `c = 2`: `RingTimeLower.time_lower_uniform` and
     `GridTimeLower.time_lower_uniform`. `AsyncTimeLower.time_lower_any` has not been refactored
     yet, but its proof also fixes the constant before the algorithm.
2. **The precondition `k = n`** for `dynamic_ring_0`, `byzantine_ring_0` and `byzantine_ring_1`.
   This needs a team-uniform family together with the restriction `team w = size w` in `admits`
   for those obligations.
3. **The identifier convention for memory.** The rows whose precondition says "memory counts the
   identifier" are not meaningful with a free label. Either:
   * mark them as stated over the papers' model only; or
   * add a variant reading in which the label is *not* given to the program, and is instead written
     into the initial state by the adversary (the counted-ID convention of `GridMemory`), so that
     the memory measure counts it.
