module

public import MobilityMatters.Survey.Scattering.NoSolver
public import MobilityMatters.Survey.Scattering.Models.Limited
public import MobilityMatters.Survey.Scattering.Models.Assumptions.Limited

@[expose] public section

/-!
# Scattering, `limited`: the outstanding rows, refuted at the model (hub task 959)

The two rows of the variant `limited` ("Limited visibility, connectivity preserving") of the
family `scattering` that hub task 959 asked for, read at the generated model. Since 25 Dec 2026 the rows are bound to the coin model
`Survey/Scattering/LimitedCoinModel.lean`, where they are proved.
**Each row is false at the variant's generated model `model_limited`**. This file records the
two refutations, each with its witness.

| row | source | status at `model_limited` | Lean name |
|---|---|---|---|
| `obligation_Izumi2018Connectivity_limited_0` | [Izumi2018Connectivity] Theorem 2 (randomized algorithm CPS, SSYNC, limited visibility: connectivity-preserving scattering within `O(min{n, D² + log n})` expected rounds; Theorem 1: `O(n)`) | REFUTED WITH A WITNESS (model shape: no coins) | `not_obligation_Izumi2018Connectivity_limited_0_at_generated_model` |
| `obligation_optimal_colours_limited` | survey optimality, `0` colours | REFUTED WITH A WITNESS (model shape; its upper half is a claim) | `not_obligation_optimal_colours_limited_at_generated_model` |

**Source quantifiers.** [Izumi2018Connectivity] §2 admits randomized algorithms ("the local
computation is allowed to use O(1) random bits"); Theorem 2: for every initial configuration
with a connected visibility graph (any robots, possibly co-located), the algorithm CPS is
conservative and achieves connectivity-preserving scattering within `O(min{n, D² + log n})`
expected rounds under every SSYNC scheduler. The row reads this as: some program, no colours,
finite time, on every admitted team.

**The witness.** `every_program_fails_at_model`: for every program `u` of the model there is an
instance that the model admits for `u` and that `u` does not solve: the start with every robot
of a team `k ≥ 2` on one point (its visibility graph is connected, so the connectivity
precondition does not exclude it). In the admitted FSYNC run (a legal SSYNC schedule) the
adversary gives every robot the same frame, and the robots never stand on distinct points
(`Proofs.colocated_unsolvable`, `Proofs.no_solverT`). Each row is an upper bound on the class of
all admitted teams (`ClaimT … Bound.finite …`, or a colour complexity whose upper half is such a
claim), so the witness refutes it.

**Why this does not refute the paper.** The engine has no coins. The robots of the model are
oblivious, the state of an oblivious robot is `Unit` (`planeState .oblivious`), so the axis
value `algorithm = randomized` gives the program no random bits; the generated model is in
effect the deterministic model of the variant, where co-located robots with equal frames cannot
separate. The refutations are **model-fidelity flags, not results**: the source's randomized
theorem (expected rounds) is stated and proved on the coin model instead. They repeat the
`_shape` theorems of `Survey/Scattering/Proofs.lean` in their bound forms.

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

Since 3 Dec 2026 (hub task 1807) the file imports the generic impossibility
(`Survey/Scattering/NoSolver.lean`) instead of `Proofs.lean`, and proves each refutation from
its generic shape, specialised to the variant's model.
-/

namespace MobilityMatters.Survey.Scattering.Rows.LimitedRemaining

open MobilityMatters.Formalization
open MobilityMatters.Survey.Scattering.Models
open MobilityMatters.Survey.Scattering.Proofs

/-- The radius of the variant `limited` is nonnegative (a local copy of
`Proofs.limited_radius_nonneg`, kept here so that this file does not import `Proofs.lean`). -/
private theorem limited_radius_nonneg : ∀ V, goal_limited.scatterRadius = some V → 0 ≤ V := by
  intro V h
  simp only [goal_limited, Option.some.injEq] at h
  rw [← h]; norm_num

/-- **The witness**: every program of `model_limited` has an instance that the model admits for
it and that it does not solve (the co-located start, with identical frames). -/
theorem every_program_fails_at_model (u : model_limited.Algo) :
    ∃ w, model_limited.admits u w ∧ ¬ model_limited.Solves u w :=
  no_solverT axes_limited goal_limited ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    limited_radius_nonneg u

/-- Row `obligation_Izumi2018Connectivity_limited_0`: **refuted** at the variant's model (model
shape: no coins; witness `every_program_fails_at_model`). -/
theorem not_obligation_Izumi2018Connectivity_limited_0_at_generated_model :
    ¬ Claims.scattering.obligation_Izumi2018Connectivity_limited_0
      model_limited model_limited_assumptions :=
  not_claimT axes_limited goal_limited ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    limited_radius_nonneg _ _ _

/-- Row `obligation_optimal_colours_limited`: **refuted** at the variant's model (its upper half
is a claim on every team; model shape: no coins). -/
theorem not_obligation_optimal_colours_limited_at_generated_model :
    ¬ Claims.scattering.obligation_optimal_colours_limited
      model_limited model_limited_assumptions :=
  not_colourComplexityT axes_limited goal_limited ⟨rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    limited_radius_nonneg _

end MobilityMatters.Survey.Scattering.Rows.LimitedRemaining
